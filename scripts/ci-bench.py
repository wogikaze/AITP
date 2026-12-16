#!/usr/bin/env python3
"""Compare two AITP builds on the Lean Kernel Arena tests, the arena's way.

Runs both binaries on every built test, alternating which goes first; large
datasets (names without a `/`) run LARGE_REPS times and microbenchmarks REPS
times. Each run is measured by lka.py's `run_checker_on_test` (perf stat for
instructions and CPU time, GNU time for max RSS, the test's timeout, see
below). Per test the median of the runs is kept; per group (the arena's
fields: bugs, corner-cases, other, perf, tutorial, and each large test)
wall time and instructions are summed and max RSS is the largest.

lka.py waits for a run with a timeout by polling with sleeps of up to 50 ms
(Python's Popen.wait), which rounds wall times to multiples of ~32 ms; the
test's timeout is enforced with coreutils `timeout` around the binary
instead, so the wait is exact.

A build that does not pass a test in the first round (a wrong verdict, an
error such as a timeout, or a decline) does not run it again, and the group
sums leave out every test that one of the builds does not pass. A group
whose median is within NOISE of the base (or within WALL_FLOOR seconds, for
wall time) counts as unchanged. The comparison fails (exit 1) when a group
is more than THRESHOLD worse in any metric, or when the head build does not
pass a test that the base build passes.

The report (summary.md, in English for the PR comment and the job summary)
puts the overall totals first, then the large tests with a chart, the
small-test groups, and correctness; results.json keeps every run.

Run inside the arena's nix shell so lka.py and perf are available:

    nix develop ~/lean-kernel-arena -c python3 scripts/ci-bench.py \
        --base base/aitp --head head/aitp --out bench-out

Re-render the report of an earlier run from its results.json (no arena
needed):

    python3 scripts/ci-bench.py --render bench-out/results.json --out /tmp/out
"""
import argparse
import fnmatch
import json
import math
import os
import statistics
import sys
import tempfile
from pathlib import Path

ARENA = Path(os.environ.get("ARENA_DIR", Path(__file__).resolve().parents[2] / "lean-kernel-arena"))

METRICS = [  # key, label in the report, aggregate over a group's tests
    ("wall_time", "time", sum),
    ("instructions", "instructions", sum),
    ("max_rss", "memory", max),
]
OK = {"correct", "either"}
NAMES = {
    "cslib": "CSLib", "navier-stokes-euler": "Navier–Stokes", "con-leche": "Con-Leche",
    "init-prelude": "Init Prelude", "corner-cases": "Corner cases",
}


def group_of(test_name: str) -> str:
    return test_name.split("/", 1)[0]


def pretty(group: str) -> str:
    return NAMES.get(group, group.replace("-", " ").capitalize())


def analyze(runs: dict[tuple[str, str], list[dict]], names: list[str], args) -> dict:
    """Per test medians, per group and overall comparisons, correctness."""
    def passed(build: str, test: str) -> bool:
        rs = runs.get((build, test))
        return bool(rs) and all(r["correctness"] in OK for r in rs)

    def reasons(build: str, test: str) -> str:
        return ", ".join(sorted({r["correctness"] for r in runs[(build, test)]} - OK))

    med = {bt: {k: statistics.median((r[k] or 0) for r in rs) for k, *_ in METRICS} for bt, rs in runs.items()}
    both = [n for n in names if passed("base", n) and passed("head", n)]

    def compare(key: str, agg, tests: list[str]) -> dict:
        b = agg(med[("base", n)][key] for n in tests)
        h = agg(med[("head", n)][key] for n in tests)
        ratio = h / b if b else 1.0
        if key == "wall_time" and abs(h - b) < args.wall_floor:
            v = "same"
        elif ratio > 1 + args.threshold:
            v = "regression"
        elif ratio > 1 + args.noise:
            v = "slower"
        elif ratio < 1 - args.noise:
            v = "faster"
        else:
            v = "same"
        return {"base": b, "head": h, "ratio": ratio, "verdict": v}

    groups: dict[str, list[str]] = {}
    for n in both:
        groups.setdefault(group_of(n), []).append(n)
    rows = []
    for g, tests in groups.items():
        row = {"group": g, "tests": len(tests), "large": "/" not in tests[0]}
        for key, _, agg in METRICS:
            row[key] = compare(key, agg, tests)
        rows.append(row)
    broken = [f"{n} ({reasons('head', n)})" for n in names if passed("base", n) and not passed("head", n)]
    return {
        "groups": rows,
        "totals": {key: compare(key, agg, both) for key, _, agg in METRICS} if both else {},
        "tests": len(names),
        "head_passed": sum(passed("head", n) for n in names),
        "broken": broken,
        "fixed": [n for n in names if passed("head", n) and not passed("base", n)],
        "existing": [f"{n} ({reasons('head', n)})" for n in names if not passed("base", n) and not passed("head", n)],
        "failed": bool(broken) or any(row[k]["verdict"] == "regression" for row in rows for k, *_ in METRICS),
    }


def seconds(v: float, digits: int = 3) -> str:
    return f"{v * 1000:.0f} ms" if v < 1 else f"{v:.{digits}f} s"


def count(v: float, digits: int = 3) -> str:
    return f"{v / 1e6:.0f} M" if v < 1e9 else f"{v / 1e9:.{digits}f} B"


def memory(v: float) -> str:
    return f"{v / 2**30:.2f} GiB" if v >= 2**30 else f"{v / 2**20:.1f} MiB"


def pct(ratio: float) -> str:
    return f"{(ratio - 1) * 100:+.1f}%".replace("-", "−")


def changes(row: dict) -> list[str]:
    """The significant changes of a row, most important first."""
    out = []
    for verdict, fmt in (("regression", "**{} {} (regression)**"), ("slower", "**{} {}**"), ("faster", "**{} {}**")):
        out += [fmt.format(label, pct(row[k]["ratio"])) for k, label, _ in METRICS if row[k]["verdict"] == verdict]
    return out


def render(d: dict) -> str:
    rows = d["groups"]
    large = sorted((r for r in rows if r["large"]), key=lambda r: -r["wall_time"]["head"])
    small = sorted((r for r in rows if not r["large"]), key=lambda r: r["group"])

    def listed(verdict: str) -> list[str]:
        return [f"{pretty(r['group'])} {label} {pct(r[k]['ratio'])}"
                for r in large + small for k, label, _ in METRICS if r[k]["verdict"] == verdict]

    regressions, slower, faster = listed("regression"), listed("slower"), listed("faster")
    broken = d["broken"]
    if broken or regressions:
        parts = []
        if broken:
            parts.append(f"{len(broken)} new failure{'s' * (len(broken) > 1)}")
        if regressions:
            parts.append(f"{len(regressions)} performance regression{'s' * (len(regressions) > 1)}"
                         f" above {d['threshold']:.0%}")
        status = "**" + " and ".join(parts).capitalize() + "**"
    elif slower:
        status = f"**No regressions above {d['threshold']:.0%}**"
    else:
        status = "**No performance regressions**"
    notes = []
    if regressions:
        notes.append("Regressed: " + ", ".join(regressions))
    if slower:
        notes.append("Slower within the threshold: " + ", ".join(slower))
    if faster:
        notes.append("Faster: " + ", ".join(faster))

    md = ["## Benchmark", "", status, ""]
    for warning in d.get("warnings") or []:
        md += ["> [!WARNING]", f"> {warning}", ""]
    if notes:
        md += ["<br>".join(notes), ""]
    if d.get("base_rev") and d.get("base_rev") == d.get("head_rev"):
        md += ["_Base and head are the same commit: this run checks measurement stability,"
               " and every difference is noise._", ""]
    md += [f"{d['machine']} · {d['cpus']} vCPU · {d['reps']} reps"
           f" ({d.get('large_reps', d['reps'])} large) · median", ""]

    t = d["totals"]
    if t:
        def kpi_change(c: dict) -> str:
            return f"**{pct(c['ratio'])} vs base**" if c["verdict"] != "same" else f"<sub>{pct(c['ratio'])} vs base</sub>"
        ok, n = d["head_passed"], d["tests"]
        existing = len(d["existing"])
        md += [
            "| Wall time | Instructions | Peak memory | Correctness |",
            "| :-- | :-- | :-- | :-- |",
            f"| **{seconds(t['wall_time']['head'], 2)}** | **{count(t['instructions']['head'], 2)}** "
            f"| **{memory(t['max_rss']['head'])}** | **{ok}** / {n} |",
            f"| {kpi_change(t['wall_time'])} | {kpi_change(t['instructions'])} | {kpi_change(t['max_rss'])} "
            f"| <sub>{ok / n:.2%} correct · {existing} existing failure{'s' * (existing != 1)}</sub> |",
            "",
        ]

    if large:
        top = max(r["wall_time"]["head"] for r in large)
        md += [
            "### Large datasets", "",
            "```mermaid",
            "xychart-beta horizontal",
            '    title "Wall time (s)"',
            "    x-axis [" + ", ".join(f'"{pretty(r["group"])}"' for r in large) + "]",
            f"    y-axis 0 --> {math.ceil(top)}",
            "    bar [" + ", ".join(f"{r['wall_time']['head']:.3f}" for r in large) + "]",
            "```", "",
            "| Dataset | Time (s) | Instr. (B) | RSS (MiB) | Change |",
            "| :-- | --: | --: | --: | :-- |",
        ]
        for r in large:
            md.append(f"| {pretty(r['group'])} | {r['wall_time']['head']:.3f} | {r['instructions']['head'] / 1e9:.3f} "
                      f"| {r['max_rss']['head'] / 2**20:.1f} | {', '.join(changes(r)) or '—'} |")
        md.append("")
    if small:
        md += [
            "### Microbenchmarks", "",
            "| Suite | Tests | Time | Instructions | Change |",
            "| :-- | --: | --: | --: | :-- |",
        ]
        for r in small:
            md.append(f"| {pretty(r['group'])} | {r['tests']} | {seconds(r['wall_time']['head'])} "
                      f"| {count(r['instructions']['head'])} | {', '.join(changes(r)) or '—'} |")
        md.append("")

    md += [
        "### Correctness", "",
        "| New failures | Fixed | Existing failures |",
        "| :-- | :-- | :-- |",
        f"| **{len(broken)}** | **{len(d['fixed'])}** | **{len(d['existing'])}** |",
        "",
    ]
    if broken:
        md += ["New failures (the base build passes these):", ""] + [f"- `{n}`" for n in broken] + [""]
    if d["fixed"]:
        md += ["Fixed (the base build does not pass these):", ""] + [f"- `{n}`" for n in d["fixed"]] + [""]
    if d["existing"]:
        md += ["<details><summary>Existing failures (neither build passes these)</summary>", ""]
        md += [f"- `{n}`" for n in d["existing"]] + ["", "</details>", ""]

    short = lambda rev: f"`{rev[:7]}`" if rev else "?"  # noqa: E731
    md += [
        "<details><summary>Measurement conditions</summary>", "",
        f"- Base {short(d.get('base_rev'))} · Head {short(d.get('head_rev'))}",
        f"- Large datasets run {d.get('large_reps', d['reps'])} times and microbenchmarks {d['reps']} times"
        " per build, alternating which build goes first; the report uses the median.",
        "- Instructions are user-space `instructions:u` from `perf stat`; peak memory is the max RSS from GNU time.",
        "- Groups sum time and instructions and take the largest RSS, over the tests that both builds pass.",
        f"- A change within ±{d['noise']:.0%} (or under {d['wall_floor'] * 1000:.0f} ms of wall time) counts as no change;"
        f" a group more than {d['threshold']:.0%} worse fails the check, as does a new failure.",
        f"- Excluded: {', '.join(d['exclude']) or 'nothing'}. A build that fails a test runs it only once.",
        *(f"- {note}" for note in d.get("notes") or []),
        "", "</details>", "",
    ]
    if d.get("run_url"):
        md += [f"[Raw benchmark results]({d['run_url']}#artifacts) (`results.json` in the `bench` artifact)", ""]
    return "\n".join(md)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--base", type=Path, help="base build's aitp binary")
    ap.add_argument("--head", type=Path, help="head build's aitp binary")
    ap.add_argument("--base-rev", default="", help="base commit, for the report")
    ap.add_argument("--head-rev", default="", help="head commit, for the report")
    ap.add_argument("--reps", type=int, default=7, help="runs per microbenchmark and build")
    ap.add_argument("--large-reps", type=int, default=None,
                    help="runs per large dataset and build (default: --reps)")
    ap.add_argument("--noise", type=float, default=0.05, help="relative change treated as unchanged")
    ap.add_argument("--threshold", type=float, default=0.10, help="relative regression that fails")
    ap.add_argument("--wall-floor", type=float, default=0.01, help="wall time change (s) treated as unchanged")
    ap.add_argument("--test", nargs="*", default=["*"], help="test name globs to run (default: all built)")
    ap.add_argument("--exclude", nargs="*", default=["mathlib"], help="test name globs to skip")
    ap.add_argument("--render", type=Path, help="re-render the report of an earlier results.json instead of running")
    ap.add_argument("--out", type=Path, default=Path("bench-out"))
    ap.add_argument("--note", action="append", default=[], help="line for the measurement conditions (repeatable)")
    ap.add_argument("--warning", action="append", default=[], help="warning shown under the status (repeatable)")
    args = ap.parse_args()
    if args.large_reps is None:
        args.large_reps = args.reps
    args.out.mkdir(parents=True, exist_ok=True)

    meta = {
        "machine": os.environ.get("BENCH_MACHINE", "this machine"), "cpus": os.cpu_count(),
        "run_url": (f"{os.environ['GITHUB_SERVER_URL']}/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{os.environ['GITHUB_RUN_ID']}"
                    if os.environ.get("GITHUB_RUN_ID") else ""),
        "notes": args.note, "warnings": args.warning,
    }
    if args.render:
        old = json.loads(args.render.read_text(encoding="utf-8"))
        runs = {(e["build"], e["test"]): e["runs"] for e in old["runs"]}
        names = sorted({t for _, t in runs})
        args.reps = old.get("reps", args.reps)
        args.large_reps = old.get("large_reps", old.get("reps", args.large_reps))
        args.exclude = old.get("exclude", args.exclude)
        for k in ("base_rev", "head_rev", "machine", "cpus", "run_url", "notes", "warnings"):
            if old.get(k) and not getattr(args, k, None):
                meta[k] = old[k]
    else:
        if not (args.base and args.head):
            ap.error("--base and --head are required unless --render is given")
        sys.path.insert(0, str(ARENA))
        import lka  # noqa: E402

        tests = [t for t in lka.load_tests()
                 if t.get("file") and any(fnmatch.fnmatch(t["name"], p) for p in args.test)
                 and not any(fnmatch.fnmatch(t["name"], p) for p in args.exclude)]
        if not tests:
            print("no built tests", file=sys.stderr)
            return 2
        builds = {"base": args.base.resolve(), "head": args.head.resolve()}
        names = [t["name"] for t in tests]

        def passed(name: str, test: str) -> bool:
            return all(r["correctness"] in OK for r in runs[(name, test)])

        runs: dict[tuple[str, str], list[dict]] = {}
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            # Large datasets are named without a `/`; they take seconds per run
            # and vary little, so they need fewer repetitions than the
            # microbenchmarks (whose sub-100 ms runs are noisier).
            def reps_for(test: dict) -> int:
                return args.reps if "/" in test["name"] else args.large_reps

            max_reps = max(args.reps, args.large_reps)
            todo = tests
            for rep in range(max_reps):
                batch = [t for t in todo if rep < reps_for(t)]
                if not batch:
                    break
                print(f"rep {rep + 1}/{max_reps}: {len(batch)} tests", flush=True)
                for i, test in enumerate(batch):
                    # Alternate which build goes first, so neither always runs on
                    # the other's warm page cache or after its frequency ramp.
                    order = ["base", "head"] if (rep + i) % 2 == 0 else ["head", "base"]
                    limit = test.get("timeout") or 600
                    untimed = {k: v for k, v in test.items() if k != "timeout"}
                    for name in order:
                        # A build that failed the test once fails it: running it
                        # again (often into the timeout) measures nothing.
                        if rep and not passed(name, test["name"]):
                            continue
                        checker = {"name": name, "run": f'exec timeout -k 5 {limit} {builds[name]} "$IN"'}
                        r = lka.run_checker_on_test(checker, untimed, tmp / "build", tmp / "tests", tmp / "results")
                        runs.setdefault((name, test["name"]), []).append(
                            {k: r.get(k) for k in ("status", "correctness", "wall_time", "cpu_time", "max_rss", "instructions")})
                # Repeating a timeout costs its whole limit and measures nothing
                todo = [t for t in todo if passed("base", t["name"]) or passed("head", t["name"])]

    if args.base_rev:
        meta["base_rev"] = args.base_rev
    if args.head_rev:
        meta["head_rev"] = args.head_rev
    data = {"reps": args.reps, "large_reps": args.large_reps, "noise": args.noise,
            "threshold": args.threshold, "wall_floor": args.wall_floor,
            "exclude": args.exclude, **meta, **analyze(runs, names, args)}
    text = render(data)

    (args.out / "summary.md").write_text(text, encoding="utf-8")
    (args.out / "results.json").write_text(json.dumps({
        **data, "runs": [{"build": n, "test": t, "runs": rs} for (n, t), rs in sorted(runs.items())],
    }, indent=1), encoding="utf-8")
    if os.environ.get("GITHUB_STEP_SUMMARY") and not args.render:
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as f:
            f.write(text)
    print(text)
    return 1 if data["failed"] else 0


if __name__ == "__main__":
    sys.exit(main())
