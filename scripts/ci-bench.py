#!/usr/bin/env python3
"""Compare two AITP builds on the Lean Kernel Arena tests, the arena's way.

Runs both binaries on every built test, alternating which goes first, REPS
times; each run is measured by lka.py's `run_checker_on_test` (perf stat for
instructions and CPU time, GNU time for max RSS, the test's timeout, see
below). Per test the median of the runs is kept; per group (the arena's
fields: bugs, corner-cases, other, perf, tutorial, and each large test)
wall time and instructions are summed and max RSS is the largest.

lka.py waits for a run with a timeout by polling with sleeps of up to 50 ms
(Python's Popen.wait), which rounds wall times to multiples of ~32 ms; the
test's timeout is enforced with coreutils `timeout` around the binary
instead, so the wait is exact.

A test that neither build passes in the first round (a wrong verdict, an
error such as a timeout, or a decline) is not run again, and the group
sums leave out every test that one of the builds does not pass. A group
whose median is within NOISE of the base (or within WALL_FLOOR seconds, for
wall time) counts as unchanged. The comparison fails (exit 1) when a group
is more than THRESHOLD worse in any metric, or when the head build does not
pass a test that the base build passes.

Run inside the arena's nix shell so lka.py and perf are available:

    nix develop ~/lean-kernel-arena -c python3 scripts/ci-bench.py \
        --base base/aitp --head head/aitp --out bench-out
"""
import argparse
import fnmatch
import json
import os
import statistics
import sys
import tempfile
from pathlib import Path

ARENA = Path(os.environ.get("ARENA_DIR", Path(__file__).resolve().parents[2] / "lean-kernel-arena"))
sys.path.insert(0, str(ARENA))
import lka  # noqa: E402

METRICS = [  # key, label, unit formatter, aggregate over a group's tests
    ("wall_time", "⏱ wall", lambda v: f"{v:.3f} s", sum),
    ("instructions", "命令数", lambda v: f"{v / 1e9:.3f} B", sum),
    ("max_rss", "🧠 max RSS", lambda v: f"{v / 2**20:.1f} MiB", max),
]


def group_of(test_name: str) -> str:
    return test_name.split("/", 1)[0]


def verdict(ratio: float, noise: float, threshold: float) -> str:
    if ratio > 1 + threshold:
        return "❌"
    if ratio > 1 + noise:
        return "⚠️"
    if ratio < 1 - noise:
        return "✅"
    return "≈"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--base", required=True, type=Path, help="base build's aitp binary")
    ap.add_argument("--head", required=True, type=Path, help="head build's aitp binary")
    ap.add_argument("--reps", type=int, default=7)
    ap.add_argument("--noise", type=float, default=0.05, help="relative change treated as unchanged")
    ap.add_argument("--threshold", type=float, default=0.10, help="relative regression that fails")
    ap.add_argument("--wall-floor", type=float, default=0.01, help="wall time change (s) treated as unchanged")
    ap.add_argument("--test", nargs="*", default=["*"], help="test name globs to run (default: all built)")
    ap.add_argument("--exclude", nargs="*", default=["mathlib"], help="test name globs to skip")
    ap.add_argument("--out", type=Path, default=Path("bench-out"))
    args = ap.parse_args()

    tests = [t for t in lka.load_tests()
             if t.get("file") and any(fnmatch.fnmatch(t["name"], p) for p in args.test)
             and not any(fnmatch.fnmatch(t["name"], p) for p in args.exclude)]
    if not tests:
        print("no built tests", file=sys.stderr)
        return 2
    builds = {"base": args.base.resolve(), "head": args.head.resolve()}
    args.out.mkdir(parents=True, exist_ok=True)

    def passed(name: str, test: str) -> bool:
        return all(r["correctness"] in ("correct", "either") for r in runs[(name, test)])

    runs: dict[tuple[str, str], list[dict]] = {}
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        todo = tests
        for rep in range(args.reps):
            print(f"rep {rep + 1}/{args.reps}: {len(todo)} tests", flush=True)
            for i, test in enumerate(todo):
                # Alternate which build goes first, so neither always runs on
                # the other's warm page cache or after its frequency ramp.
                order = ["base", "head"] if (rep + i) % 2 == 0 else ["head", "base"]
                limit = test.get("timeout") or 600
                untimed = {k: v for k, v in test.items() if k != "timeout"}
                for name in order:
                    checker = {"name": name, "run": f'exec timeout -k 5 {limit} {builds[name]} "$IN"'}
                    r = lka.run_checker_on_test(checker, untimed, tmp / "build", tmp / "tests", tmp / "results")
                    runs.setdefault((name, test["name"]), []).append(
                        {k: r.get(k) for k in ("status", "correctness", "wall_time", "cpu_time", "max_rss", "instructions")})
            # Repeating a timeout costs its whole limit and measures nothing
            todo = [t for t in todo if passed("base", t["name"]) or passed("head", t["name"])]

    # Per test medians; tests a build does not pass
    medians: dict[tuple[str, str], dict] = {}
    wrong: dict[str, list[str]] = {"base": [], "head": []}
    for (name, test), rs in runs.items():
        medians[(name, test)] = {k: statistics.median((r[k] or 0) for r in rs) for k, *_ in METRICS}
        bad = sorted({r["correctness"] for r in rs} - {"correct", "either"})
        if bad:
            wrong[name].append(f"{test} ({', '.join(bad)})")
    names_all = [t["name"] for t in tests]
    broken = [n for n in names_all if passed("base", n) and not passed("head", n)]
    fixed = [n for n in names_all if passed("head", n) and not passed("base", n)]

    groups: dict[str, list[str]] = {}
    for n in names_all:
        if passed("base", n) and passed("head", n):
            groups.setdefault(group_of(n), []).append(n)

    rows, failed = [], bool(broken)
    for group, names in groups.items():
        row = {"group": group, "tests": len(names)}
        for key, _, _, agg in METRICS:
            b = agg(medians[("base", n)][key] for n in names)
            h = agg(medians[("head", n)][key] for n in names)
            ratio = h / b if b else 1.0
            v = "≈" if key == "wall_time" and abs(h - b) < args.wall_floor else verdict(ratio, args.noise, args.threshold)
            failed |= v == "❌"
            row[key] = {"base": b, "head": h, "ratio": ratio, "verdict": v}
        rows.append(row)

    md = [f"## AITP ベンチマーク（{args.reps} 回の中央値、±{args.noise:.0%}（wall は {args.wall_floor * 1000:.0f} ms 未満も）は変化なし、{args.threshold:.0%} 超の悪化で失敗）", ""]
    md.append("| 分野 | 件数 | " + " | ".join(label for _, label, *_ in METRICS) + " |")
    md.append("| :--- | ---: | " + " | ".join("---:" for _ in METRICS) + " |")
    for row in rows:
        cells = [f"{row[k]['verdict']} {fmt(row[k]['head'])}（{row[k]['ratio']:.3f}×）" for k, _, fmt, _ in METRICS]
        md.append(f"| {row['group']} | {row['tests']} | " + " | ".join(cells) + " |")
    md.append("")
    md.append("値は head、括弧内は head ÷ base。✅ 改善、≈ 変化なし、⚠️ 悪化（閾値内）、❌ 閾値を超える悪化。"
              "件数と合計は、両ビルドとも正しく判定したテストだけです。")
    if broken:
        md += ["", f"❌ **head で通らなくなったテスト（{len(broken)} 件）**: " + ", ".join(broken)]
    if fixed:
        md += ["", f"✅ **head で通るようになったテスト（{len(fixed)} 件）**: " + ", ".join(fixed)]
    if wrong["head"]:
        md += ["", f"head が通らないテスト（誤判定・エラー・判定保留、{len(wrong['head'])} 件）: " + ", ".join(wrong["head"])]
    md.append("")
    md.append(f"**結果: {'失敗' if failed else '成功'}**")
    text = "\n".join(md) + "\n"

    (args.out / "summary.md").write_text(text, encoding="utf-8")
    (args.out / "results.json").write_text(json.dumps({
        "reps": args.reps, "noise": args.noise, "threshold": args.threshold, "failed": failed,
        "groups": rows, "wrong": wrong, "broken": broken, "fixed": fixed,
        "runs": [{"build": n, "test": t, "runs": rs} for (n, t), rs in sorted(runs.items())],
    }, indent=1), encoding="utf-8")
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as f:
            f.write(text)
    print(text)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
