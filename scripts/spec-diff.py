#!/usr/bin/env python3
"""Differential spec check of AITP against reference kernels (issue #12).

Every `tests/spec-diff/*.lean` file is compiled with the arena's Lean toolchain
and each declaration whose name starts with `good_`, `bad_` or `probe_` is
exported on its own with the toolchain's `leanexport`. AITP and the reference
checkers (the official C++ kernel `leanchecker` and the verified-algorithm
port `lean4lean`) then check every export.

  good_*   all checkers must accept
  bad_*    all checkers must reject
  probe_*  no expectation: AITP must agree with the references
  either_* outcome left open (as the arena's `outcome: either`): reported only

A file named `SpecForge.lean` is compiled first so that the others can import
its helpers (forging declarations past the elaborator, as the arena's bug
tests do).

--save writes the exports of the cases where AITP agrees, up to 64 KiB each,
to tests/spec-diff/fixtures/{accept,reject}/ by the expected verdict (for
`either_` cases AITP's own); `cargo test --test spec_diff` replays them
without Lean.

A reference that rejects a declaration with "unknown constant X" although
the export declares X before it is not counted: Lean's `Environment.replay`, which
both reference CLIs load exports with, replays declarations in hash order
following the constants each one mentions, and the quotient block, or
`String.ofList` behind a string literal, may come too late (the verdict then
changes with the names of unrelated declarations). Such votes show as
`replay?`.

Exit status: 0 when AITP agrees with every expectation, 1 otherwise.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(?:theorem|def|abbrev|inductive|structure|class|opaque|axiom|instance|#level_probe)\s+"
    r"((?:good|bad|probe|either)_[\w']*(?:\.[\w']+)*)",
    re.M,
)
AITP_MODES = {
    "aitp": {},
    "aitp-base": {"AITP_NBE": "0", "AITP_FAST_EVAL": "0"},
}


UNKNOWN_CONSTANT = re.compile(r"unknown constant '([^']+)'")
FAILING_DECL = re.compile(r"while replaying declaration '([^']+)'|uncaught exception: at ([^:\s]+):")


def declared_names(path):
    """Positions of the constants an NDJSON export declares."""
    names, declared = {0: ""}, {}
    for pos, line in enumerate(path.read_text(encoding="utf-8").splitlines()):
        o = json.loads(line)
        if "in" in o:
            part = o.get("str") or o.get("num")
            text = part["str"] if "str" in o else str(part["i"])
            names[o["in"]] = f"{names[part['pre']]}.{text}".lstrip(".")
            continue
        for kind in ("def", "thm", "axiom", "opaque", "quot"):
            if kind in o:
                declared[names[o[kind]["name"]]] = pos
        if "inductive" in o:
            for group in ("types", "ctors", "recs"):
                for decl in o["inductive"].get(group, []):
                    declared[names[decl["name"]]] = pos
    return declared


def replay_artifact(path, output):
    unknown, failing = UNKNOWN_CONSTANT.search(output), FAILING_DECL.search(output)
    if not unknown or not failing:
        return False
    declared = declared_names(path)
    before, at = declared.get(unknown.group(1)), declared.get(failing.group(1) or failing.group(2))
    return before is not None and at is not None and before < at


def toolchain_bin(version: str) -> Path:
    return Path.home() / ".elan" / "toolchains" / f"leanprover--lean4---{version}" / "bin"


def verdict(cmd, path, env_extra, timeout):
    env = {k: v for k, v in os.environ.items() if not k.startswith("AITP_")}
    env.update(env_extra)
    try:
        p = subprocess.run(cmd + [str(path)], env=env, capture_output=True, text=True,
                           timeout=timeout)
    except subprocess.TimeoutExpired:
        return "timeout", ""
    out = p.stderr.strip() or p.stdout.strip()
    if p.returncode == 0:
        return "accept", out
    if p.returncode == 1:
        return "reject", out
    return f"exit{p.returncode}", out


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--binary", type=Path, default=ROOT / "target/release/aitp")
    ap.add_argument("--cases", type=Path, default=ROOT / "tests/spec-diff")
    ap.add_argument("--out", type=Path, default=ROOT / "target/spec-diff")
    ap.add_argument("--toolchain", default="v4.36.0")
    ap.add_argument("--only", default="", help="regex on case names")
    ap.add_argument("--no-refs", action="store_true", help="run AITP only")
    ap.add_argument("--aitp-env", action="append", default=[], metavar="KEY=VAL",
                    help="extra environment for every AITP mode (e.g. AITP_CONV=ext)")
    ap.add_argument("--save", action="store_true", help="copy exports to <cases>/fixtures")
    ap.add_argument("--max-fixture", type=int, default=64 * 1024, help="largest export to save")
    ap.add_argument("--timeout", type=float, default=60.0)
    ap.add_argument("--jobs", type=int, default=min(8, os.cpu_count() or 4))
    ap.add_argument("-v", "--verbose", action="store_true")
    args = ap.parse_args()

    tb = toolchain_bin(args.toolchain)
    lean, leanexport = tb / "lean", tb / "leanexport"
    if not lean.exists():
        sys.exit(f"missing toolchain {args.toolchain} at {tb}")
    # leanexport runs `lean` from PATH; elan's proxy stalls outside a
    # directory with a lean-toolchain file.
    os.environ["PATH"] = f"{tb}:{os.environ.get('PATH', '')}"
    refs = {} if args.no_refs else {
        "leanchecker": [str(tb / "leanchecker"), "--from-export"],
        "lean4lean": [str(tb / "lean4lean"), "--import"],
    }
    libdir = subprocess.run([str(lean), "--print-libdir"], capture_output=True,
                            text=True, check=True).stdout.strip()
    src = args.out / "src"
    exp_dir = args.out / "ndjson"
    for d in (src, exp_dir):
        d.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=f"{src}:{libdir}")

    files = sorted(args.cases.glob("*.lean"), key=lambda p: (p.stem != "SpecForge", p.stem))
    only = re.compile(args.only) if args.only else None
    cases = []  # (module, decl)
    for f in files:
        shutil.copy(f, src / f.name)
        r = subprocess.run([str(lean), "-o", str(src / f"{f.stem}.olean"), str(src / f.name)],
                           env=env, capture_output=True, text=True)
        if r.returncode != 0:
            print(f"error: {f.name} does not compile:\n{r.stdout}{r.stderr}", file=sys.stderr)
            return 1
        for name in DECL.findall(f.read_text(encoding="utf-8")):
            if not only or only.search(name):
                cases.append((f.stem, name))

    def export(case):
        module, name = case
        path = exp_dir / f"{module}.{name}.ndjson"
        with path.open("w") as out:
            r = subprocess.run([str(leanexport), module, "--", name], env=env, stdout=out,
                               stderr=subprocess.PIPE, text=True)
        if r.returncode != 0:
            raise RuntimeError(f"export of {module}.{name} failed: {r.stderr}")
        return path

    extra = dict(kv.split("=", 1) for kv in args.aitp_env)
    checkers = {m: ([str(args.binary)], {**e, **extra}) for m, e in AITP_MODES.items()}
    checkers.update({n: (c, {}) for n, c in refs.items()})

    def run(case):
        path = export(case)
        res = {n: verdict(c, path, e, args.timeout) for n, (c, e) in checkers.items()}
        for r in refs:
            if res[r][0] == "reject" and replay_artifact(path, res[r][1]):
                res[r] = ("replay?", res[r][1])
        return case, path, res

    with ThreadPoolExecutor(args.jobs) as ex:
        results = list(ex.map(run, cases))

    fixtures = args.cases / "fixtures"
    if args.save and not only:
        for stale in fixtures.glob("*/*.ndjson"):
            stale.unlink()
    failures, ref_issues = [], []
    width = max((len(f"{m}.{n}") for (m, n) in cases), default=10)
    print(f"{'case':<{width}}  " + "  ".join(f"{c:<11}" for c in checkers))
    for (module, name), path, res in results:
        expected = {"good": "accept", "bad": "reject"}.get(name.split("_")[0])
        ref_votes = {res[r][0] for r in refs if res[r][0] != "replay?"}
        either = name.startswith("either_")
        if expected is None and not either and len(ref_votes) == 1:
            expected = next(iter(ref_votes))
        aitp_bad = [m for m in AITP_MODES if expected and res[m][0] != expected]
        ref_bad = [r for r in refs if expected and res[r][0] not in (expected, "replay?")]
        if expected is None and not either:
            ref_issues.append(f"{module}.{name}: references disagree")
        mark = "FAIL" if aitp_bad else ("ref?" if ref_bad else "ok")
        if aitp_bad:
            failures.append((module, name, res))
        if ref_bad:
            ref_issues.append(f"{module}.{name}: " + ", ".join(f"{r}={res[r][0]}" for r in ref_bad))
        if either:
            mark = "either"
        if aitp_bad or ref_bad or either or args.verbose:
            print(f"{module + '.' + name:<{width}}  "
                  + "  ".join(f"{res[c][0]:<11}" for c in checkers) + f"  {mark}")
            if aitp_bad or args.verbose:
                for c in checkers:
                    if res[c][1]:
                        print(f"    {c}: {res[c][1].splitlines()[-1][:160]}")
        verdict_to_save = expected or (res["aitp"][0] if either else None)
        if (args.save and not aitp_bad and not ref_bad and verdict_to_save in ("accept", "reject")
                and path.stat().st_size <= args.max_fixture):
            (fixtures / verdict_to_save).mkdir(parents=True, exist_ok=True)
            shutil.copy(path, fixtures / verdict_to_save / f"{module}.{name}.ndjson")
    print(f"\n{len(results)} cases, {len(failures)} AITP mismatches, "
          f"{len(ref_issues)} reference disagreements")
    for issue in ref_issues:
        print("  ref:", issue)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
