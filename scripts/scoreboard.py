#!/usr/bin/env python3
"""Compare AITP with the best checker of the Lean Kernel Arena, test by test.

Targets, from the arena's published results.json (correct verdicts only):
instructions at most 0.9x the fewest, wall time below the shortest, peak RSS
at most 0.8x the smallest. AITP is measured here: wall time and peak RSS with
GNU time (best of --runs), instructions with callgrind (--instr; slow, so
meant for small tests) or read from an earlier TSV (--import-instr).

    scripts/scoreboard.py RESULTS.json target/arena [--instr] [--only PATTERN]

Writes target/arena/scoreboard.tsv and prints the tests that miss a target,
worst first.
"""
import argparse
import fnmatch
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path


def targets(results_path):
    data = json.load(open(results_path))
    best = {}
    for r in data["results"]:
        if r.get("correctness") != "correct" or r.get("checker", "").startswith("aitp"):
            continue
        t = best.setdefault(r["test"], {})
        for key in ("instructions", "wall_time", "max_rss"):
            v = r.get(key)
            if v and (key not in t or v < t[key][0]):
                t[key] = (v, r["checker"])
    return best


def measure(binary, path, runs):
    best = None
    for _ in range(runs):
        with tempfile.NamedTemporaryFile("r") as tf:
            p = subprocess.run(
                ["/usr/bin/time", "-f", "%e %M", "-o", tf.name, binary, str(path)],
                stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=600)
            wall, rss = tf.read().split()[-2:]
        m = (float(wall), int(rss) * 1024, p.returncode)
        best = m if best is None else (min(best[0], m[0]), min(best[1], m[1]), m[2])
    return best


def callgrind(binary, path):
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, "cg.out")
        p = subprocess.run(
            ["valgrind", "--tool=callgrind", f"--callgrind-out-file={out}", binary, str(path)],
            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, timeout=3600)
        m = re.search(r"Collected : (\d+)", p.stderr)
        return int(m.group(1)) if m else None


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("results", type=Path)
    ap.add_argument("suite", type=Path)
    ap.add_argument("--checker", type=Path, default=Path("target/x86_64-unknown-linux-musl/release/aitp"))
    ap.add_argument("--only", action="append", default=[])
    ap.add_argument("--runs", type=int, default=3)
    ap.add_argument("--instr", action="store_true", help="count instructions with callgrind")
    ap.add_argument("--output", type=Path, default=Path("target/arena/scoreboard.tsv"))
    args = ap.parse_args()
    best = targets(args.results)
    rows = []
    for path in sorted(args.suite.glob("*/**/*.ndjson")):
        rel = path.relative_to(args.suite)
        kind, test = rel.parts[0], str(Path(*rel.parts[1:]).with_suffix(""))
        if args.only and not any(fnmatch.fnmatch(str(rel), p) for p in args.only):
            continue
        name = test
        if name not in best:
            continue
        wall, rss, code = measure(args.checker, path, args.runs)
        instr = callgrind(args.checker, path) if args.instr else None
        expected = 0 if kind == "good" else 1
        correct = (code == 0) == (expected == 0) and code in (0, 1)
        rows.append((name, kind, correct, wall, rss, instr, best[name]))
        print(f"{name:50} {'ok' if correct else 'WRONG'} {wall:7.3f}s {rss / 2**20:7.1f}MiB "
              f"{'' if instr is None else f'{instr / 1e9:.3f}G'}", file=sys.stderr)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    misses = []
    with open(args.output, "w") as f:
        f.write("test\tkind\tcorrect\twall\tbest_wall\trss\tbest_rss\tinstr\tbest_instr\tmisses\n")
        for name, kind, correct, wall, rss, instr, b in rows:
            miss = []
            bw, bwc = b.get("wall_time", (None, None))
            br, brc = b.get("max_rss", (None, None))
            bi, bic = b.get("instructions", (None, None))
            score = 0.0
            if not correct:
                miss.append("verdict"); score += 1e9
            if bw and wall >= bw:
                miss.append(f"wall {wall / bw:.2f}x {bwc}"); score += wall / bw
            if br and rss > 0.8 * br:
                miss.append(f"rss {rss / (0.8 * br):.2f}x {brc}"); score += rss / (0.8 * br)
            if bi and instr is not None and instr > 0.9 * bi:
                miss.append(f"instr {instr / (0.9 * bi):.2f}x {bic}"); score += instr / (0.9 * bi)
            f.write(f"{name}\t{kind}\t{correct}\t{wall}\t{bw}\t{rss}\t{br}\t{instr}\t{bi}\t{'; '.join(miss)}\n")
            if miss:
                misses.append((score, name, miss))
    misses.sort(reverse=True)
    print(f"{len(rows)} tests, {len(misses)} miss a target")
    for score, name, miss in misses[:60]:
        print(f"  {name:50} {'; '.join(miss)}")


if __name__ == "__main__":
    main()
