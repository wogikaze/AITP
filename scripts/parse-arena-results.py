#!/usr/bin/env python3
"""Aggregate lka.py _results/*.json (arena-method runs) into a field table.

Reads ../lean-kernel-arena/_results/<checker>_<test>.json produced by
`uv run lka.py run --checker X` and writes profiling/raw/arena-local-latest.json
plus a per-field best-checker table to stdout.

Usage: python3 scripts/parse-arena-results.py [--results-dir DIR] [--out JSON]
"""
import argparse
import collections
import json
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
BIG = ["init-prelude", "reachability", "init", "std", "cedar", "mathlib",
       "cslib", "con-leche", "navier-stokes-euler"]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--results-dir", type=pathlib.Path, default=ROOT.parent / "lean-kernel-arena/_results")
    ap.add_argument("--out", type=pathlib.Path, default=ROOT / "profiling/raw/arena-local-latest.json")
    args = ap.parse_args()

    by_checker = collections.defaultdict(list)
    for f in sorted(args.results_dir.glob("*.json")):
        r = json.load(open(f))
        by_checker[r["checker"]].append(r)

    # Aggregate totals use the tests measured for every checker, so a test
    # added for only some checkers (e.g. mathlib for aitp/aitp4) is kept in
    # "tests"/"large" but does not skew the comparison totals.
    common_tests = set.intersection(*(set(r["test"] for r in rows) for rows in by_checker.values())) if by_checker else set()

    summary = {}
    for name, rows in sorted(by_checker.items()):
        common_rows = [r for r in rows if r["test"] in common_tests]
        def tot(key, pred=lambda r: True):
            return sum((r.get(key) or 0) for r in rows if r["test"] in common_tests and pred(r))
        s = {
            "n": len(common_rows),
            "correct": sum(1 for r in common_rows if r.get("correctness") == "correct"),
            "incorrect": sum(1 for r in common_rows if r.get("correctness") == "incorrect"),
            "declined": sum(1 for r in common_rows if r.get("correctness") == "declined"),
            "error": sum(1 for r in common_rows if r.get("correctness") == "error"),
            "measured": len(rows),
            "correct_measured": sum(1 for r in rows if r.get("correctness") == "correct"),
            "false_accepts": [r["test"] for r in rows if r.get("status") == "accepted" and r.get("correctness") == "incorrect"],
            "total_wall_s": round(tot("wall_time"), 2),
            "total_cpu_s": round(tot("cpu_time"), 2),
            "total_instructions": int(tot("instructions")),
            "max_rss_bytes": max((r.get("max_rss") or 0) for r in common_rows) if common_rows else 0,
            "small_wall_s": round(tot("wall_time", lambda r: r["test"] not in BIG), 2),
            "perf_wall_s": round(tot("wall_time", lambda r: r["test"].startswith("perf/")), 2),
            "large": {},
            "tests": {},
        }
        for r in rows:
            s["tests"][r["test"]] = {
                "status": r.get("status"), "correctness": r.get("correctness"),
                "exit_code": r.get("exit_code"), "wall_s": r.get("wall_time"),
                "cpu_s": r.get("cpu_time"), "rss_bytes": r.get("max_rss"),
                "instructions": r.get("instructions"),
            }
            if r["test"] in BIG:
                s["large"][r["test"]] = s["tests"][r["test"]]
        summary[name] = s

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps({"source": f"lka.py run on this machine, results-dir={args.results_dir}",
                                     "checkers": summary}, indent=1), encoding="utf-8")
    print(f"wrote {args.out}\n")

    def best(field_fn, label, lower=True):
        vals = [(field_fn(s), n) for n, s in summary.items()]
        vals = [(v, n) for v, n in vals if v is not None]
        if not vals:
            return
        v, n = (min if lower else max)(vals)
        aitp = field_fn(summary.get("aitp", {})) if "aitp" in summary else None
        print(f"{label:34s} best={n} ({v})  aitp={aitp}")

    print("=== field winners (lower is better unless noted) ===")
    for label, fn in [
        ("correct (higher)", lambda s: -s.get("correct", 0)),
        (f"total wall_s ({len(common_tests)} common tests)", lambda s: s.get("total_wall_s")),
        ("small wall_s (excl large)", lambda s: s.get("small_wall_s")),
        ("perf/* wall_s", lambda s: s.get("perf_wall_s")),
        ("total cpu_s", lambda s: s.get("total_cpu_s")),
        ("total instructions", lambda s: s.get("total_instructions")),
        ("max rss bytes", lambda s: s.get("max_rss_bytes")),
    ]:
        best(fn, label)
    for t in BIG:
        if not any(t in s.get("large", {}) for s in summary.values()):
            continue
        for metric, key in [("wall_s", "wall_s"), ("rssMiB", "rss_bytes"), ("instr_B", "instructions")]:
            def make(t=t, key=key, metric=metric):
                def fn(s):
                    rec = s.get("large", {}).get(t, {})
                    if rec.get("correctness") != "correct":
                        return None  # exclude incorrect/declined/error results from per-test best
                    v = rec.get(key)
                    if v is None:
                        return None
                    return round(v / 2**20, 1) if metric == "rssMiB" else (round(v / 1e9, 2) if metric == "instr_B" else round(v, 2))
                return fn
            best(make(), f"{t} {metric}")


if __name__ == "__main__":
    main()
