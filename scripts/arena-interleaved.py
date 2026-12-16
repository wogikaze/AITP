#!/usr/bin/env python3
# /// script
# dependencies = [
#     "jinja2>=3.1.6",
#     "jsonschema>=4.26.0",
#     "markdown>=3.10",
#     "pyyaml>=6.0.3",
# ]
# ///
"""Run built lean-kernel-arena checkers test by test, interleaved.

`lka.py run` runs one checker over every test before the next checker, so
checkers measured minutes or days apart see different machine load. This
driver uses lka.py's own measurement (`run_checker_on_test`: perf stat +
GNU time, the test's timeout) but loops over tests first and runs every
checker on a test before moving on, so all checkers share the same
conditions. Results go to the arena's `_results/` as with `lka.py run`.

Run from the arena checkout so its dependencies are available:

    cd ../lean-kernel-arena
    uv run ../AITP/scripts/arena-interleaved.py [--checker GLOB ...] [--test GLOB ...] [--exclude GLOB ...]
"""
import argparse
import fnmatch
import os
import sys
import time
from pathlib import Path

ARENA = Path(os.environ.get("ARENA_DIR", Path(__file__).resolve().parents[2] / "lean-kernel-arena"))
sys.path.insert(0, str(ARENA))
import lka  # noqa: E402


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    # extend: `--test a --test b` (as the workflow passes them) must mean both,
    # not just the last one.
    ap.add_argument("--checker", action="extend", nargs="+", help="checker name globs (default: all built)")
    ap.add_argument("--test", action="extend", nargs="+", help="test name globs (default: all built)")
    ap.add_argument("--exclude", action="extend", nargs="+", help="test name globs to skip")
    args = ap.parse_args()
    args.checker = args.checker or ["*"]
    args.test = args.test or ["*"]
    args.exclude = args.exclude or []

    root = lka.get_project_root()
    build_dir = root / "_build" / "checkers"
    tests_dir = root / "_build" / "tests"
    results_dir = root / "_results"

    checkers = [c for c in lka.load_checkers()
                if (build_dir / c["name"]).exists()
                and any(fnmatch.fnmatch(c["name"], p) for p in args.checker)]
    tests = [t for t in lka.load_tests()
             if any(fnmatch.fnmatch(t["name"], p) for p in args.test)
             and not any(fnmatch.fnmatch(t["name"], p) for p in args.exclude)]
    if not checkers or not tests:
        print("nothing to run", file=sys.stderr)
        return 1

    test_hashes = lka.test_source_hashes()
    run_info = lka.run_provenance()
    for checker in checkers:
        checker["source_hash"] = lka.source_hash(checker, "checkers")
        checker["commit_date"] = lka.checker_commit_date(checker, build_dir)

    def provenance(checker: dict, test_name: str) -> dict:
        base_name = lka.base_test_name(test_name, test_hashes)
        data = {
            "checker_hash": checker["source_hash"],
            "test_hash": test_hashes[base_name] if base_name else None,
            **run_info,
        }
        if checker["commit_date"]:
            data["checker_commit_date"] = checker["commit_date"]
        return data

    print(f"{len(checkers)} checkers x {len(tests)} tests: {', '.join(c['name'] for c in checkers)}", flush=True)
    start = time.time()
    for i, test in enumerate(tests, 1):
        cells = []
        for checker in checkers:
            result = lka.run_checker_on_test(checker, test, build_dir, tests_dir, results_dir,
                                             provenance(checker, test["name"]))
            cells.append(f"{checker['name']}={result.get('correctness', 'error')[:4]}:{result['wall_time']:.2f}s")
        print(f"[{i}/{len(tests)} {time.time() - start:.0f}s] {test['name']}: {' '.join(cells)}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
