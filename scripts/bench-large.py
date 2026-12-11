#!/usr/bin/env python3
"""Large-dataset benchmark & phase-breakdown profiler for AITP.

Measures external wall time, CPU time (user + sys), max RSS, declaration rate,
diag-on vs diag-off overhead, internal phase breakdown (Reader / Arena /
Scheduler / Kernel / NbE / fast_eval / GC), and same-machine comparison against
an external reference checker (e.g. official `leanchecker --from-export`).
"""

import argparse
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile


DEFAULT_LARGE_DIR = Path("/home/wogikaze/wgkz/lean-kernel-arena/_build/tests")
DEFAULT_CASES = [
    "reachability",
    "init",
    "std",
    "con-leche",
    "cedar",
    "navier-stokes-euler",
    "cslib",
    "mathlib",
]
CHECKED_RE = re.compile(r"checked\s+(\d+)\s+declaration")


def run_timed(cmd: list[str], path: Path, env_overrides: dict[str, str], timeout: float):
    env = os.environ.copy()
    for k in list(env):
        if k.startswith("AITP_"):
            del env[k]
    env.update(env_overrides)
    with tempfile.NamedTemporaryFile("r+", delete=False) as tf:
        tfile = tf.name
    full_cmd = ["/usr/bin/time", "-f", "%e %U %S %M %x", "-o", tfile] + cmd + [str(path)]
    try:
        proc = subprocess.run(
            full_cmd,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=timeout,
            text=True,
        )
        time_line = Path(tfile).read_text(encoding="utf-8").strip().splitlines()[-1]
        parts = time_line.split()
        wall, user, syst, rss_kb, code = (
            float(parts[0]),
            float(parts[1]),
            float(parts[2]),
            int(parts[3]),
            int(parts[4]),
        )
        decls = None
        for text in (proc.stdout, proc.stderr):
            m = CHECKED_RE.search(text)
            if m:
                decls = int(m.group(1))
                break
        return {
            "wall_s": wall,
            "user_s": user,
            "sys_s": syst,
            "cpu_s": round(user + syst, 3),
            "rss_mib": round(rss_kb / 1024.0, 1),
            "exit_code": code,
            "decls": decls,
            "decls_per_s": round(decls / wall, 1) if decls and wall > 0 else None,
            "stderr_tail": proc.stderr.strip().splitlines()[-3:],
        }
    except subprocess.TimeoutExpired:
        return {
            "wall_s": timeout,
            "user_s": None,
            "sys_s": None,
            "cpu_s": None,
            "rss_mib": None,
            "exit_code": -1,
            "decls": None,
            "decls_per_s": None,
            "stderr_tail": ["timeout"],
        }
    finally:
        try:
            os.unlink(tfile)
        except OSError:
            pass


def run_profiled(prof_bin: Path, path: Path, timeout: float):
    with tempfile.NamedTemporaryFile("r+", suffix=".json", delete=False) as tf:
        jfile = tf.name
    try:
        res = run_timed(
            [str(prof_bin)],
            path,
            {"AITP_PROF": "json", "AITP_PROF_JSON": jfile},
            timeout,
        )
        raw = Path(jfile).read_text(encoding="utf-8").strip()
        prof = json.loads(raw) if raw else None
        res["profile"] = prof
        return res
    finally:
        try:
            os.unlink(jfile)
        except OSError:
            pass


def fmt_spans(prof: dict) -> str:
    if not prof or "spans" not in prof:
        return "—"
    want = [
        "load",
        "reader_io",
        "reader_scan",
        "arena_apply",
        "parallel_check",
        "scheduler_seed",
        "check_decl",
        "nbe_check",
        "nbe_reset",
        "fallback_kernel",
        "fast_eval_bool",
        "fast_eval_disprove",
        "fast_eval_gc",
    ]
    by_name = {s["name"]: s for s in prof["spans"]}
    parts = []
    for k in want:
        if k in by_name:
            s = by_name[k]
            secs = s.get("inclusive_ns", 0) / 1e9
            self_s = s.get("self_ns", 0) / 1e9
            parts.append(f"{k}={secs:.2f}s(self={self_s:.2f}s,n={s.get('calls', 0)})")
    return ", ".join(parts)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--large-dir", type=Path, default=DEFAULT_LARGE_DIR)
    ap.add_argument("--binary", type=Path, default=Path("target/release/aitp"))
    ap.add_argument("--prof-binary", type=Path, default=Path("target/prof-build/release/aitp"))
    ap.add_argument("--cases", nargs="*", default=DEFAULT_CASES)
    ap.add_argument("--diag-cases", nargs="*", default=["reachability", "init", "std", "cedar"])
    ap.add_argument("--prof-cases", nargs="*", default=["reachability", "init", "std", "con-leche", "cedar", "cslib"])
    ap.add_argument("--reference", type=str, default=None)
    ap.add_argument("--ref-cases", nargs="*", default=["reachability", "init", "std"])
    ap.add_argument("--timeout", type=float, default=900.0)
    ap.add_argument("--output", type=Path, default=Path("target/large-bench.json"))
    args = ap.parse_args()

    report = {"cases": {}, "diag_compare": {}, "profile": {}, "reference": {}}

    print("=== 1. Release Benchmark (AITP_DIAG=off) ===", flush=True)
    for name in args.cases:
        p = args.large_dir / f"{name}.ndjson"
        if not p.exists():
            print(f"  {name}: MISSING ({p})", flush=True)
            continue
        size_mb = p.stat().st_size / (1024 * 1024)
        res = run_timed([str(args.binary)], p, {}, args.timeout)
        res["size_mib"] = round(size_mb, 1)
        report["cases"][name] = res
        print(
            f"  {name:22s} | {size_mb:7.1f} MiB | wall {res['wall_s']:7.2f}s | "
            f"cpu {res['cpu_s'] or 0:8.2f}s | rss {res['rss_mib'] or 0:7.1f} MiB | "
            f"decls {res['decls'] or 0:7d} ({res['decls_per_s'] or 0:7.1f}/s) | exit={res['exit_code']}",
            flush=True,
        )

    print("\n=== 2. Diag ON (AITP_DIAG=basic) vs OFF Overhead ===", flush=True)
    for name in args.diag_cases:
        p = args.large_dir / f"{name}.ndjson"
        if not p.exists():
            continue
        with tempfile.NamedTemporaryFile(suffix=".diag.ndjson", delete=False) as tf:
            dlog = tf.name
        try:
            res_diag = run_timed(
                [str(args.binary)], p, {"AITP_DIAG": "basic", "AITP_DIAG_LOG": dlog}, args.timeout
            )
        finally:
            try:
                os.unlink(dlog)
            except OSError:
                pass
        base = report["cases"].get(name)
        delta_pct = (
            ((res_diag["wall_s"] - base["wall_s"]) / base["wall_s"] * 100.0)
            if base and base["wall_s"] > 0
            else None
        )
        report["diag_compare"][name] = {"diag_basic": res_diag, "delta_pct": round(delta_pct, 2) if delta_pct is not None else None}
        print(
            f"  {name:22s} | off={base['wall_s'] if base else 0:6.2f}s | "
            f"basic={res_diag['wall_s']:6.2f}s ({delta_pct:+.1f}%) | "
            f"rss={res_diag['rss_mib']} MiB | exit={res_diag['exit_code']}",
            flush=True,
        )

    if args.prof_binary.exists():
        print("\n=== 3. Phase Breakdown (--features profile, AITP_PROF=json) ===", flush=True)
        for name in args.prof_cases:
            p = args.large_dir / f"{name}.ndjson"
            if not p.exists():
                continue
            res_p = run_profiled(args.prof_binary, p, args.timeout)
            report["profile"][name] = res_p
            print(f"  {name:22s} | wall {res_p['wall_s']:7.2f}s | {fmt_spans(res_p.get('profile'))}", flush=True)

    if args.reference:
        ref_cmd = shlex.split(args.reference)
        print("\n=== 4. Reference Checker Comparison (same machine) ===", flush=True)
        for name in args.ref_cases:
            p = args.large_dir / f"{name}.ndjson"
            if not p.exists():
                continue
            res_r = run_timed(ref_cmd, p, {}, args.timeout)
            report["reference"][name] = res_r
            base = report["cases"].get(name)
            speedup = (res_r["wall_s"] / base["wall_s"]) if base and base["wall_s"] > 0 else None
            print(
                f"  {name:22s} | ref {res_r['wall_s']:7.2f}s ({res_r['rss_mib']} MiB) | "
                f"aitp {base['wall_s'] if base else 0:7.2f}s ({base['rss_mib'] if base else 0} MiB) | "
                f"speedup {speedup:.2f}x" if speedup else f"  {name:22s} | ref {res_r['wall_s']:7.2f}s",
                flush=True,
            )

    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nSaved full benchmark report to {args.output}")


if __name__ == "__main__":
    main()
