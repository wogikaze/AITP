#!/usr/bin/env python3
"""Compare AITP against the latest Lean Kernel Arena checkers (same machine).

Kernels (latest available on this machine):
  aitp        target/release/aitp (default threads, size-based)
  aitp4       target/release/aitp with AITP_THREADS=4 (arena thread-normalized)
  official    leanchecker from Lean v4.36.0 toolchain (--from-export)
  nanoda      nanoda_bin from Lean v4.36.0 toolchain (arena config, 4 threads, stdin)
  lean4lean   lean4lean from Lean v4.36.0 toolchain (--import)
  con-leche   con-leche from Lean v4.36.0 toolchain (--verified --jobs=4)
  con-ron     con-ron from Lean v4.36.0 toolchain (--verified --jobs=4)
  slean       kcheck from vjeux/slean v4.36.0-slean.1.2.0 toolchain (check -j 4)

Measurement: external wall-clock + max RSS via /usr/bin/time -v style format
'%e %U %S %M %x', one kernel at a time (sequential). Rows are appended to TSV
and flushed per case, so a run can be resumed: recorded (kernel,case,run)
tuples are skipped unless --force.

Usage:
  python3 scripts/compare-latest.py --kernels aitp,aitp4,official --suite small
  python3 scripts/compare-latest.py --kernels aitp --suite large --repeat-aitp 3
Output: profiling/raw/latest-compare.tsv (+ .json summary written at end of each invocation)
"""

import argparse
import csv
import hashlib
import json
import os
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TC436 = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin"
SLEAN = Path.home() / ".elan/toolchains/vjeux--slean---v4.36.0-slean.1.2.0/bin"
LARGE_DIR = ROOT.parent / "lean-kernel-arena/_build/tests"
LARGE_CASES = ["init-prelude", "reachability", "init", "std", "cedar", "mathlib",
               "cslib", "con-leche", "navier-stokes-euler"]
EXPECTED = {"good": "accept", "bad": "reject", "large": "accept"}

NANODA_CONFIG = {
    "use_stdin": True,
    "nat_extension": True,
    "string_extension": True,
    "unpermitted_axiom_hard_error": False,
    "unsafe_permit_all_axioms": True,
    "num_threads": 4,
    "stack_size_bytes": 268435456,
}


def kernel_cmds():
    """name -> (argv builder(file)->list, stdin_from_file, env_extra, binary_for_hash)"""
    nanoda_cfg = Path(tempfile.gettempdir()) / "aitp-nanoda-config.json"
    nanoda_cfg.write_text(json.dumps(NANODA_CONFIG))
    return {
        "aitp": (lambda f: [str(ROOT / "target/release/aitp"), str(f)], False, {}, ROOT / "target/release/aitp"),
        "aitp4": (lambda f: [str(ROOT / "target/release/aitp"), str(f)], False, {"AITP_THREADS": "4"}, ROOT / "target/release/aitp"),
        "official": (lambda f: [str(TC436 / "leanchecker"), "--from-export", str(f)], False, {}, TC436 / "leanchecker"),
        "nanoda": (lambda f: [str(TC436 / "nanoda_bin"), str(nanoda_cfg)], True, {}, TC436 / "nanoda_bin"),
        "lean4lean": (lambda f: [str(TC436 / "lean4lean"), "--import", str(f)], False, {}, TC436 / "lean4lean"),
        "con-leche": (lambda f: [str(TC436 / "con-leche"), "--verified", "--jobs=4", str(f)], False, {}, TC436 / "con-leche"),
        "con-ron": (lambda f: [str(TC436 / "con-ron"), "--verified", "--jobs=4", str(f)], False, {}, TC436 / "con-ron"),
        "slean": (lambda f: [str(SLEAN / "kcheck"), "check", str(f), "-j", "4"], False, {}, SLEAN / "kcheck"),
    }


def sha256(p: Path):
    if not p.exists():
        return None
    h = hashlib.sha256()
    with open(p, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()[:16]


def run_once(argv, stdin_file, env_extra, timeout, kernel_name="", instructions=False):
    env = {k: v for k, v in os.environ.items() if not k.startswith("AITP_")}
    env.update(env_extra)
    with tempfile.NamedTemporaryFile("r+", delete=False) as tf:
        tfile = tf.name
    pfile = None
    if instructions:
        tf2 = tempfile.NamedTemporaryFile("r+", delete=False)
        tf2.close()
        pfile = tf2.name
        argv = ["/usr/local/bin/perf", "stat", "-e", "instructions:u", "-x ", "-o", pfile] + argv
    full = ["/usr/bin/time", "-f", "%e %U %S %M %x", "-o", tfile] + argv
    stdin_handle = open(stdin_file, "rb") if stdin_file else subprocess.DEVNULL
    try:
        proc = subprocess.Popen(
            full, env=env, stdin=stdin_handle,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            text=True, start_new_session=True,
        )
        try:
            out, err = proc.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, 9)
            out, err = proc.communicate()
            return {"wall_s": timeout, "user_s": None, "sys_s": None, "rss_mib": None,
                    "exit_code": -1, "outcome": "timeout", "instructions": None,
                    "stderr_tail": (err or "").strip().splitlines()[-2:]}
        line = Path(tfile).read_text(encoding="utf-8").strip().splitlines()[-1]
        wall, user, syst, rss_kb, code = line.split()
        code = int(code)
        if kernel_name == "nanoda":
            # arena yaml wrapper: 0->accept, 2->decline, else reject (101 panic counts as reject)
            outcome = "accept" if code == 0 else ("decline" if code == 2 else "reject")
        else:
            outcome = "accept" if code == 0 else ("reject" if code == 1 else ("decline" if code == 2 else "error"))
        instr = None
        if pfile:
            try:
                for ln in Path(pfile).read_text(encoding="utf-8").splitlines():
                    parts = ln.split()
                    if len(parts) >= 2 and parts[0].isdigit():
                        instr = int(parts[0])
            except OSError:
                pass
            try:
                os.unlink(pfile)
            except OSError:
                pass
        return {"wall_s": float(wall), "user_s": float(user), "sys_s": float(syst),
                "rss_mib": round(int(rss_kb) / 1024.0, 1), "exit_code": code,
                "outcome": outcome, "instructions": instr,
                "stdout_tail": (out or "").strip().splitlines()[-2:],
                "stderr_tail": (err or "").strip().splitlines()[-2:]}
    finally:
        if stdin_handle not in (None, subprocess.DEVNULL):
            stdin_handle.close()
        try:
            os.unlink(tfile)
        except OSError:
            pass


def collect_cases(suite, filt):
    cases = []  # (group, rel_name, path)
    if suite in ("small", "both"):
        for group in ("good", "bad"):
            base = ROOT / "target/arena" / group
            for p in sorted(base.rglob("*.ndjson")):
                rel = f"{group}/{p.relative_to(base)}"
                if filt and filt not in rel:
                    continue
                cases.append((group, rel, p))
    if suite in ("large", "both"):
        for name in LARGE_CASES:
            p = LARGE_DIR / f"{name}.ndjson"
            if not p.exists():
                continue
            if filt and filt not in name:
                continue
            cases.append(("large", name, p))
    return cases


def load_done(tsv: Path):
    done = set()
    if tsv.exists():
        with open(tsv, newline="") as fh:
            for row in csv.DictReader(fh, delimiter="\t"):
                done.add((row["kernel"], row["case"], row["run"]))
    return done


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--kernels", default="aitp")
    ap.add_argument("--suite", choices=["small", "large", "both"], default="small")
    ap.add_argument("--filter", default=None, help="substring filter on case name")
    ap.add_argument("--timeout-small", type=float, default=60.0)
    ap.add_argument("--timeout-large", type=float, default=900.0)
    ap.add_argument("--repeat-aitp", type=int, default=1, help="repeats for aitp/aitp4 on large")
    ap.add_argument("--repeat-others", type=int, default=1, help="repeats for other kernels on large")
    ap.add_argument("--instructions-small", action="store_true", help="also measure instructions on small cases (wall gets perf-spawn overhead; use a separate pass)")
    ap.add_argument("--no-instructions-large", action="store_true")
    ap.add_argument("--force", action="store_true")
    ap.add_argument("--output", type=Path, default=ROOT / "profiling/raw/latest-compare.tsv")
    args = ap.parse_args()

    kernels = kernel_cmds()
    wanted = [k.strip() for k in args.kernels.split(",") if k.strip()]
    for k in wanted:
        if k not in kernels:
            sys.exit(f"unknown kernel {k}; have {sorted(kernels)}")
    cases = collect_cases(args.suite, args.filter)
    done = set() if args.force else load_done(args.output)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    newfile = args.force or not args.output.exists()
    fields = ["kernel", "suite", "case", "run", "expected", "outcome", "exit_code",
              "wall_s", "user_s", "sys_s", "cpu_s", "rss_mib", "instructions", "threads_note"]
    fh = open(args.output, "a", newline="")
    w = csv.DictWriter(fh, fieldnames=fields, delimiter="\t")
    if newfile:
        w.writeheader()
        fh.flush()

    meta = {
        "date": time.strftime("%Y-%m-%d %H:%M:%S %z"),
        "aitp_git": subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True).stdout.strip(),
        "arena_local_rev": subprocess.run(["git", "-C", str(ROOT.parent / "lean-kernel-arena"), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip(),
        "arena_remote_rev": subprocess.run(["git", "-C", str(ROOT.parent / "lean-kernel-arena"), "rev-parse", "origin/master"], capture_output=True, text=True).stdout.strip(),
        "lean436": subprocess.run([str(TC436 / "lean"), "--version"], capture_output=True, text=True).stdout.strip(),
        "slean_lean": subprocess.run([str(SLEAN / "lean"), "--version"], capture_output=True, text=True).stdout.strip(),
        "binaries_sha256_16": {k: sha256(v[3]) for k, v in kernels.items()},
        "machine": subprocess.run(["bash", "-c", "grep -m1 'model name' /proc/cpuinfo; nproc; free -m | awk '/^Mem/{print $2\" MiB RAM\"}'"], capture_output=True, text=True).stdout.strip().splitlines(),
    }
    print(json.dumps(meta, indent=1), flush=True)

    total = 0
    for kname in wanted:
        build, use_stdin, env_extra, _ = kernels[kname]
        for group, rel, path in cases:
            timeout = args.timeout_small if group != "large" else args.timeout_large
            repeats = 1 if group != "large" else (args.repeat_aitp if kname.startswith("aitp") else args.repeat_others)
            for run in range(1, repeats + 1):
                if (kname, rel, str(run)) in done:
                    continue
                t0 = time.time()
                instr = args.instructions_small if group != "large" else not args.no_instructions_large
                res = run_once(build(path), path if use_stdin else None, env_extra, timeout,
                               kernel_name=kname, instructions=instr)
                cpu = None
                if res["user_s"] is not None:
                    cpu = round(res["user_s"] + res["sys_s"], 3)
                row = {"kernel": kname, "suite": group, "case": rel, "run": run,
                       "expected": EXPECTED[group], "outcome": res["outcome"],
                       "exit_code": res["exit_code"], "wall_s": res["wall_s"],
                       "user_s": res["user_s"], "sys_s": res["sys_s"], "cpu_s": cpu,
                       "rss_mib": res["rss_mib"], "instructions": res.get("instructions"),
                       "threads_note": env_extra.get("AITP_THREADS", "auto" if kname == "aitp" else ("4" if kname not in ("official", "lean4lean") else "1"))}
                w.writerow(row)
                fh.flush()
                total += 1
                el = time.time() - t0
                print(f"[{total}] {kname:10s} {rel:55s} run{run} {res['outcome']:8s} "
                      f"wall={res['wall_s']:.2f}s rss={res['rss_mib']}MiB exit={res['exit_code']} ({el:.1f}s)", flush=True)
    fh.close()

    # summary
    rows = list(csv.DictReader(open(args.output, newline=""), delimiter="\t"))
    summary = {"meta": meta, "kernels": {}}
    for kname in sorted({r["kernel"] for r in rows}):
        s = {"good": {}, "bad": {}, "large": {}}
        for group in ("good", "bad"):
            gr = [r for r in rows if r["kernel"] == kname and r["suite"] == group]
            if not gr:
                continue
            correct = sum(1 for r in gr if r["outcome"] == r["expected"])
            walls = [float(r["wall_s"]) for r in gr if r["wall_s"] not in ("", None)]
            s[group] = {
                "n": len(gr), "correct": correct,
                "false_accepts": [r["case"] for r in gr if group == "bad" and r["outcome"] == "accept"],
                "false_rejects": [r["case"] for r in gr if group == "good" and r["outcome"] != "accept" and r["outcome"] != "timeout"],
                "timeouts": [r["case"] for r in gr if r["outcome"] == "timeout"],
                "total_wall_s": round(sum(walls), 2),
                "median_wall_s": round(statistics.median(walls), 4) if walls else None,
                "max_rss_mib": max((float(r["rss_mib"]) for r in gr if r["rss_mib"] not in ("", "None")), default=None),
            }
        large = {}
        for r in rows:
            if r["kernel"] == kname and r["suite"] == "large":
                large.setdefault(r["case"], []).append(r)
        for cname, rs in sorted(large.items()):
            walls = [float(r["wall_s"]) for r in rs]
            instrs = [int(float(r["instructions"])) for r in rs if r.get("instructions") not in ("", "None", None)]
            large[cname] = {
                "runs": [{"wall_s": float(r["wall_s"]), "cpu_s": float(r["cpu_s"]) if r["cpu_s"] not in ("", "None") else None,
                          "rss_mib": float(r["rss_mib"]) if r["rss_mib"] not in ("", "None") else None,
                          "instructions": int(float(r["instructions"])) if r.get("instructions") not in ("", "None", None) else None,
                          "outcome": r["outcome"]} for r in rs],
                "median_wall_s": round(statistics.median(walls), 2),
                "median_instructions": int(statistics.median(instrs)) if instrs else None,
                "decls": rs[0].get("decls"),
            }
        s["large"] = large
        summary["kernels"][kname] = s
    out_json = args.output.with_suffix(".json")
    out_json.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"saved {args.output} and {out_json}")


if __name__ == "__main__":
    main()
