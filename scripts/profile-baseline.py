#!/usr/bin/env python3
"""Detailed baseline profiling for the 110s/4-repo target.

Runs, appends one JSON record per run to --out (JSONL, resumable by hand):
  A release-off xN repeats (all large cases, round-robin)
  B load-only (unsafe-skip-checks binary, AITP_LOAD_ONLY=1)  [Reader+Arena floor]
  C prof-json (profile-feature binary, AITP_PROF=json)       [spans+allocs]
  D diag-detailed, E sigprof sampler, F thread scaling
External /usr/bin/time -v wall/user/sys/maxRSS for every run.
"""
import argparse, json, os, re, subprocess, sys, tempfile, time
from pathlib import Path

LARGE = Path("../lean-kernel-arena/_build/tests")
CASES = ["reachability", "init", "std", "con-leche", "cedar", "navier-stokes-euler", "cslib", "mathlib"]
DECLS = {"reachability": 4413, "init": 58547, "std": 101146, "con-leche": 36747,
         "cedar": 146058, "navier-stokes-euler": 126468, "cslib": 401985, "mathlib": 721845}
RE = re.compile(r"checked\s+(\d+)\s+declaration")

def timed(binpath, ndjson, env_extra, timeout=3600, label=""):
    env = {k: v for k, v in os.environ.items() if not k.startswith("AITP_")}
    env.update(env_extra)
    with tempfile.NamedTemporaryFile("r+", delete=False) as tf:
        tfile = tf.name
    t0 = time.time()
    try:
        p = subprocess.run(["/usr/bin/time", "-f", "%e %U %S %M %x", "-o", tfile, str(binpath), str(ndjson)],
                           env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=timeout)
        wall_py = time.time() - t0
        line = Path(tfile).read_text().strip().splitlines()[-1].split()
        wall, user, syst, rss_kb, code = float(line[0]), float(line[1]), float(line[2]), int(line[3]), int(line[4])
        text = p.stdout + p.stderr
        m = RE.search(text)
        decls = int(m.group(1)) if m else None
        slow = [l for l in p.stderr.splitlines() if "slow:" in l][:200]
        return {"label": label, "wall_s": wall, "wall_py_s": round(wall_py, 2), "user_s": user, "sys_s": syst,
                "cpu_s": round(user + syst, 2), "maxrss_mib": round(rss_kb / 1024, 1), "maxrss_bytes": rss_kb * 1024,
                "exit_code": code, "decls": decls, "slow_lines": slow,
                "stderr_tail": p.stderr.strip().splitlines()[-5:], "stdout_tail": p.stdout.strip().splitlines()[-2:]}
    except subprocess.TimeoutExpired as e:
        return {"label": label, "wall_s": timeout, "user_s": None, "sys_s": None, "cpu_s": None,
                "maxrss_mib": None, "exit_code": -1, "decls": None, "stderr_tail": ["TIMEOUT"]}
    finally:
        try: os.unlink(tfile)
        except OSError: pass

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--phase", required=True, choices=["A", "B", "C", "D", "E", "F"])
    ap.add_argument("--cases", nargs="*", default=CASES)
    ap.add_argument("--repeats", type=int, default=3)
    ap.add_argument("--out", type=Path, default=Path("profiling/raw/runs.jsonl"))
    ap.add_argument("--release", type=Path, default=Path("target/release/aitp"))
    ap.add_argument("--profbin", type=Path, default=Path("target/prof-build/release/aitp"))
    ap.add_argument("--loadbin", type=Path, default=Path("target/loadonly-build/release/aitp"))
    args = ap.parse_args()
    args.out.parent.mkdir(parents=True, exist_ok=True)
    rec = lambda d: print(json.dumps(d), flush=True) or open(args.out, "a").write(json.dumps(d) + "\n")

    if args.phase == "A":
        for r in range(1, args.repeats + 1):
            for c in args.cases:
                p = LARGE / f"{c}.ndjson"
                if not p.exists(): continue
                res = timed(args.release, p, {}, label=f"A{r}")
                res.update(phase="A_release_off", case=c, repeat=r, size_bytes=p.stat().st_size,
                           mbps=round(p.stat().st_size / res["wall_s"] / 1e6, 1) if res["wall_s"] else None,
                           decls_per_s=round((res["decls"] or DECLS.get(c, 0)) / res["wall_s"], 1) if res["wall_s"] else None)
                rec(res)
    elif args.phase == "B":
        for r in range(1, args.repeats + 1):
            for c in args.cases:
                p = LARGE / f"{c}.ndjson"
                if not p.exists(): continue
                res = timed(args.loadbin, p, {"AITP_LOAD_ONLY": "1"}, label=f"B{r}")
                res.update(phase="B_load_only", case=c, repeat=r, size_bytes=p.stat().st_size,
                           mbps=round(p.stat().st_size / res["wall_s"] / 1e6, 1) if res["wall_s"] else None)
                rec(res)
    elif args.phase == "C":
        for c in args.cases:
            p = LARGE / f"{c}.ndjson"
            if not p.exists(): continue
            with tempfile.NamedTemporaryFile("r+", suffix=".json", delete=False) as tf: jf = tf.name
            res = timed(args.profbin, p, {"AITP_PROF": "json", "AITP_PROF_JSON": jf}, label="C")
            prof = None
            try:
                raw = Path(jf).read_text().strip()
                prof = json.loads(raw) if raw else None
            except Exception as e:
                print("prof parse err", e, flush=True)
            finally:
                try: os.unlink(jf)
                except OSError: pass
            res.update(phase="C_prof_json", case=c, repeat=1, size_bytes=p.stat().st_size, profile=prof)
            rec(res)
    elif args.phase == "D":
        for c in args.cases:
            p = LARGE / f"{c}.ndjson"
            if not p.exists(): continue
            log = Path(f"profiling/raw/diag-{c}.ndjson")
            res = timed(args.release, p, {"AITP_DIAG": "detailed", "AITP_DIAG_LOG": str(log), "AITP_DIAG_SLOW": "0.5"}, label="D")
            res.update(phase="D_diag_detailed", case=c, size_bytes=p.stat().st_size, diag_log=str(log),
                       diag_log_bytes=log.stat().st_size if log.exists() else None)
            rec(res)
    elif args.phase == "E":
        for c in args.cases:
            p = LARGE / f"{c}.ndjson"
            if not p.exists(): continue
            samp = Path(f"profiling/raw/sigprof-{c}.txt")
            res = timed(args.profbin, p, {"AITP_PROFILE": str(samp)}, label="E")
            rep = ""
            if samp.exists():
                q = subprocess.run(["python3", "scripts/profile-report.py", str(args.profbin), str(samp), "60"],
                                   capture_output=True, text=True)
                rep = q.stdout; Path(f"profiling/raw/sigprof-{c}.report.txt").write_text(rep)
            res.update(phase="E_sigprof", case=c, size_bytes=p.stat().st_size, sigprof_report=rep[:12000])
            rec(res)
    elif args.phase == "F":
        for c in args.cases:
            for th in [1, 2, 4, 8, 12]:
                p = LARGE / f"{c}.ndjson"
                if not p.exists(): continue
                res = timed(args.release, p, {"AITP_THREADS": str(th)}, label=f"F{th}")
                res.update(phase="F_thread_scaling", case=c, threads=th, size_bytes=p.stat().st_size)
                rec(res)

if __name__ == "__main__":
    main()
