#!/usr/bin/env python3
"""Paired A/B of two aitp binaries: perf stat -> GNU time -> binary.

Usage: ab.py OUT.tsv REPS BASE TRIAL CASE...
Records the binary's own exit status (GNU time's child is the binary),
instructions:u, perf duration_time, max RSS; alternates which variant runs
first per repetition; compares stdout/stderr of base and trial per run pair.
Env (e.g. AITP_THREADS) is inherited unchanged by both.
PC_MODE=evict|warm resets the page cache of both binaries before each run.
"""
import os, subprocess, sys, tempfile

out, reps, base, trial, cases = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4], sys.argv[5:]
f = open(out, "a")
if f.tell() == 0:
    f.write("case\trep\tvariant\texpected\texit\tok\tinstructions_u\trunning_pct\tduration_ns\tuser_s\tsys_s\trss_kib\tsame_output\n")


PC = os.environ.get("PC_MODE", "none")
HERE = os.path.dirname(os.path.abspath(__file__))


def run(binary, case):
    if PC != "none":
        # Same page-cache state for both variants: evict (cold) or evict and
        # read back (warm) both binaries before every run.
        subprocess.run([sys.executable, "-I", f"{HERE}/pc.py", PC, base, trial], check=True)
    with tempfile.TemporaryDirectory() as td:
        pf, tf = f"{td}/perf", f"{td}/time"
        p = subprocess.run(["perf", "stat", "-x", ";", "-o", pf, "-e", "instructions:u", "-e", "duration_time", "--",
                            "/usr/bin/time", "-f", "%x %U %S %M", "-o", tf, "--", binary, case],
                           capture_output=True, env=dict(os.environ, LC_ALL="C"), timeout=900)
        ins = pct = dur = ""
        for line in open(pf):
            q = line.strip().split(";")
            if len(q) > 4 and q[2].startswith("instructions"):
                ins, pct = q[0], q[4]
            if len(q) > 2 and q[2].startswith("duration_time"):
                dur = q[0]
        lines = open(tf).read().strip().splitlines()
        if any("terminated by signal" in l for l in lines):
            code = "signal"
            _, user, sys_, rss = lines[-1].split()
        else:
            code, user, sys_, rss = lines[-1].split()
        return code, ins, pct, dur, user, sys_, rss, p.stdout, p.stderr


for rep in range(1, reps + 1):
    for case in cases:
        expected = "1" if "/bad/" in case else "0"
        order = [("base", base), ("trial", trial)]
        if rep % 2 == 0:
            order.reverse()
        res = {}
        for label, binary in order:
            res[label] = run(binary, case)
        same = int(res["base"][7] == res["trial"][7] and res["base"][8] == res["trial"][8])
        name = case.split("/tests/")[-1]
        for label in ("base", "trial"):
            code, ins, pct, dur, user, sys_, rss, _, _ = res[label]
            f.write(f"{name}\t{rep}\t{label}\t{expected}\t{code}\t{int(code == expected)}\t{ins}\t{pct}\t{dur}\t{user}\t{sys_}\t{rss}\t{same}\n")
        f.flush()
