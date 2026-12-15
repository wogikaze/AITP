#!/usr/bin/env python3
"""N-variant version of ab.py: perf stat -> GNU time -> binary.
Usage: abn.py OUT.tsv REPS label=BIN[,label=BIN...] CASE...
PC_MODE=evict|warm resets the page cache of every variant's binary before each
run. Variant order rotates per repetition; stdout/stderr are compared with the
first variant's."""
import os, subprocess, sys, tempfile
out, reps, spec, cases = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4:]
variants = [tuple(x.split("=", 1)) for x in spec.split(",")]
bins = [b for _, b in variants]
PC = os.environ.get("PC_MODE", "none")
HERE = os.path.dirname(os.path.abspath(__file__))
f = open(out, "a")
if f.tell() == 0:
    f.write("case\trep\tvariant\texpected\texit\tok\tinstructions_u\trunning_pct\tduration_ns\tuser_s\tsys_s\trss_kib\tsame_output\n")


def run(binary, case):
    if PC != "none":
        subprocess.run([sys.executable, "-I", f"{HERE}/pc.py", PC, *bins], check=True)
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
        code, user, sys_, rss = lines[-1].split()
        if any("terminated by signal" in l for l in lines):
            code = "signal"
        return code, ins, pct, dur, user, sys_, rss, p.stdout, p.stderr


for rep in range(1, reps + 1):
    for case in cases:
        expected = "1" if "/bad/" in case else "0"
        k = (rep - 1) % len(variants)
        order = variants[k:] + variants[:k]
        res = {label: run(b, case) for label, b in order}
        ref = res[variants[0][0]]
        name = case.split("/tests/")[-1]
        for label, _ in variants:
            r = res[label]
            same = int(r[7] == ref[7] and r[8] == ref[8])
            f.write(f"{name}\t{rep}\t{label}\t{expected}\t{r[0]}\t{int(r[0] == expected)}\t{r[1]}\t{r[2]}\t{r[3]}\t{r[4]}\t{r[5]}\t{r[6]}\t{same}\n")
        f.flush()
