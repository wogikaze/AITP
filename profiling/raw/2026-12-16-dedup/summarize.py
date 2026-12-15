#!/usr/bin/env python3
"""Summarize measure.sh runs.tsv files: per dataset, base vs trial.

Usage: summarize.py RUNS.tsv...
Prints a Markdown table: instruction mean/min/spread, delta of means,
wall median, max RSS median, and the lowest perf running percentage.
"""
import csv
import statistics as st
import sys
from collections import defaultdict


def secs(hms: str) -> float:
    parts = [float(p) for p in hms.split(":")]
    total = 0.0
    for p in parts:
        total = total * 60 + p
    return total


rows = defaultdict(lambda: defaultdict(list))
order = []
for path in sys.argv[1:]:
    with open(path, newline="") as f:
        for r in csv.DictReader(f, delimiter="\t"):
            d = r["dataset"]
            if d not in order:
                order.append(d)
            rows[d][r["variant"]].append(
                (int(r["instructions_user"]), float(r["perf_running_pct"]),
                 secs(r["wall_hms"]), int(r["rss_kib"])))

print("| dataset | variant | n | instr mean (G) | instr min (G) | spread % | Δmean % | wall median s | wall Δ % | RSS median MiB | RSS Δ % | min running % |")
print("|---|---|---|---|---|---|---|---|---|---|---|---|")
for d in order:
    base = rows[d]["base"]
    for v in ("base", "trial"):
        xs = rows[d][v]
        if not xs:
            continue
        ins = [x[0] for x in xs]
        mean = st.mean(ins)
        spread = (max(ins) - min(ins)) / mean * 100
        wall = st.median(x[2] for x in xs)
        rss = st.median(x[3] for x in xs) / 1024
        run = min(x[1] for x in xs)
        if v == "base":
            dm = dw = dr = "—"
        else:
            bm = st.mean(x[0] for x in base)
            bw = st.median(x[2] for x in base)
            br = st.median(x[3] for x in base) / 1024
            dm = f"{(mean - bm) / bm * 100:+.3f}"
            dw = f"{(wall - bw) / bw * 100:+.1f}"
            dr = f"{(rss - br) / br * 100:+.1f}"
        print(f"| {d} | {v} | {len(xs)} | {mean / 1e9:.4f} | {min(ins) / 1e9:.4f} | {spread:.3f} | {dm} | {wall:.2f} | {dw} | {rss:.1f} | {dr} | {run:.2f} |")
