#!/usr/bin/env python3
"""Pairwise summary of abn.py TSVs: for each (A->B) pair, per-case median RSS
delta, how many cases improve/worsen with separated ranges, instruction delta.
Usage: summ-n.py TSV PAIRS (e.g. base:bfd,bfd:lld,lld:order,base:order)"""
import csv, statistics as st, sys
from collections import defaultdict
d = defaultdict(lambda: defaultdict(list))
for r in csv.DictReader(open(sys.argv[1]), delimiter="\t"):
    d[r["case"]][r["variant"]].append((int(r["rss_kib"]), int(r["instructions_u"])))
for pair in sys.argv[2].split(","):
    a, b = pair.split(":")
    dr, di, better, worse = [], [], 0, 0
    pre = None
    for case, v in d.items():
        ra = [x[0] for x in v[a]]; rb = [x[0] for x in v[b]]
        dr.append(st.median(rb) - st.median(ra))
        di.append((st.median(x[1] for x in v[b]) - st.median(x[1] for x in v[a])) / st.median(x[1] for x in v[a]))
        better += max(rb) < min(ra); worse += min(rb) > max(ra)
        if case.endswith("init-prelude.ndjson"):
            pre = (st.median(ra), st.median(rb))
    print(f"  {a:5s}->{b:5s}: RSS median {st.median(dr):+5.0f} KiB mean {st.mean(dr):+5.0f} | better {better:2d} worse {worse:2d} of {len(d)} | instr median {100*st.median(di):+.3f}% | init-prelude {pre[0]:.0f}->{pre[1]:.0f} KiB")
