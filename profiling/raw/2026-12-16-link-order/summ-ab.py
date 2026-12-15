#!/usr/bin/env python3
"""Summarize ab.py TSV (base vs trial) and recount per-case RSS losses
against competitor values from a bench.py TSV. Usage: summ-ab.py AB.tsv COMP.tsv"""
import csv, statistics as st, sys
from collections import Counter, defaultdict
d = defaultdict(lambda: defaultdict(list))
bad = 0
for r in csv.DictReader(open(sys.argv[1]), delimiter="\t"):
    if r["ok"] != "1" or r["same_output"] != "1":
        bad += 1
    d[r["case"]][r["variant"]].append((int(r["rss_kib"]), int(r["instructions_u"])))
comp = defaultdict(dict)
for r in csv.DictReader(open(sys.argv[2]), delimiter="\t"):
    if r["checker"] != "aitp-new" and r["ok"] == "1":
        comp[r["case"]][r["checker"]] = int(r["rss_kib"])
c = Counter(); dr = []; di = []; nondet = 0
for case, v in d.items():
    s = case.split("/")[1]
    b = [x[0] for x in v["base"]]; t = [x[0] for x in v["trial"]]
    nondet += (len(set(b)) > 1) + (len(set(t)) > 1)
    bm, tm = st.median(b), st.median(t)
    dr.append(tm - bm)
    di.append((st.median(x[1] for x in v["trial"]) - st.median(x[1] for x in v["base"])) / st.median(x[1] for x in v["base"]))
    c["better"] += max(t) < min(b); c["worse"] += min(t) > max(b); c["same"] += (bm == tm)
    best = min(comp[case].values()) if comp[case] else None
    if best is not None:
        c[(s, "n")] += 1; c[(s, "b")] += bm > best; c[(s, "t")] += tm > best
print(f"cases={len(d)} not-ok-or-output-differs={bad} variants-with-varying-RSS={nondet}")
print(f"RSS delta KiB: median {st.median(dr):.0f} mean {st.mean(dr):.0f} min {min(dr):.0f} max {max(dr):.0f}; separated better {c['better']} worse {c['worse']} equal {c['same']}")
print(f"instructions delta %: median {100*st.median(di):.3f} min {100*min(di):.3f} max {100*max(di):.3f}")
tb = tt = 0
for s in ("bugs", "corner-cases", "other", "tutorial"):
    print(f"  {s}: n={c[(s,'n')]} RSS-loss base={c[(s,'b')]} trial={c[(s,'t')]}")
    tb += c[(s, "b")]; tt += c[(s, "t")]
print(f"  total RSS-loss vs best competitor: base={tb} trial={tt}")
