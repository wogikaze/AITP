#!/usr/bin/env python3
"""Where aitp is not strictly best among the checkers of an arena run.

    scripts/arena-board.py target/gcp/<run>/_results [ROWS]

Per metric (instructions, wall time, max RSS): the tests on which another
checker with the same verdict is at least as good, worst ratio first."""
import sys,json,glob,collections,statistics
d=sys.argv[1]; N=int(sys.argv[2]) if len(sys.argv)>2 else 15
R=collections.defaultdict(dict)
for f in glob.glob(d+'/*.json'):
    r=json.load(open(f))
    if isinstance(r,dict) and 'checker' in r: R[r['test']][r['checker']]=r
print('tests',len(R),'checkers',sorted({c for t in R for c in R[t]}))
bad=[(t,r['aitp']['status'],r['aitp']['correctness']) for t,r in R.items() if 'aitp' in r and r['aitp']['correctness'] not in('correct','either')]
print('aitp not correct:',bad[:20])
for key,sc,u in (('instructions',1e6,'M'),('wall_time',1e-3,'ms'),('max_rss',2**20,'MiB')):
    lose=[];n=0;by=collections.Counter()
    for t,rs in R.items():
        a=rs.get('aitp')
        if not a or a['correctness'] not in('correct','either') or not a.get(key): continue
        n+=1
        o=[(r[key],c) for c,r in rs.items() if c not in('aitp','aitp4') and r['correctness']==a['correctness'] and r.get('status')==a.get('status') and r.get(key)]
        if not o: continue
        b=min(o)
        if a[key]>=b[0]:
            lose.append((a[key]/b[0],t,a[key]/sc,b[0]/sc,b[1])); by[b[1]]+=1
    lose.sort(reverse=True)
    print(f'== {key}: aitp not best on {len(lose)}/{n}; by winner {by.most_common(8)}')
    print('   ratio quartiles',[round(x,3) for x in statistics.quantiles([l[0] for l in lose],n=4)] if len(lose)>3 else '')
    for l in lose[:N]: print('   %.2f %-44s aitp %.2f best %.2f %s'%l)
