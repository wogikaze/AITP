#!/usr/bin/env python3
"""Self Ir and call counts per function from a callgrind out file, with
recursion levels (`f'2`) and inlined source files merged.

Usage: scripts/cg-agg.py CALLGRIND_OUT [TOP]"""
import re, sys, collections
path = sys.argv[1]; top = int(sys.argv[2]) if len(sys.argv) > 2 else 60
names = {}            # (kind, id) -> name
def resolve(kind, tok):
    m = re.match(r'\((\d+)\)(?: (.*))?$', tok)
    if not m: return tok
    i, n = m.group(1), m.group(2)
    if n is not None: names[(kind, i)] = n
    return names[(kind, i)]
def clean(n):
    n = re.sub(r"'\d+$", '', n)
    n = re.sub(r'<impl [^>]*>::', '', n)
    n = re.sub(r'^hyperlean::|^aitp::', '', n)
    return n
selfc = collections.Counter(); calls = collections.Counter()
cur = None; pending_call = None; total = 0
for line in open(path, errors='replace'):
    line = line.rstrip('\n')
    if not line: continue
    c = line[0]
    if c.isdigit() or c in '+-*':
        parts = line.split()
        if len(parts) < 2: continue
        cost = int(parts[1])
        if pending_call is not None:
            callee, n = pending_call
            calls[callee] += n
            pending_call = None
        else:
            selfc[clean(cur)] += cost; total += cost
        continue
    if line.startswith('fn='): cur = resolve('fn', line[3:])
    elif line.startswith('cfn='): cfn = clean(resolve('fn', line[4:]))
    elif line.startswith('calls='): pending_call = (cfn, int(line[6:].split()[0]))
    elif line.startswith(('fl=', 'fi=', 'fe=')): resolve('fl', line[3:])
    elif line.startswith('cfi=') or line.startswith('cfl='): resolve('fl', line[4:])
    elif line.startswith(('ob=',)): resolve('ob', line[3:])
    elif line.startswith('cob='): resolve('ob', line[4:])
print(f"total self Ir {total/1e6:.0f} M")
print(f"{'self M':>9} {'self%':>6} {'calls':>11} {'Ir/call':>8}  function")
for n, c in selfc.most_common(top):
    k = calls.get(n, 0)
    print(f"{c/1e6:9.1f} {100*c/total:6.2f} {k:11d} {c/max(k,1):8.0f}  {n[:70]}")
