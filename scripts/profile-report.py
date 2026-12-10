#!/usr/bin/env python3
"""Summarise an `AITP_PROFILE` sample file: flat (self) and inclusive time.

usage: profile-report.py BINARY SAMPLES [TOP]
"""
import bisect, collections, subprocess, sys

binary, samples = sys.argv[1], sys.argv[2]
top = int(sys.argv[3]) if len(sys.argv) > 3 else 40

symbols = []
for line in subprocess.run(["nm", "-C", "--defined-only", binary], capture_output=True, text=True).stdout.splitlines():
    parts = line.split(" ", 2)
    if len(parts) == 3 and parts[1] in "tTwW":
        symbols.append((int(parts[0], 16), parts[2]))
symbols.sort()
addresses = [address for address, _ in symbols]

maps, rows = [], []
for line in open(samples):
    if line.startswith("map "):
        fields = line.split()
        start, _ = fields[1].split("-")
        maps.append((int(start, 16), int(fields[3], 16)))
    elif line.strip():
        rows.append([int(word, 16) for word in line.split()])
base = min(start - offset for start, offset in maps) if maps else 0

def name(address):
    index = bisect.bisect_right(addresses, address - base) - 1
    if index < 0:
        return "?"
    text = symbols[index][1]
    text = text.replace("aitp::kernel::", "").replace("<aitp::kernel::Kernel>::", "Kernel::")
    return text[:110]

flat, inclusive = collections.Counter(), collections.Counter()
for row in rows:
    names = [name(row[0])] + [name(address - 1) for address in row[1:]]
    flat[names[0]] += 1
    for item in set(names):
        inclusive[item] += 1
total = len(rows) or 1
print(f"{len(rows)} samples")
print("== self")
for item, count in flat.most_common(top):
    print(f"{100 * count / total:6.1f}%  {item}")
print("== inclusive")
for item, count in inclusive.most_common(top):
    print(f"{100 * count / total:6.1f}%  {item}")

# Callers: the first frame outside libraries for samples spent in them.
callers = collections.Counter()
for row in rows:
    names = [name(row[0])] + [name(address - 1) for address in row[1:]]
    if any(lib in names[0] for lib in ("hashbrown", "_fini", "hash_one", "Equivalent", "alloc")):
        caller = next((n for n in names[1:] if "Kernel" in n or "kernel" in n), "?")
        callers[(names[0][:40], caller)] += 1
print("== library time by caller")
for (leaf, caller), count in callers.most_common(top):
    print(f"{100 * count / total:6.1f}%  {leaf:40}  <- {caller}")
