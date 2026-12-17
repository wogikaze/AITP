#!/usr/bin/env python3
"""Read AITP_PROFILE (text or v2) or perf script -F tid,event,ip; emit folded stacks."""
import argparse
import collections
import itertools
from pathlib import Path
import re
import struct
import subprocess


def sigprof(src, pie):
    maps = []
    for raw in src:
        if raw.startswith(b"map "):
            fields = raw.split()
            start, end = (int(x, 16) for x in fields[1].split(b"-"))
            maps.append((start, end, int(fields[3], 16), b"x" in fields[2]))
            continue
        if not raw.strip():
            continue
        base = min((lo - offset for lo, _, offset, _ in maps), default=0) if pie else 0

        def decode(stack):
            for i, ip in enumerate(stack):
                if not ip:
                    break
                pc = ip - (i != 0)
                if maps and not any(lo <= pc < hi and x for lo, hi, _, x in maps):
                    yield 0
                else:
                    yield pc - base

        if raw.strip() == b"sigprof-v2":
            record = struct.Struct("<65Q")
            while data := src.read(record.size):
                if len(data) != record.size:
                    raise ValueError("truncated SIGPROF record")
                tid, *stack = record.unpack(data)
                yield tid, tuple(decode(stack))
        else:
            for line in itertools.chain([raw], src):
                if line.strip():
                    yield 0, tuple(decode(int(ip, 16) for ip in line.split()))
        return


def perf_script(src):
    # perf already adjusts non-leaf return IPs. No relocation: profile-build is ET_EXEC.
    tid, stack = None, []
    for raw in src:
        line = raw.strip()
        if not line or line.startswith(b"#"):
            continue
        header = re.match(rb"(?:\d+/)?(\d+)\s+instructions(?:\:u)?\s*:\s*(.*)", line)
        if header:
            if stack:
                yield tid, tuple(stack)
            tid, stack = int(header[1]), []
            line = header[2]
            if not line:
                continue
        frame = re.match(rb"(?:0x)?([0-9a-fA-F]+)(?:\s|$)", line)
        if not frame or tid is None:
            raise ValueError(f"unexpected perf script line {raw!r}")
        stack.append(int(frame[1], 16))
    if stack:
        yield tid, tuple(stack)


def symbols(binary, pcs):
    resolved = {pc: [] for pc in pcs}
    if not pcs:
        return {}
    data = "".join(f"0x{pc:x}\n" for pc in pcs)
    lines = subprocess.run(["addr2line", "-a", "-f", "-C", "-i", "-e", binary],
                           input=data, text=True, errors="replace", stdout=subprocess.PIPE,
                           check=True).stdout.splitlines()
    lines = iter(lines)
    for line in lines:
        if line.startswith("0x"):
            pc = int(line, 16)
            continue
        loc = next(lines)
        if line in ("??", "_fini"):
            resolved[pc].append("?")
        else:
            name = line if loc.startswith("??") else f"{line} ({loc})"
            resolved[pc].append(name.replace(";", ","))
    return {pc: frames or ["?"] for pc, frames in resolved.items()}


def report(binary, samples, perf, folded, top, pcs=None):
    header = subprocess.check_output(["readelf", "-h", binary], text=True)
    pie = bool(re.search(r"Type:\s+DYN", header))
    if perf and pie:
        raise ValueError("perf import requires a non-PIE executable")
    cache = {0: ["?"]}
    flat, inclusive, stacks, callers = (collections.Counter() for _ in range(4))
    with open(samples, "rb") as src:
        rows = perf_script(src) if perf else sigprof(src, pie)
        while batch := list(itertools.islice(rows, 8192)):
            cache.update(symbols(binary, {pc for _, row in batch for pc in row if pc not in cache}))
            for tid, row in batch:
                if not row:
                    continue
                if pcs is not None:
                    pcs[row[0]] += 1
                names = [name for pc in row for name in cache[pc]]
                flat[names[0]] += 1
                inclusive.update(set(names))
                if any(key in names[0] for key in ("hashbrown", "alloc", "memcpy", "memmove", "panic_bounds_check")):
                    caller = next((n for n in names[1:] if "kernel" in n or "Kernel" in n), "?")
                    callers[f"{names[0]} <- {caller}"] += 1
                if folded:
                    stacks[";".join([f"tid={tid}", *reversed(names)])] += 1
    total = flat.total()
    if folded:
        with open(folded, "w") as out:
            for stack, n in sorted(stacks.items()):
                print(stack, n, file=out)
    print(f"{total} samples")
    for title, counts in [("self", flat), ("inclusive", inclusive), ("library by caller", callers)]:
        print("==", title)
        for item, count in counts.most_common(top):
            print(f"{100 * count / total:6.1f}%  {item}")
    return total


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("binary", type=Path)
    ap.add_argument("samples", type=Path)
    ap.add_argument("top", type=int, nargs="?", default=40)
    ap.add_argument("--folded", type=Path)
    ap.add_argument("--perf", action="store_true")
    args = ap.parse_args()
    report(**vars(args))
