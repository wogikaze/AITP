#!/usr/bin/env python3
"""Helpers for scripts/layout-build.sh.

  layout-order.py executed PROFILE.proftext
      Print the functions with any nonzero counter in an LLVM text profile
      (`llvm-profdata merge --text`), without the `module;` prefix that local
      functions carry.

  layout-order.py order REFERENCE_BINARY FUNCS...
      Print the symbols of REFERENCE_BINARY (unstripped) whose names appear in
      the FUNCS lists, in the reference's address order: a linker symbol
      ordering file. Names are compared without the legacy-mangling hash
      (`17h<hex>E`, which differs between the instrumented and the normal
      build) and without LTO clone suffixes (`.123`, `.llvm.123`), so every
      instance of a matching function is listed.
"""
import re
import subprocess
import sys

HASH = re.compile(r"17h[0-9a-f]{16}E$")
SUFFIX = re.compile(r"(\.(llvm|cold|part|constprop|isra)?\.?\d+)+$")


def key(name):
    return HASH.sub("", SUFFIX.sub("", name))


def executed(path):
    lines = [line.rstrip("\n") for line in open(path)]
    for i, line in enumerate(lines):
        if line != "# Func Hash:":
            continue
        name = lines[i - 1]
        if lines[i + 2] != "# Num Counters:" or lines[i + 4] != "# Counter Values:":
            sys.exit(f"unexpected profile layout near {name}")
        count = int(lines[i + 3])
        if any(int(value) for value in lines[i + 5 : i + 5 + count]):
            print(name.split(";")[-1])


def order(reference, lists):
    wanted = set()
    for path in lists:
        wanted.update(key(line.strip()) for line in open(path) if line.strip())
    symbols = subprocess.run(
        ["nm", "--defined-only", reference], capture_output=True, text=True, check=True
    ).stdout
    found = []
    for line in symbols.splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[1] in "tTwW" and key(parts[2]) in wanted:
            found.append((int(parts[0], 16), parts[2]))
    if not found:
        sys.exit("layout: no executed symbols matched the release build")
    for _, name in sorted(found):
        print(name)
    print(f"layout: {len(found)} symbols for {len(wanted)} executed functions", file=sys.stderr)


if __name__ == "__main__":
    if len(sys.argv) >= 3 and sys.argv[1] == "executed":
        executed(sys.argv[2])
    elif len(sys.argv) >= 4 and sys.argv[1] == "order":
        order(sys.argv[2], sys.argv[3:])
    else:
        sys.exit(__doc__)
