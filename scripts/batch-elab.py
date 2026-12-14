#!/usr/bin/env python3
"""Batch-elaborate a Lean module closure, optionally sharded in parallel.

Usage:
  python3 scripts/batch-elab.py --root <project-dir> --module <Top.Module>
      [--import Mathlib,...] [--export OUT.ndjson] [--shards K] [--jobs K]

Computes the transitive closure of .lean files under --root reachable
from --module (following `import` lines), then invokes the batch-elab
binary under `lake env` in --root. The binary topologically sorts the
files, imports the base modules once, elaborates each file in-process
(environment threaded through), and optionally dumps NDJSON
(lean4export-fast format) for the collected constants.

With --shards K>1 the closure's files (in topological order) are split
into K contiguous chunks balanced by source size. Each shard elaborates
its chunk plus the chunk's transitive dependencies (duplicated across
shards), exporting only the chunk's own constants; shard NDJSONs are
then merged and deduplicated with merge-ndjson. Shards run in parallel
(default --jobs = --shards, capped by RAM: each worker holds a full
Mathlib environment, roughly 2-7 GB RSS depending on shard size).

See scripts/batch-elab/Main.lean for the elaborator and
profiling/2026-12-13-openai-math-slice.md for measurements.
"""

import argparse
import concurrent.futures
import pathlib
import re
import subprocess
import sys

IMPORT_RE = re.compile(r"^import\s+([A-Za-z0-9_.«»]+)", re.M)


def module_of(path: pathlib.Path, root: pathlib.Path) -> str:
    rel = path.relative_to(root).with_suffix("")
    return ".".join(rel.parts)


def collect(root: pathlib.Path) -> dict[str, pathlib.Path]:
    out = {}
    for f in root.rglob("*.lean"):
        if ".lake" in f.parts:
            continue
        out[module_of(f, root)] = f
    return out


class Graph:
    def __init__(self, mod2file: dict[str, pathlib.Path]):
        self.mod2file = mod2file
        self.graph: dict[str, list[str]] = {}

    def deps(self, mod: str) -> list[str]:
        if mod not in self.graph:
            txt = self.mod2file[mod].read_text(errors="replace")
            self.graph[mod] = [m for m in IMPORT_RE.findall(txt) if m in self.mod2file]
        return self.graph[mod]

    def closure(self, starts: list[str]) -> set[str]:
        seen: set[str] = set()
        stack = list(starts)
        while stack:
            m = stack.pop()
            if m in seen or m not in self.mod2file:
                continue
            seen.add(m)
            stack.extend(self.deps(m))
        return seen

    def topo_order(self, mods: set[str]) -> list[str]:
        import heapq
        indeg = {m: 0 for m in mods}
        dependents: dict[str, list[str]] = {m: [] for m in mods}
        for m in mods:
            for d in self.deps(m):
                if d in mods:
                    indeg[m] += 1
                    dependents[d].append(m)
        ready = [m for m in mods if indeg[m] == 0]
        heapq.heapify(ready)
        out = []
        while ready:
            m = heapq.heappop(ready)
            out.append(m)
            for dep in dependents[m]:
                indeg[dep] -= 1
                if indeg[dep] == 0:
                    heapq.heappush(ready, dep)
        if len(out) != len(mods):
            raise SystemExit("import cycle in closure")
        return out


def repo_root() -> pathlib.Path:
    return pathlib.Path(__file__).resolve().parent.parent


def run_shard(binary: pathlib.Path, root: pathlib.Path, base_import: str,
              set_opts: list[str], deps_files: list[str], root_files: list[str],
              out_path: pathlib.Path) -> int:
    cmd = ["lake", "env", str(binary), "--import", base_import, "--root", "."]
    for s in set_opts:
        cmd += ["--set", s]
    cmd += ["--export"]
    cmd += deps_files
    cmd += ["--"]
    cmd += root_files
    with open(out_path, "wb") as fh:
        proc = subprocess.run(cmd, cwd=root, stdout=fh)
    return proc.returncode


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=pathlib.Path, required=True)
    ap.add_argument("--module", required=True, help="top module to elaborate")
    ap.add_argument("--import", dest="base_import", default="Mathlib",
                    help="comma-separated base modules (default Mathlib)")
    ap.add_argument("--export", type=pathlib.Path, default=None,
                    help="write merged NDJSON of collected constants here")
    ap.add_argument("--binary", type=pathlib.Path, default=None,
                    help="path to batch-elab binary")
    ap.add_argument("--merge-binary", type=pathlib.Path, default=None,
                    help="path to merge-ndjson binary (sharded mode)")
    ap.add_argument("--set", action="append", default=[],
                    help="extra --set k=v options for elaboration")
    ap.add_argument("--shards", type=int, default=1,
                    help="number of parallel shards (default 1 = sequential)")
    ap.add_argument("--jobs", type=int, default=None,
                    help="max concurrent shard workers (default = --shards)")
    ap.add_argument("--keep-shards", action="store_true",
                    help="do not delete shard NDJSON files after merging")
    args = ap.parse_args()

    root = args.root.resolve()
    mod2file = collect(root)
    if args.module not in mod2file:
        print(f"module not found under {root}: {args.module}", file=sys.stderr)
        return 2
    graph = Graph(mod2file)
    all_mods = graph.closure([args.module])
    order = graph.topo_order(all_mods)
    print(f"{len(order)} files in closure of {args.module}", file=sys.stderr)

    binary = args.binary
    if binary is None:
        binary = repo_root() / "scripts/batch-elab/.lake/build/bin/batch-elab"
    elif not binary.is_absolute():
        binary = repo_root() / binary
    if not binary.exists():
        print(f"batch-elab binary not found: {binary} (build scripts/batch-elab first)",
              file=sys.stderr)
        return 2

    def rel(m: str) -> str:
        return str(mod2file[m].relative_to(root))

    if args.shards <= 1:
        cmd = ["lake", "env", str(binary), "--import", args.base_import, "--root", "."]
        for s in args.set:
            cmd += ["--set", s]
        if args.export:
            cmd += ["--export"]
        cmd += [rel(m) for m in order]
        print("+", " ".join(cmd), file=sys.stderr)
        out_f = open(args.export, "wb") if args.export else None
        try:
            return subprocess.run(cmd, cwd=root, stdout=out_f).returncode
        finally:
            if out_f:
                out_f.close()

    # Sharded mode: contiguous topo chunks balanced by source bytes.
    k = args.shards
    sizes = {m: mod2file[m].stat().st_size for m in order}
    total = sum(sizes.values())
    chunks: list[list[str]] = []
    cur: list[str] = []
    cur_bytes = 0
    for m in order:
        if cur and cur_bytes + sizes[m] > total / k and len(chunks) < k - 1:
            chunks.append(cur)
            cur, cur_bytes = [], 0
        cur.append(m)
        cur_bytes += sizes[m]
    if cur:
        chunks.append(cur)
    print(f"{len(chunks)} shards", file=sys.stderr)

    merge_binary = args.merge_binary
    if merge_binary is None:
        merge_binary = repo_root() / "scripts/merge-ndjson/target/release/merge-ndjson"
    elif not merge_binary.is_absolute():
        merge_binary = repo_root() / merge_binary
    if not merge_binary.exists():
        print(f"merge-ndjson binary not found: {merge_binary} (build scripts/merge-ndjson first)",
              file=sys.stderr)
        return 2
    out_export = args.export or (root / "batch-merged.ndjson")
    shard_paths: list[pathlib.Path] = []
    jobs = args.jobs or len(chunks)

    def do_shard(idx: int, chunk: list[str]) -> tuple[int, int, pathlib.Path]:
        dep_mods = graph.closure(chunk) - set(chunk)
        dep_files = [rel(m) for m in order if m in dep_mods]
        root_files = [rel(m) for m in chunk]
        sp = out_export.with_suffix(f".shard{idx}.ndjson")
        print(f"shard {idx}: {len(dep_files)} deps + {len(root_files)} roots -> {sp}",
              file=sys.stderr)
        rc = run_shard(binary, root, args.base_import, args.set, dep_files, root_files, sp)
        return (idx, rc, sp)

    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        results = list(ex.map(lambda p: do_shard(*p), enumerate(chunks)))
    failed = [r for r in results if r[1] != 0]
    if failed:
        print(f"shards failed: {failed}", file=sys.stderr)
        return 1
    shard_paths = [r[2] for r in sorted(results)]
    merge_cmd = [str(merge_binary), str(out_export)] + [str(p) for p in shard_paths]
    print("+", " ".join(merge_cmd), file=sys.stderr)
    rc = subprocess.run(merge_cmd).returncode
    if rc != 0:
        return rc
    if not args.keep_shards:
        for p in shard_paths:
            p.unlink(missing_ok=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
