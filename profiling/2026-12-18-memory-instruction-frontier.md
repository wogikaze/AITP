# Memory against instructions on the shared hc heap (2026-12-18)

Goal under work: on every arena test, instructions at most 0.9× the
arena's lowest, wall time below the arena's shortest, peak RSS at most
0.8× the lowest (kefir's on navier-stokes-euler: 339 MB). All numbers
below are from the GCP VM (c4-standard-8, arena build: PGO, static glibc,
8 worker threads), `perf stat -e instructions:u` and `/usr/bin/time`.

## Where 9de10b7 stands

| test | instructions (goal) | wall (goal) | RSS (goal) |
|---|---|---|---|
| init | 15.69G (14.0G) | 0.85 s (0.67 s) | 412 MB (144 MB) |
| std | 27.16G (25.4G) | 1.47 s (1.17 s) | 491 MB (207 MB) |
| cedar | 42.88G (40.3G) | 2.16 s (1.77 s) | 642 MB (207 MB) |
| con-leche | 40.46G (38.4G) | 1.96 s (1.87 s) | 756 MB (388 MB) |
| reachability | 5.14G (9.0G) | 0.37 s (0.57 s) | 113 MB (263 MB) |
| navier-stokes-euler | 69.18G (58.6G) | 3.39 s (3.08 s) | 836 MB (339 MB) |
| cslib | 111.8G (100G) | 5.92 s (5.18 s) | 946 MB (432 MB) |

reachability meets all three; the others miss instructions by 5–18%,
wall by 5–27% and RSS by 2–3×.

## The heap size is the trade-off

The heap's capacity (`AITP_HC_HEAP`) buys instructions with memory, on
navier-stokes-euler:

| heap values | instructions | wall | RSS |
|---|---|---|---|
| 0.5M | 73.09G | 3.07 s | 664 MB |
| 1M (default) | 69.4G | 3.2 s | 848 MB |
| 2M | 66.94G | 3.28 s | 1171 MB |
| 4M | 64.79G | 3.47 s | 1422 MB |
| per-worker 1M heaps (bd2a70d) | 57.70G | 3.15 s | 1816 MB |

Sharing one heap among the workers cost 14% instructions over per-worker
heaps (aad8883 → f3f79fc). perf by symbol puts the growth in evaluation
(`h_eval_app` +4.5G, `h_evaluate` +1.2G, `h_eq_inner` +1.0G, `h_infer`
+0.9G), not in the shared tables: a shared heap fills eight times as fast
per worker, so each worker's caches and the heap's memos are dropped
eight times as often. Callgrind on init with two threads shows +4.9%.

A heap holds ~115 bytes per value at retirement (1.0M values, 0.92M
environment rows, 3.3M arguments): values 16, memos 16, arguments 13,
rows 29 + 4 (placeholder children), value index 16, row index 15, side
maps 5. Two heaps are resident at a time: the current one and the
retired one or its tables kept for reuse.

## What was tried

- Not keeping a retired heap's tables for reuse (`NOPOOL`): RSS −100 MB,
  wall +0.35 s (sys 1.4 → 4.9 s: faulting fresh pages). 2 MB-aligned
  tables with `MADV_HUGEPAGE` made it slower still (sys 5.8 s).
- Expression nodes in a file-backed mapping with the resident set dropped
  every 20 ms (`AITP_FILE_SLAB=1`): RSS 848 → 710 MB, wall 3.2 → 3.6 s;
  every 50 ms: 740 MB, 3.5 s.
- Sharing values of closed base expressions across workers through the
  heap: steps −0.7% on navier-stokes-euler, −1% on init. Dropped.
- Keeping open values (those with free locals, 78% of a heap) in
  per-declaration scratch heaps: not possible as such, since `h_eigen`
  numbers locals canonically and values under binders are shared across
  declarations on purpose.
- Copies and bounds checks: bounds guards are 0.21% of sampled
  instructions; "copy candidates" (load then store of a register) 4.35%,
  register spills in large frames rather than node copies.

## Memory outside the heap (navier-stokes-euler peak, 822 MB)

Expression nodes 211 MB and their metadata 105 MB; allocator ~130 MB:
evaluation caches 8 × 4 MB, task list 21 MB, declaration tables, the
loader's per-worker name buffers (freed after loading); the heaps the
rest. Loading alone (no check) peaks at 301 MB.

## Proof nodes in a file (tried 2026-12-18, branch `spill-wip`)

Load into a temporary table, classify the nodes as `ndjson_blocks::analyze`
does (proof nodes: reached only from one theorem's value inside its
segment), write the shared nodes densely first and the proof nodes after
them, `pwrite` the proof nodes to an `O_TMPFILE` on disk and map it there
read-only (`MAP_PRIVATE`), as kefir does; drop a theorem's proof pages
(and their metadata, recomputed if read again) once it is checked. VM,
arena build, 8 threads, against 40a54df:

| test | instructions | wall | RSS |
|---|---|---|---|
| init | 15.52 → 16.42G | 0.81 → 1.05 s | 344 → 328 MB |
| navier-stokes-euler | 68.93 → 72.82G | 3.37 → 4.08 s | 748 → 579 MB |
| std | 26.92 → 28.33G | 1.41 → 1.89 s | 430 → 380 MB |
| cedar | 42.51 → 44.71G | 2.28 → 2.71 s | 557 → 480 MB |

Not kept: +5–6% instructions (classification and renumbering ~0.7G on
init, proof metadata computed lazily ~0.3G) and +20–35% wall. System time
doubles (NSE 1.5 → 3.7 s) whatever the release frequency (per theorem,
every 500 or 5000 theorems: same), so it comes from reading proof nodes
through 4 KiB file pages (faults, no huge pages), not from `madvise`.
Writing proof nodes straight into a shared file mapping instead of
`pwrite` was worse still (0.87 s of page faults while loading NSE on
WSL). A cheaper classification that skips the in-segment propagation
lets shared nodes reach proof nodes, and the eager metadata fill then
pulls most proof pages back in (no RSS gain).
