# 2026-12-21 Arena: wall time / instruction count (init, std, cslib, mathlib)

Goal: be first on the Lean Kernel Arena in **both** wall time and instructions
(`perf stat -e instructions:u`, all threads) on init, std, cslib and mathlib.

Measured on the GCP VM `aitp-dev` (c4-standard-8, Intel, PMU on, image
`aitp-bench-20261220`, the arena's nix rustc, `scripts/arena-build.sh` PGO
build). `vm-bench.sh` = one `perf stat` + `/usr/bin/time` run per test.

## Arena standings (results.json 2026-12-21 08:21 UTC; aitp = de05f38)

| test | wall #1 | wall #2 | aitp wall | instr #1 | instr #2 | aitp instr |
|---|---|---|---|---|---|---|
| init | rpylean 0.67 | slean 0.77 | 0.97 (4th) | hyperlean 11.68 G | lean-jl 15.22 G | 19.54 G |
| std | rpylean 1.27 | slean 1.27 | 1.42 (3rd) | hyperlean 21.79 G | lean-jl 26.59 G | 33.26 G |
| cslib | slean 4.35 | aitp 4.48 | 4.48 (2nd) | hyperlean 86.47 G | lean-jl 89.90 G | 102.26 G |
| mathlib | slean 10.80 | rpylean 10.90 | 11.88 (3rd) | lean-jl 250.03 G | hyperlean 262.01 G | 281.83 G |

- CPU time / wall on mathlib: slean 81.0 s / 10.8 s (7.5 cores), rpylean
  58.2 / 10.9 (5.3), aitp 69.8 / 11.88 (5.9).
- rpylean declines cedar, con-leche, navier-stokes-euler, reachability.
- hyperlean and lean-jl run single-threaded (`-j 1`, `--threads=1`): their
  wall times are 3.8–122 s.
- slean (vjeux/slean, branch wip/lean-4.38.0-rc2): Rust, PGO on init + std,
  `-C target-cpu=native`, `-j 8`.

## The arena runner is not our VM

- The arena runs checkers on Namespace runners `nscloud-ubuntu-22.04-amd64-8x16`
  (8 vCPU, 16 GB, amd64; `.github/workflows/build-and-deploy.yml`). The job
  log does not print the CPU model.
- On c4-standard-8 (Intel), with the same competitor revisions (built there
  with `lka.py build-checker`), mathlib wall is aitp 11.6, rpylean 14.8–15.9,
  slean 15.5–16.7 s; on the arena it is aitp 11.88, rpylean 10.90, slean
  10.80 s. Only the competitors are faster there.
- c4d-standard-8 (AMD EPYC 9B45, Turin; no PMU on c4d): rpylean mathlib
  15.0 s, aitp 11.6 s: it does not reproduce the arena either. A slean binary
  built on the Intel VM dies with SIGILL there (`target-cpu=native`); it must
  be built on the machine.
- So wall comparisons are only relative on our VMs; the arena decides.

## Where aitp's instructions go (init, perf record -e instructions:u, fp call graph)

After 3330141 (16.7 G instructions on init), by self time:
h_eval_miss 19.0 %, h_eq_after_miss 13.0, h_evaluate 10.6, h_infer_here 9.8,
h_core_inner 9.7, scan_chunk_direct (NDJSON) 6.9, h_check_miss_body 3.3,
h_whnf_inner 3.3, h_reg1–4 + h_reg_new 8.4, h_push_new 1.6,
fill_base_metas_range 1.5.

Inclusive: h_eq 50.5 %, h_eval_miss 35 %, h_eq_args 31.8 %, h_core_inner 26 %,
h_whnf_inner 15 %, h_evaluate 14 %, NDJSON load 8 %, h_speculate 6.5 %.

Counters (`--features profile`, init): 26.8 M steps, beta 12.1 M (counts every
binder an unfold consumes), delta 2.6 M, unfold 1.8 M, iota 0.48 M,
eval cache hits/misses 29.5 M / 15.5 M (65.6 %), ty 8.5 M / 6.9 M, core
4.4 M / 5.2 M, whnf 0.54 M / 1.87 M, delta cache 0.45 M / 2.17 M,
equal 1.3 M / 1.8 M, heap clears 21.

## Experiments

| change | init | std | cslib | mathlib | verdict |
|---|---|---|---|---|---|
| baseline HEAD 2574002 | 19.01 G / 1.01 s | 34.16 / 1.57 | 102.38 / 4.85 | 282.21 / 12.80 | |
| `AITP_FAST_EVAL=0` | 16.57 / 0.95 | 30.29 / 1.29 | | | fast_eval costs 3–4 G |
| **3330141**: cap open-disproof compilation at 16K IR | **16.66 / 0.80** | **30.49 / 1.16** | **100.56 / 4.29** | **279.69 / 11.32** | committed |
| heap 400K / 1M / 2M / 4M values | 15.77 / 14.84 / 14.59 / 14.57 G | 28.5 / 27.2 / 27.3 / 27.2 | 99.8 / 98.3 / 98.4 / 98.5 | | instructions −11 %, but wall +0.1 s (init) / +0.15 s (std), RSS ×2: dropped |
| eval cache 2^18 / 2^20 slots (now 2^16) | 16.68 / 16.78 | 30.86 / 30.93 | | | misses are first evaluations: dropped |
| syntax-directed check (syn1, below) | 18.65 / 0.92 | 34.20 / 1.34 | 112.58 / 4.97 | 318.93 / 13.31 | worse: not committed |
| Tier 1 soft limit 150K / 300K / 600K values (now 76K) | 16.08 / 16.10 / 16.02 | 29.76 / 29.97 / 29.78 | 99.99 / 99.38 / 99.33 | | −1 % instructions, wall +0.0/+0.06/+0.13 s (init), RSS +40–300 MB: dropped |
| no arena compaction (`compact_min` = ∞, c4d) | | | 4.36 → 4.10 s | 11.65 → 11.08 s | compact is serial (cslib 278 ms, mathlib 707 ms) but RSS 500 → 834 MB, 900 → 1717 MB: parallelize instead |
| init on 8 threads (file ≥ 256 MB, was ≥ 512 MB) | 16.26 / 0.69–0.73 s (was 0.77–0.80) | | | | same instructions, RSS 210 → 415 MB: committed |
| parallel reachability mark in compaction (3 runs each, aitp-dev) | 16.27 / 0.70 | 30.51 / 1.18 | 100.62 / 4.33 (serial 4.47) | 279.78 / 11.55 (serial 11.81) | same persistent set (count + hash), mark 395 → 125 ms, RSS unchanged: committed |
| parallel `classify_fast_consts` in `seed` (3 runs each) | 16.21 / 0.68 | 30.53 / 1.15 | 100.53 / 4.18 (serial 4.23) | 279.79 / 11.06 (serial 11.27) | same classes (hash): committed |
| `MADV_POPULATE_WRITE` on the metadata slab before the post-compaction fill (6 runs each, 2 A/B sets) | | | 4.28 (was 4.30), sys −0.3 s | 11.25 (was 11.38), sys −0.7 s | committed |
| write proof-only nodes with `pwrite` instead of the shared mapping | | | 4.11 (map 4.19) | 11.12 (map 10.98) | identical nodes, sys unchanged (6.12 vs 6.18): dropped |
| loader file slab striped over 4 MiB O_TMPFILEs (one inode lock each) | 0.725 (head 0.742) | 1.200 (1.228) | 4.02 (4.07), sys −0.55 s | 10.57 (10.71), sys −1.5 s | load 1.175 → 1.006 s (patch+ind 0.22 → 0.073 s), RSS unchanged: committed |
| `MADV_POPULATE_WRITE` on a proof's metadata pages (≥ 2048 nodes) before its lazy fill (8 runs each, 2 sets) | 0.708 (0.687) | 1.167 (1.170) | 4.18 (4.27) | 11.03 (11.31), sys −0.5 s | the remaining `wp_page_copy` (0.5 CPU-s) was the per-task fill during checking: committed |
| dynamic block scheduling for `classify_fast_consts` | | | 18 ms (same) | 44 ms (42 ms) | no gain: dropped |
| `MADV_HUGEPAGE` on hc heap slabs (3 runs) | 0.793 (none 0.743) | 1.253 (1.200) | 4.54 (4.40) | 11.76 (11.69) | slower, RSS +70 MB: dropped |
| `MADV_HUGEPAGE` on hash tables ≥ 4 MiB (8 runs) | 0.742 (0.740) | 1.200 (1.200) | 4.51 (4.54) | 11.87 (11.89) | within noise: dropped |

### fast_eval open disproof (3330141)

`fast_eval_disprove_open` (h_eq, after 2048 steps on Bool/Nat terms with
different heads) was 12.4 % of init (inclusive). Counted: init 66 calls,
std 85 calls, **0 refutations**; 31/47 of them reset the whole compiler. Every
fruitless call compiled to the 200K-node IR limit (`ir=200000`), which also
forces the next call to start over. On the 456 small arena tests, turning it
off changes only `perf/short-circuit-and-bad` (1.16 G → 4.79 G), whose one
call refutes after 4,901 IR nodes. Capping a call's compilation at 16K nodes
keeps that and makes the rest cheap.

### syn1: check proofs on syntax (hyperlean's design), measured worse

Tried: `h_check_expr` / `h_infer_expr` check `e` under `env` without building
its value, with an `(ExprId, eval key)` → type cache cleared with `eval`;
arguments that the telescope never reads are not evaluated; closed parts go
through values. Small suite: 0 wrong, but `perf/fueled-chain` 54 M → 5.3 G,
grind-ring-5 +11 %, and the large tests +10–14 %.

Why (counters on init): eval misses only fell 15.5 M → 15.0 M, while the new
syntax cache missed 2.8 M times (53.8 % hits) and steps rose 26.8 M → 28.1 M.
The arguments that types depend on (implicit terms) are evaluated either way,
and conversion evaluates the rest later; the proofs that are skipped are a
small part. Keyed by syntax and environment, the cache also loses the sharing
that hash-consed values give: on fueled-chain the syntax cache missed 2.2 M
times for 205 declarations. Reverted.

### Who evaluates (eval misses and steps by caller, `--features profile`, tags)

Each `h_eval` miss and each step is charged to the innermost tagged caller.

| caller | init misses | init steps | std misses | std steps |
|---|---|---|---|---|
| check: open a lambda body (`h_check_miss_body`) | 3.63 M | 3.61 M | 5.87 M | 5.85 M |
| infer: instantiate a Pi codomain with arguments (`h_infer_app`) | 3.47 M | 3.50 M | 5.30 M | 5.41 M |
| unfold a definition (`h_apply_source`) | 3.37 M | 3.36 M | 5.21 M | 5.19 M |
| beta in `h_core` | 2.47 M | 2.47 M | 3.65 M | 3.65 M |
| iota (`h_apply_rule`) | 0.63 M | 0.63 M | 0.86 M | 0.86 M |
| check: expected codomain | 0.37 M | 0.37 M | 0.74 M | 0.73 M |
| conversion: open binders (`h_eq` on Lam/Pi) | 0.36 M | 0.36 M | 0.94 M | 0.93 M |
| conversion, untagged steps (whnf, compare) | 0.02 M | 7.79 M | 0.06 M | 12.96 M |
| other | 0.86 M | 4.48 M | 1.99 M | 8.46 M |
| declaration type / value / constant types / known types | 0.37 M | | 0.71 M | |

About 6.7 G of init's 16.7 G instructions are evaluation (h_eval_miss 19 %,
h_evaluate 10.6 %, h_reg* 8.4 %, h_push_new 1.6 % self), for 15.5 M misses
and 29.5 M hits: ~430 instructions per miss including the hits under it.

Side finding: 3330141 raised con-leche from 45.1–45.3 G to 46.5–47.6 G
instructions (wall 1.72 → 1.75 s). Not yet explained.

## Serial phases before checking (c4d, `AITP_TIMING` prints, removed)

Between "loaded" and the first checked declaration, one thread runs:

| | cslib | mathlib |
|---|---|---|
| `compact_arena` (persistent / proof-only split) | 278 ms | 707–718 ms |
| `seed` | 138 ms | 278 ms |
| `seed` without compaction | 196 ms | 363–367 ms |
| `release_hc` | 0.2 ms | 0.1 ms |

Inside `compact_arena` (aitp-dev, cumulative ms, 2 runs agree within 5 ms):

| phase | threads | cslib | mathlib |
|---|---|---|---|
| reachability mark (reverse sweep + worklist) | 1 | 166 | 398 |
| evict + popcount + cumulative ranks | 8 | 1 | 2 |
| node rewrite into persistent / proof-only slabs | 8 | 117 | 290 |
| remap kernel tables | 1 | 10 | 19–23 |
| `fill_base_metas_parallel` | 8 | 68 | 164 |
| total | | 362 | 873–905 |

The mark sweep was the largest serial block (0.4 s of mathlib's ~1 s
serial gap). It now runs as a parallel closure with atomic bits: 125 ms on
mathlib and 54 ms on cslib, with the same set. Each thread evicts a block's
pages when it finishes the block. Without that, mathlib RSS rose from 890 to
1170 MB. The persistent set is the closure of roots plus the long-edge
targets the loader pre-marked.

`seed` (mathlib 276 ms, cslib 147 ms) was mostly `classify_fast_consts`
(two passes walking every constant's Pi telescope through cold arena
pages). Both passes are per-constant: pass 2 reads only the `prop_arity` /
flags that pass 1 wrote. They now run on 8 threads. `univ_nonzero` reads the
thread-local level table, so workers return the level and the main thread
decides. The class table hash is identical; `seed` takes 114 ms on mathlib
and 58 ms on cslib. `finalize_fast_const_hints` (55 ms on mathlib) is
still serial.

### Kernel time (mathlib, cpu-clock with kernel stacks, `kptr_restrict=0`)

sys is ~7 CPU-s of ~87: page faults 5.1 s, dirty-folio locking 1.4 s, zap
(`MADV_DONTNEED`) 0.5 s, munmap 0.3 s. By caller:

| caller | kind | CPU-s |
|---|---|---|
| loader node writes into the O_TMPFILE `MAP_SHARED` slab | `folio_mark_dirty` spinlock (one inode lock, contended) | 1.23 |
| `fill_base_metas_range` / `ensure_base_meta` | `wp_page_copy`: read maps the huge zero page, then the write takes a 4K COW fault | 1.1 + 0.35 lock |
| compaction rewrite (closure) | `do_shared_fault` on the new proof-only file slab, then zap | 0.97 + 0.71 |
| loader (closure) | `do_shared_fault` | 0.70 |
| `scan_chunk_direct` | `do_shared_fault` | 0.60 |

Between 0.8 and 1.2 s (end of the load) 3470 of 4246 samples are in the
kernel, 2339 of them dirtying folios: that is the ~0.3 s low-CPU window at
the end of loading. Phase 3a rewrites placeholder nodes on pages the scan
already evicted, and all writers shared one file's lock. With one file per
4 MiB stripe, patch+ind takes 0.073 s instead of 0.22 s. Load phases
(mathlib, after): scan 0.69, names 0.065, levels 0.03, patch+ind 0.073,
decls 0.14 s (serial registration in file order). THP on the VM is `madvise`, `use_zero_page=1`.

The mathlib CPU timeline (0.25 s samples, 8 vCPU) shows ~1 core busy at
1.0 s and 1.8 s and all 8 cores only from 2.07 s; the remaining 9 s is
parallel checking.

## Checking phase by wall clock (mathlib, cpu-clock, samples after 2 s)

No spinning or waiting: `h_eval_miss` 26.0 %, `h_evaluate` 12.5 %,
`h_infer_here` 9.3 %, `h_eq_after_miss` 9.2 %, `h_eval_const_miss` 5.3 %
(1.8 % of instructions: memory-bound), `h_core_inner` 4.8 %, `h_reg*` 8.5 %,
`LevelListTable::find` 0.9 %. Evaluation is a larger share of time than of
instructions (38.5 % vs 33.5 %).

## callgrind, init, 1 thread (c4-standard-8, PGO build without target-cpu=native)

17.35 G Ir in total. Self cost, recursion merged:

| function | Ir |
|---|---|
| `h_eval_miss` | 2057 M |
| `h_evaluate` | 1016 M |
| `scan_chunk_direct` (ndjson parse) | 974 M |
| `h_push_new` | 656 M |
| `h_reg_new` | 537 M |
| `h_eq_after_miss` | 526 M |
| `memset` | 341 M |
| `h_core_inner` | 334 M |
| `memcpy` | 253 M |
| `fill_base_metas_range` | 174 M |
| `h_infer_here` | 172 M |
| `h_reg3` / `h_reg4` / `h_reg2` / `h_reg1` | 147 / 83 / 76 / 60 M |
| `h_check_miss_body` + `h_check_miss` | 284 M |
| `h_v_new` | 119 M |
| `parse_non_pure_streaming` | 109 M |
| `ValueCache::clear_tier1_and_above` | 73 M |
| fast_eval total (opt_ir, run_whnf, used_params, …) | ~290 M |

By file: `hc/mod.rs` 4956 M, reader 1089 M, libc 704 M, `eq.rs` 569 M,
`infer.rs` 473 M, `reduce.rs` 419 M, `fast_eval.rs` 293 M.

- memset: 109 M from `h_reg_new` (zeroing new value/memo slots), the rest
  mostly from Tier 1 resets (`reset_tier1` 212 M inclusive over 124 resets,
  `forget_tier1` 149 M, `clear_tier1_and_above` 106 M): ~470 M per run goes
  to clearing Tier 1 every ~76K values.
- `h_push` line 3012 (tier test + row lookup) 151 M; `h_push_new` entry
  111 M and the `eids.insert_at` 89 M.
- Reader is ~1.1 G of 17.35 G (6 %); hyperlean's reader is 12.7 % of 11.65 G
  (1.48 G), so parsing is not where the gap is.

## Conversion cost per check (init, 1 thread, `--features profile`, removed)

Steps of `h_eq(inferred, expected)` in `h_check`, log2 buckets:

| steps | calls | steps total |
|---|---|---|
| 0 | 2,174,840 | 0 |
| 1–7 | 341,153 | 978 K |
| 8–63 | 127,246 | 2,430 K |
| 64–511 | 39,369 | 6,541 K |
| 512–4095 | 3,814 | 3,329 K |
| 4096+ | 162 | 839 K (one call 88 K: `Char.val` / `UInt32.ofNatLT` vs `OfNat.ofNat 57344`) |

86 % of checks are free; ~70 % of conversion steps are in 40 K checks of
64–4095 steps. Sampled 512–1023 step checks: `Int.ediv`, `Omega` linear
combos (`LinearCombo.eval`, `Coeffs.get`, `Constraint.sat'`),
`WellFounded.Nat.fix` vs `_unary`, `Nat.cast`: arithmetic unfolding, not a
single pathological case.

## Other kernels

### hyperlean (seanyang0813/hyperlean 289b604)

Measured on aitp-dev (c4-standard-8, built with `lka.py build-checker`):

| | instructions | wall (`-j 1`) | RSS |
|---|---|---|---|
| init | 11.65 G | 2.98 s | 325 MB |
| std | 21.81 G | 5.26 s | 484 MB |

perf (init, self): `eval_open_app_miss` 29.4 %, `infer_open_app_miss`
20.8 %, reader `fast_app_run` 12.7 %, `def_eq_slow` 6.2 %, `eval_miss`
3.4 %, `unfold_step` 3.3 %, `check_lambda` 2.6 %, `whnf_slow` 2.4 %,
`trimmed` 2.3 %, `enter_binder_miss` 2.1 %. Instructions are the lowest in
the arena, but it runs one thread, so wall is 4× aitp's.


- Parser: export IDs used directly as node IDs (no re-interning); 24 B/expr;
  SSE2 prefix match of `{"app":{"arg":`, SWAR integers, mmap with
  `MADV_DONTNEED` per 32 MiB.
- Checks the syntax tree under an environment; infer/check memoized by
  `(node, params if level-dependent, env)`. An argument is evaluated only if
  the Pi codomain reads it (`VAL_UNUSED` otherwise): proofs are checked, not
  evaluated. Canonical binder locals (domain, let value, same-key depth) so
  envs hit across declarations. Lambda types are typed-binder closures (no Pi
  abstraction).
- Values: 16 B `ValRec` + 16 B `ValMemo` (whnf/core/type/unfold).
  Union-find over values: every whnf_core/unfold/force result and every
  positive defeq is unioned; negative verdicts expire per declaration.
  Bounded structural `same_conv` (fuel 512) first.
- O(1) `definitely_non_proof` from a 1-byte sort class per constant gates
  proof irrelevance.
- Tables pre-sized, flushed at a declaration boundary past 1.55M entries
  (−15.5 % on init vs. growing); 30M retention only −18 % more.
- Build: PGO on Init (`-j 1`), target-cpu=native, fat LTO, 1 CGU, panic=abort.
- Its own numbers: init 11.57 G Ir (README).

### lean-jl (Julia NbE, rev 43e2f8f, julia 1.14.0-beta2; measured on the VM)

| input | import only | full check | wall | RSS |
|---|---|---|---|---|
| init | 3.15 G | 15.34 G | 5.90 s | 2.1 GB |
| std | 4.07 G | 26.55 G | 10.13 s | 3.3 GB |
| cedar | 5.18 G | 32.95 G | 13.99 s | 4.2 GB |
| mathlib | 31.82 G | 248.95 G | 104.5 s | 11.0 GB |

Julia startup alone: 0.37 G. (perf `--jit` per-function profiles were taken by
an earlier session; raw files are in that session's scratch, not here.)

### aitp thread / heap matrix (earlier session, HEAD ≈ 0af13d5)

| config | init | std | cedar | mathlib |
|---|---|---|---|---|
| default | 19.11 G / 0.95 s | 34.00 / 2.84 | 41.97 / 3.51 | 282.17 / 26.5* |
| 1 thread | 19.62 / 3.38 | 31.16 / 5.54 | 40.34 / 7.99 | 276.07 / 58.7 |
| 1 thread, heap 2M | 14.78 / 3.23 | 27.17 / 5.60 | 36.60 / 8.64 | 272.48 / 55.5 |
| 8 threads, heap 1M | | 29.08 / 1.40 | 38.02 / 1.95 | 277.82 / 13.0 |

\* first run on a freshly created disk (lazily restored from the image): read
the test files once before timing.
