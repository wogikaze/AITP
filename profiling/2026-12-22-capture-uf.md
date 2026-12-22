# 2026-12-22 Closure capture, compare loop, union-find

Follows `2026-12-22-hyperlean-vs-aitp.md`. Goal: large tests first.

## Changes

- Arena metadata widened from 32 to 64 bits: exact free-bvar mask for
  `0..59`, overflow at 59, then `IS_BVAR`, `HAS_LOCAL`, `META_READY`,
  `UNIV_PARAM`. `under_binder_meta` keeps a conservative top mask bit when
  overflow is set, mirroring the old saturating highest-bvar field.
- Closure capture uses the exact mask directly for masks up to 59 bits
  (`h_capture_mask32` / `h_capture_mask64`, sparse `trailing_zeros` +
  `h_outer`), with the old 128-bit `h_free_mask` fallback only past 59.
  No trim memo: the recursive `TrimWindow` and a top-level-only variant were
  both measured slower on Init.
- Conversion loop: memo check after `a`/`b` change, past-head cap 4 (was
  32), and a no-op fast path in `h_core_inner` for applications whose head is
  an ordinary constant (delta unfolding is `h_delta`).
- Union-find over values (4 B/value, path halving). Tier 0 roots never point
  into Tier 1; surviving Tier 1 links are repaired on rollback and fresh
  slots are roots on allocation. Unions are recorded for whnf and delta
  memo results, positive equalities and successful speculation; UF is
  checked in `h_eq_after_miss`, `h_eq_args` and after loop values change.
- Not kept: head-class byte in `FastConst` (extra `fast_const` in
  `h_literal_eta` cost more than it saved) and trim caches.

## Measurements

WSL2, `valgrind --tool=callgrind`, `AITP_THREADS=1`, non-PIE symbol builds
unless noted.

| | init | con-leche |
|---|---:|---:|
| original HEAD `f1ceed0` (PIE dynamic) | 17.395 G | 50.516 G |
| exact-mask capture (PIE dynamic) | 17.340 G | 48.894 G |
| + memo / past cap / core fast path | 17.144 G | |
| + union-find | 17.181 G | 42.825 G |

The UF regression on init is ~37 M (0.2 %); on con-leche it saves 6.07 G
(12.4 % from the sparse-capture build, 15.2 % from the original).

Profile counters (`--features profile`, con-leche, 1 thread):

| | sparse capture | + UF |
|---|---:|---:|
| steps | 53.01 M | 47.20 M |
| eval misses | 30.81 M | 30.08 M |
| equal hits | 5.41 M | 1.93 M |
| equal misses | 3.69 M | 3.28 M |

Small arena suite (`run-arena.py`, 442 tests): 0 wrong, 0 declined.

## VM A/B (`aitp-dev`, arena PGO build, static non-PIE glibc)

Interleaved 5 runs each of `f1ceed0` (`base`) and `cfa25b4` (`cfa`):

| test | base wall | cfa wall | base RSS | cfa RSS |
|---|---:|---:|---:|---:|
| init | 0.68–0.71 s | 0.68 s | 420 MB | 456 MB |
| con-leche | 1.67–1.74 s | 1.57–1.59 s | 320 MB | 369 MB |

`arena-interleaved.py` single runs: init 17.31 G -> 17.08 G instructions,
con-leche 48.99 G -> 43.57 G instructions. Wall is unchanged on init and
about 7 % better on con-leche; RSS is still well below the other checkers.

## Tried and dropped

- Recursive trim memo: init 17.451 G (+56 M), con-leche trim hit rate 21 %.
- Top-level trim memo: init 17.386 G (+46 M), con-leche hit rate 15 %.
- `FastConst` head-class skip in `h_ctor`/`h_literal_eta`: init 17.185 G
  (+41 M over 17.144 G); `h_literal_eta` self +27 M, `h_core_inner` +42 M.
- Speculation failure cache not worth it on Init: 559 K calls, 528 K true.

## Retention (aitp-all, non-PGO, 8 threads, instructions:u / wall / RSS)

`AITP_HC_HEAP` sweep on `cfa25b4`, default vs 800 K: init 18.33 G → 17.64 G
(wall 0.73 → 0.74 s), std 34.57 → 30.86 G (1.18 → 1.24 s), cedar 47.50 →
42.92 G (1.72 → 1.77 s), con-leche 47.68 → 41.56 G (1.64 → 1.73 s). RSS 1.5-2x.
navier-stokes-euler and cslib gain 1 % for +4 % wall: unchanged. 1.6 M gains
only 0.5 % more. The default for ≥ 6 workers below 16 M nodes is now 800 K
(init 17.65, std 30.92, cedar 42.93, con-leche 41.58 G). Still above
hyperlean (cedar 30.5 G, con-leche 25.2 G). `scripts/heap-sweep.sh` runs it.

## Derived rules (ported, measured, not kept)

Correction: the causes given here (template compilation and interpretation) are
wrong; see "Why the port failed" in `2026-12-22-hyperlean-vs-aitp.md`.
Update: the fixed version (recursor-jump guard, no rollback, 16 K table,
threshold 32) is merged as `7a17799`; PGO validation is in the same note.

On top of `3028c65` (retention), a hyperlean-style derived-rules port was
built on the `derive-wip` branch: fresh-local body evaluation, recursor-major
decision-tree splits, a 512-entry hot table, threshold 256, `FxHash` compiler
maps, fixed-size compiler/firing arrays, `ConstApp`, and lightweight
projection reduction. It derives 230 / 417 rules (init / con-leche) and fires
200 K / 547 K times. The PGO binary (`e21e519`) is still slower than the
retention baseline:

| test | retention instructions | derived instructions | retention wall | derived wall |
|---|---:|---:|---:|---:|
| init | 15.26–15.28 G | 18.20–18.40 G | 0.69–0.70 s | 0.85–0.91 s |
| con-leche | 34.72–34.95 G | 39.33–39.80 G | 1.56–1.60 s | 1.86–1.96 s |

Firing existing rules during speculation (`3fba867`) makes con-leche profile
steps neutral (46.419 M vs 46.446 M, eval misses −1.9 %) but init is still
+4.9 % steps and +3.7 % eval misses. The compilation of templates and the
template interpreter cost more than the body evaluation they replace. Missing
hyperlean pieces include structure (`Proj`) blocker splits, self-tail-call
optimisation, and its full direct-leaf path. Not merged; WIP is on
`derive-wip`.

Compile-only diagnostic (`474d2f2`, same port, rules compiled but never
fired): init 16.19–16.24 G (+6.2 % over retention), con-leche 38.26–38.92 G
(+10–12 %). The remaining ~+13 % init / +1–4 % con-leche is the firing
itself: even with templates already compiled, replacing body evaluation with
template execution costs more than it saves. The templates are compiled from
the WHNF under fresh locals and only split on recursor majors, so reductions
that depend on structure projections or other actual-argument values stay
stuck and are left for the caller. The generic interpreter also bypasses the
eval cache and lacks hyperlean's full direct-leaf/TCO paths.

## Arena-style A/B against hyperlean (aitp-all, `301f722`, PGO build, same run)

`scripts/gcp-bench.sh run` with `--checker aitp --checker hyperlean`:

| test | aitp Ir / wall / RSS | hyperlean Ir / wall / RSS | Ir ratio |
|---|---|---|---|
| cedar | 40.13 G / 1.88 s / 693 MiB | 31.47 G / 10.29 s / 547 MiB | 1.28x |
| con-leche | 38.03 G / 1.72 s / 735 MiB | 26.22 G / 7.19 s / 525 MiB | 1.45x |

Instructions do not depend on the worker count (non-PGO, con-leche: 1 / 2 / 4 /
8 workers = 40.2 / 40.7 / 41.2 / 39.5 G), so there is no parallel overhead to
remove. The gap is engine work: evaluation (`h_eval_miss` self 15.7 % on
cedar), conversion (`h_eq_after_miss` 39 % inclusive) and capture (`h_capture_mask32`
6 %).

## cedar counters (`--features profile`, 1 worker, `38afb15`)

steps 57.0 M; beta 19.95 M; delta 4.49 M (unfold 3.19 M); iota 0.84 M;
nat 2.80 M. Caches (hit %): eval 63.9 (36.0 M misses), ty 49.8 (17.8 M
misses), core 39.3 (9.9 M), equal 27.6 (4.5 M), wh 20.4 (3.9 M), delta 9.6
(4.1 M), checked_binders 20.4 (2.2 M). About 1100 instructions per eval miss
overall; eval misses (36 M) and type misses (17.8 M) are where the volume is,
and the low wh / delta hit rates mean unfolding results are rarely reused.
Next measurement: per-miss-kind instruction cost (eval of App / Lam / Pi /
Const; type of App vs Lam) to see which kind a cheaper path could cover.

## Hottest instruction sites (init, 1 worker, `perf record -e instructions:u`, non-PGO)

The profile is flat. The top site is `h_eval_with_args+795` at 2.2 %, then
`h_reg+177` at 2.2 % (hash-cons probe), `h_reg3+119` 1.4 %, `h_infer_here+4168`
1.0 %, `h_capture_mask32+1086` 1.0 %; everything else is below 1 %. No single
loop or probe accounts for the gap to hyperlean, which confirms that the
remaining cost is the number of operations (36 M eval misses, 17.8 M type
misses on cedar), not the cost of one of them.
