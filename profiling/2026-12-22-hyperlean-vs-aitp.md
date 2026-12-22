# 2026-12-22 hyperlean read against aitp: where the instruction gap is

Follows `2026-12-22-handoff-hyperlean-study.md`. hyperlean `b2cb4ec`
(`src/{value,tables,eval,conv,reduce,derive,infer}.rs` read in full), aitp
`c5898bb`.

## Result

The gap is not an engine-wide constant factor. It is in conversion.

Inclusive Ir, 1 thread, same machine and flags (below):

| | init aitp | init hyperlean | con-leche aitp | con-leche hyperlean |
|---|---|---|---|---|
| total | 17.15 G | 12.79 G | 49.54 G | 28.92 G |
| conversion (`h_eq_after_miss` / `def_eq_slow`) | 8.41 G | 4.38 G | 27.28 G | 11.85 G |
| everything else | 8.74 G | 8.41 G | 22.26 G | 17.07 G |
| closure capture, self (`h_capture*`, `h_free_mask` / `trimmed`, `deep_agree`) | 1.08 G | 0.26 G | 5.94 G | 1.48 G |

- init: conversion is 4.03 G of the 4.36 G gap (92 %). Outside conversion
  the two engines cost the same, although hyperlean checks on syntax and
  aitp on values. This agrees with the syn1 experiment of 12-21.
- con-leche: conversion is 15.4 G of the 20.6 G gap (75 %).
- Closure capture is a self cost that occurs inside and outside conversion
  (the split was not measured): 4.5 G more than hyperlean on con-leche, which
  is close to the 5.2 G gap outside conversion there.

## Conditions

WSL2 host (no PMU), `valgrind --tool=callgrind` 3.22, `-j 1` /
`AITP_THREADS=1`, arena exports `init.ndjson` (348 MB) and `con-leche.ndjson`
(702 MB). Both built without PGO, `-C target-cpu=x86-64-v3`, fat LTO:
hyperlean `cargo build --profile prof`; aitp `cargo build --release --target
x86_64-unknown-linux-gnu` with `CARGO_PROFILE_RELEASE_STRIP=false
CARGO_PROFILE_RELEASE_DEBUG=1` (dynamic glibc runs under valgrind as is).
PGO builds on the VM are 11.65 G / 16.2 G on init: same ratio.
`scripts/cg-agg.py` gives self Ir and call counts per function; inclusive
figures are `callgrind_annotate --inclusive=yes`, first recursion level.
Counters: aitp `--features profile` (with `ids`/`eids` misses counted in
`h_v_new`, `h_reg_new`, `h_push_new`, not committed); hyperlean
`HYPERLEAN_STATS=1` plus a cumulative count of `Store::recs`/`envs` at each
reset (local patch).

## Event counts

| | init aitp | init hyperlean | con-leche aitp | con-leche hyperlean |
|---|---|---|---|---|
| values created | 11.12 M | 6.53 M | 21.83 M | 11.38 M |
| environment rows created | 10.65 M | 6.06 M | 23.98 M | 12.17 M |
| eval misses | 14.44 M | 10.03 M | 31.15 M | 20.37 M |
| type misses (`ty` / `infer_*_miss`) | 6.43 M | 4.40 M | 13.34 M | 9.18 M |
| conversions past the memo | 1.60 M | 1.20 M | 3.72 M | 2.94 M |
| unfolds (hyperlean: plain + `fire_rule` calls) | 1.71 M | 0.48 + 0.74 M | 2.84 M | 0.69 + 1.03 M |
| iota (hyperlean: `reduce_iota` calls) | 0.43 M | 0.12 M | 1.04 M | 0.26 M |
| whole-heap resets | 22 (+138 Tier 1) | 9 | 28 (+216 Tier 1) | 17 |
| max RSS | 124 MB | 296 MB | 159 MB | 540 MB |

Cost per event is close (eval miss 229 vs ~316 Ir self, application lookup
149 vs 121 Ir, new row 86 vs 57 Ir). aitp does 1.4–1.9 times the events.

## Mechanisms

Share = hyperlean's Ir on init (self unless marked incl.).

| hyperlean | aitp instead | hyperlean share | measured in aitp | expected if ported |
|---|---|---|---|---|
| Lazy delta loop `def_eq_distinct`: per turn a UF find, ≤ 4 past heads, two `delta_height`, one memoized `unfold_step` + `whnf_core`. Head kind from a 1-byte `head_class` table. | `h_compare_loop` runs per turn `h_numeric_kind` ×2–4, up to 32 `compare_path` entries, Bool observation, `h_literal_eta` ×2, `h_bounded_core`/`h_core` ×2, `h_ctor`. | `def_eq_slow`, `def_eq_distinct`, `quick_def_eq`, `args_eq`, `probe_same_head`, `def_eq_pi`/`lam`, `app_core`: 0.83 G (6.5 %); con-leche 2.11 G | `h_eq_after_miss`, `h_eq_args`, `h_speculate`, `h_eq_binders`, `h_numeric_kind`, `h_literal_eta`, `h_ctor`, `h_core_inner` self: init 2.20 G, con-leche 9.49 G. con-leche: 1053 Ir self per `h_eq_after_miss`; per conversion 7.5 `h_numeric_kind` and 8.9 `h_core_inner` calls (all callers). | upper estimate from the self-cost difference: init −1 G (6 %), con-leche −6 G (12 %) |
| Union-find over values: every `whnf_core`, unfold, `whnf` alias, forced closure and positive `def_eq` is unioned; `def_eq` first compares roots; `args_uf_congruent`; bounded structural `same_conv` (fuel 512) before anything else. | `EqualMap` of exact pairs, no transitivity; memo of reducts per value but no link from a reduct back. | `uf_find_slow` 39 M, `same_conv` + `same` 255 M (con-leche 652 M). Its own ablation: no UF for lambdas +3.0 %. | Not measured. Successful congruence checks are 8.0 M of 24.7 M steps and 28 % of eval misses on init (13.1 M of 53.4 M steps, 22 % on con-leche): this is the work UF can answer. Failed or expired speculation is only 1 % of steps on init, 6 % on con-leche. | unknown: prototype needed. Bound: the conversion gap left after the row above (init ~3 G, con-leche ~9 G) |
| Exact 64-bit free-variable mask per node from the parser (`fact_mask`), `trimmed(env, mask)` memoized in a direct-mapped `TrimWindow`; `deep_agree` past 64. | 31-bit mask in `meta`; beyond it `h_free_mask` walks the term (cache hit rate 35 %) and `h_capture_mask128` re-pushes up to 128 rows. | `trimmed` 264 M (2.1 %), 88 Ir/call | init 1.08 G; con-leche 5.94 G (12 %): `h_free_mask` 1.61 M calls × 1260 Ir, `h_capture_mask128` 1.63 M × 1113 Ir, `h_capture` 7.09 M × 226 Ir | con-leche −4 G (8 %), init −0.7 G (4 %): the difference to hyperlean |
| Retention: one flush past 1.55 M table entries (~700 K values). | Tier 0 flush at the worker's soft limit, Tier 1 at 76 K values. | (its own: −15.5 % against small tables) | soft0 = soft1 = 1.5 M: init values 11.1 → 7.9 M, eval misses 14.4 → 11.5 M, steps 24.7 → 19.1 M, RSS 124 → 334 MB; con-leche values 21.8 → 17.5 M, steps 53.4 → 45.2 M, RSS 159 → 339 MB. soft0 only (1 M): values 9.0 M, RSS 181 MB. | 12-21 measured −11 % Ir at 2 M, wall +0.1 s, RSS ×2 on 8 threads. A decision on RSS/wall, not a port. |
| Derived rules (`derive.rs`): after 32 unfolds of `(name, levels)` the definition is run on fresh locals, split on recursor majors (≤ 4) and compiled to a template; `fire_rule` builds the reduct with no body evaluation, no iota, with self tail calls. `direct_rec_fields`: iota applies the minor to fields and IHs without the rule RHS. | Every unfold evaluates the body, every iota instantiates the rule RHS. `fast_eval` covers closed Bool/Nat only. | `fire_rule` 333 M self, 1.48 G incl. (742 K fires, 137 rules) | `h_iota` incl. 3.44 G against `reduce_iota` + `fire_rule` 2.19 G on init; 8.66 G against 3.73 G on con-leche (overlaps conversion) | ≤ 1.2 G init, ≤ 4.9 G con-leche; 1.3 K lines |
| Check on syntax, `VAL_UNUSED` for arguments the codomain never reads, typed-binder closures for lambda types. | Evaluate, then infer on values; `h_abstract_pi` + `h_replace`. | `infer_spine` 2.13 G (16.6 %) | Outside conversion the totals match (first table). syn1 (12-21) was +10–14 %. `h_replace` is 0.14 G on init. | none: do not port |
| Lambda domains as `Delayed` closures. | Domain evaluated with the lambda. | `force_delayed` 17 M | Eval misses under a lambda domain: 397 K of 14.4 M (2.7 %) on init, 58 K of 31.1 M on con-leche. | ≤ 0.2 G init: do not port |
| `agrees` window: last environment per node, hit if it agrees on the mask. | Direct-mapped `(expr, env cut at the outermost used binder)`. | inside `eval_spine` | Not separated. Eval misses: hyperlean 10.0 M with 9 resets, aitp 11.5 M with 2. | small |

## Order

1. Closure capture for deep contexts: mechanical, 8 % of con-leche.
2. `h_compare_loop` per-turn cost: a class byte per head constant to skip
   the numeric / literal / Bool tests, memo and identity tests first.
3. Union-find prototype, to measure it.
4. Retention, once 1–3 show what is left: it costs RSS and wall.
5. Derived rules.

## Ablations (2026-12-22, `d80337d`)

hyperlean `289b6049` with one mechanism switched off at a time (all verdicts
unchanged except where noted), aitp `3028c65`; both without PGO, x86-64-v3,
1 thread, `instructions:u` on aitp-dev, aitp at the same 1.55 M retention.

| G instructions | init | std | cedar | con-leche |
|---|---:|---:|---:|---:|
| aitp | 15.33 | 28.23 | 40.06 | 34.93 |
| hyperlean | 13.03 | 24.28 | 33.96 | 28.06 |
| no derived rules | 16.02 | 28.14 | 38.72 | 34.25 |
| no environment-agreement hit (exact env only) | 16.46 | 32.16 | 41.92 | 39.57 |
| no closure trimming | 16.54 | 28.96 | 39.46 | 33.00 |
| unused arguments evaluated and kept | 14.20 | 26.84 | 37.35 | 31.04 |
| no structural pre-comparison | 13.22 | 24.55 | 34.10 | 28.06 |
| no quick non-proof test | 13.20 | 24.55 | 34.37 | 28.32 |
| iota through the rule RHS | 13.14 | 24.49 | 34.32 | 28.43 |
| no unions from reductions | 13.06 | 24.40 | 34.01 | 28.55 |

- Without derived rules hyperlean needs as much as aitp (-3..+5 %): they are
  the gap. The other large rows are things aitp already does in its own way.
- Within the rules, structure splits, self tail calls, 4 split levels and leaf
  rules are worth <= 2 % each; threshold 32 instead of 256 is 2-4 %. Compiling
  without firing costs 1-2 %.
- hyperlean runs with `-j 1` in the arena. With `-j 8` and 800 K values per
  worker it needs 14.58 G on init and 30.55 G on con-leche (+12 % / +9 %).
  aitp from 1 thread at 1.55 M to 8 at 800 K: init 17.16 G (+12 %), con-leche
  39.38 G (+13 %).

## Why the port failed, and the fix (branch `derive-fix`)

The port (`derive-wip`) was not slow because templates are slow (`h_fire_derive_rule`
is 0.21 G of init). Same conditions as above, changes cumulative:

| G instructions | init | std | cedar | con-leche |
|---|---:|---:|---:|---:|
| base `3028c65` | 15.33 | 28.23 | 40.06 | 34.93 |
| `derive-wip` | 20.03 | 32.19 | 43.04 | 40.66 |
| no `rollback_tier1` after each compiled rule | 18.47 | 30.32 | 41.34 | 35.26 |
| conversion ignores rules that jump into a recursor | 15.02 | 27.66 | 40.00 | 33.00 |
| rule table 512 -> 16 K entries (direct-mapped) | 14.40 | 27.00 | 39.25 | 32.26 |
| threshold 256 -> 32 | 13.71 | 26.45 | 38.18 | 31.37 |

That version was unsound. Rule parameters had the type `Prop`, so terms of a
type parameter were proofs, equal by proof irrelevance, and a stuck K cast got a
rule reducing it (`tests/derived_rules`: `derive-wip` and the last row above both
accept the false statement and reject the true one). hyperlean uses `Prop` too,
but turns K, eta and memos off while deriving. Fixes on `derive-fix`:

- Parameters have a type of which nothing can be inferred; a reduction that
  needs it is stuck. No measurable cost.
- Speculations count unfolds and derive rules too (20-30 % of all unfolds): -3..-7 %.
- Native `Nat` operations stay folded in rules. Unfolded, `Nat.div x y` became
  `Nat.div.go`, counting in unary on literals: std and cedar did not finish.
- No rules for their auxiliary definitions (`Nat.ble._f`): a fire is one step,
  so a speculation counted much further before running out (cedar hung).

Prototype with tunables, conditions as above: init 12.74, std 24.98, cedar
35.81, con-leche 28.72 (hyperlean 13.03, 24.28, 33.96, 28.06). Thresholds 2-32
are within 3 %; 32 is best. Structure splits are worth <= 1 % and were left out.

PGO, 8 threads, `cbe0449` -> `4dd73ca`, medians (3 runs; last three tests 2):

| | G instructions | hyperlean | wall s | RSS MiB |
|---|---:|---:|---:|---:|
| init | 15.19 -> 12.47 (-18 %) | 11.65 | 0.83 -> 0.64 | 553 -> 416 |
| std | 26.60 -> 23.25 (-13 %) | 21.81 | 1.34 -> 1.13 | 603 -> 447 |
| con-leche | 34.71 -> 28.44 (-18 %) | 25.22 | 1.78 -> 1.52 | 703 -> 531 |
| cedar | 37.35 -> 33.16 (-11 %) | 30.54 | 1.99 -> 1.73 | 700 -> 546 |
| navier-stokes-euler | 61.26 -> 59.12 (-3.5 %) | 55.24 | 3.26 -> 2.97 | 564 -> 528 |
| cslib | 98.60 -> 93.72 (-5 %) | 86.30 | 4.77 -> 4.58 | 653 -> 636 |
| mathlib | 271.6 -> 265.7 (-2 %) | 261.7 | 12.55 -> 12.62 | 1251 -> 1236 |

reachability and init-prelude are unchanged. In hyperlean itself the rules are
worth 2.7 % on mathlib and navier-stokes-euler and 5.6 % on cslib, so little is
left there. Checks: 442 small Arena tests correct; every fire compared with
the plain unfolding (3000 steps) on init, std and con-leche: 1,919,979 equal, 0
different, 132 undecided. On cedar that check mode itself rejects
`pe_datetime_toTime` (no difference reported; the normal build accepts it).

### PGO validation of the first, unsound version (`7a17799`)

Arena PGO build on `aitp-dev` (`scripts/arena-build.sh`, static non-PIE glibc,
trained on `init.ndjson`), 8 threads, `scripts/quick-bench.sh`, 3 runs:

| G instructions / wall / max RSS | retention `3028c65` | `derive-fix` |
|---|---:|---:|
| init | 15.24-15.27 / 0.83-0.84 s / 553-567 MB | 13.90-13.91 / 0.75-0.76 s / 491-502 MB |
| con-leche | 34.59-34.94 / 1.81-1.88 s / 708-730 MB | 30.58-31.15 / 1.60-1.67 s / 633-681 MB |

- -8.8 % init / -11 % con-leche instructions, -10 % / -12 % wall, -11 % / -8 %
  RSS.
- PGO training on init succeeded. con-leche 10/10 stable: the recursor-jump
  guard removes the deep recursions; no Nat/Int skips are needed.
- `cargo test`, `cargo test --features profile`, and the 442-test small arena
  suite pass (194 accepted, 0 wrong, 0 declined).
- Remaining gap to hyperlean: init 13.9 vs 11.65 G, con-leche 30.6 vs 25.22 G.

### AITP `agrees` window (tried, dropped, branch `agrees` `c07659d`)

Hyperlean's last-environment-per-node cache with mask agreement, added as a
second-level cache after AITP's exact `(expr, env cut)` cache. PGO build, 8
threads, 3 runs against `derive-fix`:

| G instructions / wall / max RSS | `derive-fix` | `agrees` |
|---|---:|---:|
| init | 13.93-13.98 / 0.73-0.76 s / 504-511 MB | 14.68-14.73 / 0.74-0.77 s / 497-502 MB |
| con-leche | 30.51-30.96 / 1.52-1.58 s / 612-666 MB | 31.67-32.06 / 1.60-1.64 s / 627-681 MB |

+5.3 % init / +3.5 % con-leche instructions. AITP's exact env-cut cache already
captures the reuse; the extra lookup and agreement walk cost more than the
hits.
