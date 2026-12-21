# 2026-12-22 Handoff: read hyperlean's design, then close the large-test instruction gap

Goal (absolute): beat every arena checker on every test in wall time,
instructions and max RSS; then minimize wall. Large tests first.

## Where we stand (main at a8c2291 + this file)

Same VM, all 19 checkers, `scripts/arena-board.py` on the run's `_results`:

- instructions: aitp not best on 78/482 small tests (hyperlean 69) and on
  5/6 large ones: con-leche 46.6 G vs hyperlean 25.2 G (1.85x), cedar 41.8 vs
  30.5, navier-stokes-euler 64.9 vs 55.2, cslib 100.3 vs 86.3, mathlib 279.6
  vs lean-jl 250.0; init 16.6 vs 11.66, std 30.4 vs 21.8 (hyperlean).
- max RSS: best on all large tests; 6 small ones lost
  (perf/grind-field-kernel-cancel 1.63x, perf/magma-string-n4 1.30x, ...).
- wall: small tests tie within ~1 % (harness floor). Large ones must be
  judged on the arena or a Tokyo VM: `aitp-all` (asia-northeast2-a, stopped,
  all checkers built) runs the same binary at IPC 0.95, about half the arena.

Profiles (con-leche, cedar, init): no concentrated cost. Top 100 declarations
are 36 % / 20 % / 24 %; by function h_eq_after_miss 16 %, h_eval_miss 15 %,
h_evaluate 15 %, h_core_inner 9.5 % (con-leche). See also
`2026-12-21-arena-wall-instr.md` (heap size, syntax-directed check: measured).

## Not done: hyperlean's design was never read

Only its README / OPTIMIZATIONS.md and callgrind function names were looked
at. The claim "the gap is an engine-wide constant factor" is an inference
from aitp's side. Read (https://github.com/seanyang0813/hyperlean, ~8.6K lines):

| aitp cost | read |
|---|---|
| evaluation (~40 % of init) | `src/eval.rs`, `src/value.rs` |
| conversion (~50 % inclusive) | `src/conv.rs` |
| iota / delta | `src/reduce.rs`, `src/derive.rs` |
| inference on syntax (aitp's port of it was +10-14 %) | `src/infer.rs` |

Differences its README names, unverified in code: recursor rules and
definitions compiled to bytecode (`derive.rs`, `fire_rule`); Union-Find
E-classes in conversion (`args_uf_congruent`, `cached_whnf_congruent`);
1-byte `head_class` / `sort_class` tables per constant; retention of 1.55 M
(`-j 1`) / 900 K (`-j N`) values against aitp's 200-400 K; inference over
`(expr, env)`.

Deliverable: per mechanism, what aitp does instead, hyperlean's callgrind
share for it, and the expected saving if ported; then port in that order.

## Tools

- Deterministic instruction counts without a PMU (WSL has none):
  `valgrind --tool=callgrind` on a static non-PIE glibc build like the
  arena's (`--target x86_64-unknown-linux-gnu`, `-Ctarget-cpu=x86-64-v3
  -Crelocation-model=static -Ctarget-feature=+crt-static`, crtbeginS.o linked
  as crtbeginT.o as in `scripts/arena-build.sh`). Valgrind counts every
  iteration of `rep stos/movs`: subtract memset/memcpy. hyperlean builds with
  plain `cargo build --release` and runs under callgrind as is.
- `--features profile` + `AITP_PROF_OUT=` prints steps and cache hit counts;
  `AITP_DECL_COST=file` writes instructions per declaration (needs a PMU).
- VM: `gcloud compute instances start aitp-all --zone asia-northeast2-a`;
  `GCP_ZONE=asia-northeast2-a GCP_VM=aitp-all KEEP=1 scripts/gcp-bench.sh run
  REV -- --test ... --checker ...`. `perf record` there needs
  `sysctl kernel.perf_event_paranoid=1` and `scripts/arena-build.sh --stacks`.
  The image's large-test symlinks were relative to the arena root; they are
  absolute on this VM now.
- Another session works on main too (compaction, seed, fast_eval): fetch and
  rebase before every push, and work in a separate worktree.
