# 2026-12-22 Plan: port hyperlean's derived rules (stage list and bound)

State (`3028c65`, aitp-all, 8 workers, non-PGO): con-leche 40.0 G, cedar 42.7 G;
arena hyperlean 25.2 G / 30.5 G (not re-measured on this VM).

Inclusive share on cedar (perf, 1 M-instruction samples): `h_iota` 13.9 %,
`h_delta` 13.2 %, `h_apply_source` 11.5 %, `h_apply_rule` 5.9 %,
`h_whnf_inner` 12.2 %. These overlap; derived rules replace the part of
`h_delta` + `h_iota` that evaluates definition bodies and instantiates rule
RHSs. hyperlean's own estimate against aitp (hyperlean-vs-aitp.md): at most
1.2 G on init, 4.9 G on con-leche (12 %). Even all of it leaves con-leche near
35 G against 25 G: the port alone cannot reach the goal.

Stages, each with `cargo test`, `run-arena.py` (0 wrong) and an aitp-all A/B:
1. Count unfolds per `(name, levels)`; derive after 32 (no behaviour change).
2. Symbolic evaluation of the definition on fresh locals, split on recursor
   majors (<= 4), into a decision tree; reject anything unsound (partial,
   unsafe, `let`, non-structural) and fall back to `h_delta`.
3. Template compilation and `fire_rule`; self tail calls.
4. `direct_rec_fields` in iota.
Soundness gate: every derived reduct is a value the plain path would also
reach (same `h_whnf_core` result); check by running both on the small suite
and comparing steps.

## Outcome (added 2026-12-22 16:10)

Superseded by `capture-uf.md` "Derived rules (ported, measured, not kept)": the
port (branch `derive-wip`) was built and is slower on the PGO arena build:
init 15.27 -> 18.3 G, con-leche 34.8 -> 39.5 G, wall +20 %. Do not restart it
as planned above. With PGO the retention baseline is con-leche 34.8 G (vs.
hyperlean 25.2 G): the remaining gap is 1.38x, not the 1.6x seen on the
non-PGO VM binary.
