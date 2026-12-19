# Interchangeable conversion parts (2026-12-19, issue #10; not adopted)

The hc conversion check (`src/kernel/hc/eq.rs`) is Lean's: lazy delta
reduction by definitional height, with β/δ/ι/ζ, function and structure
eta, unit-like structures, proof irrelevance and universe comparison.
Issue #10 asks to try other algorithms beside it. They were tried as a
`conv` cargo feature chosen at run time, and removed again because none
is faster (below). The code is in commit `0c0e388`
(`src/kernel/hc/conv.rs`, `tests/conv.rs`); to rerun it:

```sh
git checkout 0c0e388 && cargo build --release --features conv
AITP_CONV=ext,trans AITP_CONV_CHECK=1 aitp input.ndjson   # any subset
AITP_DIAG=basic ...                                        # hit counts
```

| part | what it does | in `0c0e388` |
|---|---|---|
| `ext` = `eta,unit` | extensionality before computation (Bauer, Haselwarter, Petković, *An extensible equality checking algorithm for dependent type theories*, LMCS 2022): once per comparison, before any unfolding, the type decides. `unit`: values of a unit-like type are equal, where unit-like is a structure whose fields are all proofs or unit-like, or a function type into one. `eta`: a structure constructor against any other value compares fields with the other side's projections instead of unfolding it | `src/kernel/hc/conv.rs` `h_ext_first` |
| `trans` | every equality found joins a union-find (per heap tier, cleared with the equality memo), and a pair already in one class is equal without comparison | `trans_same` / `trans_union` |
| `AITP_CONV_CHECK=1` | typed conversion: whenever `a ≡ b` is found outside speculation, the types of `a` and `b` must be equal too (Γ ⊢ a ≡ b : A needs Γ ⊢ a, b : A); a violation is printed and the declaration stops | `h_check_typed` |

## Verdicts

Every mode keeps all verdicts of `run-arena.py target/arena --no-large`
(97 rejects, 140 accepts) and of the spec-diff fixtures (`cargo test
--features conv --test conv` at `0c0e388`). On the arena's 30 `outcome: either` corner
cases (not in the archive; exported here from their Lean sources with
v4.36.0) only `ext` moves, and only on unit-like eta:

| case | lazy | ext | trans | leanchecker | Lean4Lean |
|---|---|---|---|---|---|
| eta-unit-like-pi / -struct / -proof-field / -nested | reject | **accept** | reject | reject | reject |
| alg-conv-trans-quot-left | accept | accept | accept | reject | reject |
| alg-conv-trans-acc, alg-conv-trans-quot | reject | reject | reject | reject | reject |

`trans` does not decide `alg-conv-trans-*`: the closure joins only
equalities the algorithm establishes, and the middle term of those tests
(`f 1 (Acc.intro …)`, `Quot.lift f h (Quot.mk r z)`) is never reached
when comparing the two ends, which is exactly the non-transitivity the
tests show. Recording `left` and `right` first does not help either: their
terms are open (the section variables), so they live in Tier 1 and are
forgotten between declarations, as they must be. It joins only proven
equalities, unlike the C++ kernel's hash-gated union-find behind
`bugs/proj-of-stuck-prop` (still rejected, with 48 transitive hits).

`AITP_CONV_CHECK` ran 90 016 typed checks over the small arena and found
no equality between values of unequal types: partial correctness of the
algorithm in the sense of the typed-conversion confluence work (PACMPL
2026) holds empirically on these tests, with proof irrelevance, universes
and unit-like eta.

Hits on the small arena (`AITP_DIAG=basic`): `trans` 2957 (868 in
grind-ring-5), `ext` 525 field eta and 16 unit-like, mostly in
grind-ring-5 and the `perf/` loop and ite tests.

## Instructions

`perf/` (44 tests), cachegrind `I refs`, `AITP_THREADS=1`, musl release,
local; raw data in `raw/2026-12-19-conv-perf.tsv`.

| build / mode | total | vs. |
|---|---|---|
| default (feature off) | 21.734 G | 0.99999× before |
| `conv`, no part on | 21.747 G | 1.00056× before |
| `ext` | 21.777 G | 1.0014× conv |
| `trans` | 21.770 G | 1.0011× conv |
| `AITP_CONV_CHECK` | 21.784 G | 1.0017× conv |

Per test, against `conv` with no part on:

- `ext` wins 9.9% on `folded-constant-first` and `-last`: comparing
  `tagged (count n)` with `(false, count n)` field by field finds the
  plain `count n` pair identical, so only `isZero (count n)` is
  evaluated. It loses 8.7% on `shared-subterm` and 1–2% on the loop and
  ite tests, where computing a type at every comparison is pure cost.
  `eta` alone is 1.0003× in total (folded-constant 0.90×, but
  `discarded-argument` 1.038×), `unit` alone 1.0013× (`shared-subterm`
  1.056×, `discarded-argument` 0.96×).
- `trans` never wins: its 2957 hits save less than the union-find's
  bookkeeping on every equality costs, up to 2.2% (`fueled-chain`).
- The typed check costs at most 2.3% (`ite-taken-branch`), because the
  types it compares are mostly already in the type memo.

None is kept: `ext` decides more than Lean's kernel
(unit-like eta is `outcome: either`) and is not faster overall, and
`trans` costs without a win. The `eta` ordering is the one candidate
for a speed-up, if restricted to cases like `folded-constant` where the
other side is a delta-unfoldable application.
