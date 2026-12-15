-- Source of `cast_good.ndjson` (lean4export, Lean v4.34.1).
-- `cast_bad.ndjson` appends by hand an axiom `ax12 : (1 : Nat) = 2` and
-- `k_cast_bad : @Eq.rec Nat 1 (fun _ _ => Bool) true 2 ax12 = true := rfl`,
-- which Lean rejects: the indices `1` and `2` differ, so the cast is stuck.

axiom ax11 : (1 : Nat) = 1

/-- A cast along an axiom whose sides agree reduces by the K rule. -/
theorem k_cast : (@Eq.rec Nat 1 (fun _ _ => Bool) true 1 ax11) = true := rfl
