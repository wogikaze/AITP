import SpecForge
set_option debug.skipKernelTC true

/-! Minimal repro: AITP evaluates `Nat.pow` with an exponent that does not fit
    in 32 bits; the official kernel refuses to. -/
theorem bad_pow_one_u32over : Nat.pow 1 4294967296 = 1 :=
  by unchecked (Eq.refl (Nat.pow 1 4294967296))
theorem bad_pow_zero_u32over : Nat.pow 0 4294967296 = 0 :=
  by unchecked (Eq.refl (Nat.pow 0 4294967296))
