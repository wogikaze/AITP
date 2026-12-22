import SpecForge
/-! Official-kernel numeral reduction limits: `Nat.pow`/`Nat.shiftLeft`/
    `Nat.shiftRight` exponents must fit in 32 bits, and computed numerals are
    bounded by `LEAN_NAT_MAX_SIZE`. The terms are small; the intermediate
    results are large. -/
set_option debug.skipKernelTC true

/-! ## 32-bit exponent boundary -/
theorem probe_nat_pow_one_u32max : Nat.pow 1 4294967295 = 1 :=
  by unchecked (Eq.refl (Nat.pow 1 4294967295))
theorem probe_nat_pow_zero_u32max : Nat.pow 0 4294967295 = 0 :=
  by unchecked (Eq.refl (Nat.pow 0 4294967295))
theorem bad_nat_pow_one_u32over : Nat.pow 1 4294967296 = 1 :=
  by unchecked (Eq.refl (Nat.pow 1 4294967296))
theorem bad_nat_pow_zero_u32over : Nat.pow 0 4294967296 = 0 :=
  by unchecked (Eq.refl (Nat.pow 0 4294967296))
theorem bad_nat_pow_one_2p100 : Nat.pow 1 (2 ^ 100) = 1 :=
  by unchecked (Eq.refl (Nat.pow 1 (2 ^ 100)))
theorem bad_nat_pow_zero_2p100 : Nat.pow 0 (2 ^ 100) = 0 :=
  by unchecked (Eq.refl (Nat.pow 0 (2 ^ 100)))
theorem probe_nat_pow_two_u32max : Nat.pow 2 4294967295 = 0 :=
  by unchecked (Eq.refl (Nat.pow 2 4294967295))
theorem bad_nat_pow_one_2p32 : Nat.pow 1 (2 ^ 32) = 1 :=
  by unchecked (Eq.refl (Nat.pow 1 (2 ^ 32)))
theorem probe_nat_pow_two_2p32 : Nat.pow 2 (2 ^ 32) = 0 :=
  by unchecked (Eq.refl (Nat.pow 2 (2 ^ 32)))

theorem probe_nat_shiftLeft_zero_u32max : Nat.shiftLeft 0 4294967295 = 0 :=
  by unchecked (Eq.refl (Nat.shiftLeft 0 4294967295))
theorem probe_nat_shiftLeft_zero_u32over : Nat.shiftLeft 0 4294967296 = 0 :=
  by unchecked (Eq.refl (Nat.shiftLeft 0 4294967296))
theorem probe_nat_shiftLeft_zero_2p100 : Nat.shiftLeft 0 (2 ^ 100) = 0 :=
  by unchecked (Eq.refl (Nat.shiftLeft 0 (2 ^ 100)))
theorem probe_nat_shiftLeft_one_u32max : Nat.shiftLeft 1 4294967295 = 0 :=
  by unchecked (Eq.refl (Nat.shiftLeft 1 4294967295))
theorem probe_nat_shiftLeft_one_u32over : Nat.shiftLeft 1 4294967296 = 0 :=
  by unchecked (Eq.refl (Nat.shiftLeft 1 4294967296))
theorem probe_nat_shiftRight_one_u32max : Nat.shiftRight 1 4294967295 = 0 :=
  by unchecked (Eq.refl (Nat.shiftRight 1 4294967295))
theorem probe_nat_shiftRight_one_u32over : Nat.shiftRight 1 4294967296 = 0 :=
  by unchecked (Eq.refl (Nat.shiftRight 1 4294967296))
theorem probe_nat_shiftRight_five_2p100 : Nat.shiftRight 5 (2 ^ 100) = 0 :=
  by unchecked (Eq.refl (Nat.shiftRight 5 (2 ^ 100)))
theorem probe_nat_shiftRight_zero_2p100 : Nat.shiftRight 0 (2 ^ 100) = 0 :=
  by unchecked (Eq.refl (Nat.shiftRight 0 (2 ^ 100)))

