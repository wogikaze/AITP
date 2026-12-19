import SpecForge
/-!
Literals and the kernel's `Nat` extensions (Lean4Lean: `reduceNat`,
`Nat.fromExpr?`, `toCtorIfLit`, `strLitToConstructor`), with the
edge values of the operations (division by zero, truncated subtraction, …).
-/
set_option debug.skipKernelTC true

theorem good_nat_sub_trunc : Nat.sub 3 5 = 0 := rfl
theorem bad_nat_sub_trunc : Nat.sub 3 5 = 1 := by unchecked (Eq.refl 1)
theorem good_nat_div_zero : Nat.div 7 0 = 0 := rfl
theorem bad_nat_div_zero : Nat.div 7 0 = 7 := by unchecked (Eq.refl 7)
theorem good_nat_mod_zero : Nat.mod 7 0 = 7 := rfl
theorem bad_nat_mod_zero : Nat.mod 7 0 = 0 := by unchecked (Eq.refl 0)
theorem good_nat_gcd_zero : Nat.gcd 0 0 = 0 := rfl
theorem good_nat_gcd_zero_left : Nat.gcd 0 12 = 12 := rfl
theorem bad_nat_gcd_zero : Nat.gcd 0 0 = 1 := by unchecked (Eq.refl 1)
theorem good_nat_log2_zero : Nat.log2 0 = 0 := rfl
theorem good_nat_log2_big : Nat.log2 (2 ^ 200) = 200 := by decide
theorem bad_nat_log2_big : Nat.log2 (2 ^ 200) = 199 := by unchecked (Eq.refl 199)
theorem good_nat_pow_zero_zero : Nat.pow 0 0 = 1 := rfl
theorem bad_nat_pow_zero_zero : Nat.pow 0 0 = 0 := by unchecked (Eq.refl 0)
theorem good_nat_pow_big : 2 ^ 128 = 340282366920938463463374607431768211456 := rfl
theorem bad_nat_pow_big : 2 ^ 128 = 340282366920938463463374607431768211457 := by
  unchecked (Eq.refl 340282366920938463463374607431768211457)
theorem good_nat_shiftLeft_big : Nat.shiftLeft 1 100 = 2 ^ 100 := rfl
theorem good_nat_shiftRight_big : Nat.shiftRight (2 ^ 100) 100 = 1 := rfl
theorem good_nat_shiftRight_past : Nat.shiftRight 5 1000 = 0 := rfl
theorem good_nat_land : Nat.land (2 ^ 70 + 5) (2 ^ 70 + 3) = 2 ^ 70 + 1 := rfl
theorem good_nat_lor : Nat.lor (2 ^ 70) 1 = 2 ^ 70 + 1 := rfl
theorem good_nat_xor_self : Nat.xor (2 ^ 70 + 9) (2 ^ 70 + 9) = 0 := rfl
theorem bad_nat_xor : Nat.xor (2 ^ 70) 1 = 2 ^ 70 := by unchecked (Eq.refl (2 ^ 70))
theorem good_nat_beq : Nat.beq (2 ^ 64) (2 ^ 64) = true := rfl
theorem bad_nat_beq : Nat.beq (2 ^ 64) (2 ^ 64 + 1) = true := by unchecked (Eq.refl true)
theorem good_nat_ble : Nat.ble (2 ^ 64) (2 ^ 64) = true := rfl
theorem bad_nat_ble : Nat.ble (2 ^ 64 + 1) (2 ^ 64) = true := by unchecked (Eq.refl true)
theorem good_nat_mod_big : (2 ^ 128 + 7) % (2 ^ 64) = 7 := rfl
theorem good_nat_div_big : (2 ^ 128) / (2 ^ 64) = 2 ^ 64 := rfl
theorem bad_nat_div_big : (2 ^ 128) / (2 ^ 64) = 2 ^ 63 := by unchecked (Eq.refl (2 ^ 63))
-- Literals against constructors, and open terms.
theorem good_nat_lit_succ : (5 : Nat) = Nat.succ 4 := rfl
theorem good_nat_lit_zero : (0 : Nat) = Nat.zero := rfl
theorem good_nat_big_lit_succ : (2 ^ 64 : Nat) = Nat.succ 18446744073709551615 := rfl
theorem bad_nat_lit_succ : (5 : Nat) = Nat.succ 5 := by unchecked (Eq.refl 5)
theorem good_nat_add_zero_open (n : Nat) : n + 0 = n := rfl
theorem good_nat_add_succ_open (n : Nat) : n + 1 = Nat.succ n := rfl
theorem good_nat_add_lit_open (n : Nat) : n + 3 = Nat.succ (Nat.succ (Nat.succ n)) := rfl
theorem bad_nat_zero_add_open (n : Nat) : 0 + n = n := by unchecked (Eq.refl n)
theorem bad_nat_mul_one_open (n : Nat) : n * 1 = n := by unchecked (Eq.refl n)
theorem good_nat_sub_open_lit (n : Nat) : (n + 5) - 2 = n + 3 := rfl
theorem bad_nat_sub_open (n : Nat) : n - n = 0 := by unchecked (Eq.refl 0)
-- Strings and characters. The reference CLIs replay a declaration after the
-- constants it mentions, in hash order otherwise; the kernel's expansion of a
-- literal into `String.ofList [Char.ofNat …]` is not a mention, so they can
-- get stuck on a literal although the export declares both constants before
-- it. `good_str_append` mentions them to be replayed in time.
theorem good_char_lit : 'a'.toNat = 97 := rfl
theorem good_str_lit_eq : "αβ" = "αβ" := rfl
theorem bad_str_lit_neq : "ab" = "ba" := by unchecked (Eq.refl "ab")
theorem bad_str_lit_utf8 : "é" = "e" := by unchecked (Eq.refl "e")
theorem good_str_append :
    (Char.ofNat 97 = 'a' ∧ String.ofList [] = "") ∧ "a" ++ "bc" = "abc" := by decide
theorem bad_str_append : "a" ++ "bc" = "abd" := by unchecked (Eq.refl "abd")
theorem good_str_empty : "".length = 0 := by decide
