import SpecForge
/-! Proof irrelevance: sorts normalized to Prop, definitions, structures,
quotients, choice, Decidable instances, let-bound propositions. -/
set_option debug.skipKernelTC true
universe u v

def pirPropDef : Prop := True
def pirSort.{w} : Type w := Sort w

theorem good_pir_basic (p : Prop) (h1 h2 : p) : h1 = h2 := by unchecked (Eq.refl h1)
theorem bad_pir_basic (p : Prop) (h1 h2 : p) : h1 = h1 := by unchecked (Eq.refl h1)
theorem good_pir_sort_imax_u (α : Sort (imax u 0)) (a b : α) : a = b := by unchecked (Eq.refl a)
theorem good_pir_sort_max00 (α : Sort (max 0 0)) (a b : α) : a = b := by unchecked (Eq.refl a)
theorem good_pir_sort_imax10 (α : Sort (imax 1 0)) (a b : α) : a = b := by unchecked (Eq.refl a)
theorem bad_pir_sort_imax01 (α : Sort (imax 0 1)) (a b : α) : a = b := by unchecked (Eq.refl a)
theorem bad_pir_sort_succ0 (α : Sort (0 + 1)) (a b : α) : a = b := by unchecked (Eq.refl a)
theorem good_pir_sort_def (α : pirSort.{0}) (a b : α) : a = b := by unchecked (Eq.refl a)
theorem bad_pir_sort_def_bad (α : pirSort.{1}) (a b : α) : a = b := by unchecked (Eq.refl a)
theorem good_pir_prop_def (h1 h2 : pirPropDef) : h1 = h2 := by unchecked (Eq.refl h1)
theorem good_pir_let_prop (h1 h2 : let P := True; P) : h1 = h2 := by unchecked (Eq.refl h1)
theorem good_pir_let_type (p : Prop) (h1 h2 : let q := p; q) : h1 = h2 := by unchecked (Eq.refl h1)
theorem good_pir_let_value (p : Prop) (h1 h2 : p) : (let x := h1; x) = h2 := by unchecked (Eq.refl h1)
theorem good_pir_or (h1 h2 : 1 = 1 ∨ 2 = 2) : h1 = h2 := by unchecked (Eq.refl h1)
theorem good_pir_or_ctors (h : 1 = 1) : (Or.inl h : 1 = 1 ∨ 2 = 2) = (Or.inr (rfl : 2 = 2) : 1 = 1 ∨ 2 = 2) := by unchecked (Eq.refl (Or.inl h : 1 = 1 ∨ 2 = 2))
theorem good_pir_and (h1 h2 : 1 = 1 ∧ 2 = 2) : h1 = h2 := by unchecked (Eq.refl h1)
theorem good_pir_and_left (h1 h2 : 1 = 1 ∧ 2 = 2) : And.left h1 = And.left h2 := by unchecked (Eq.refl (And.left h1))
theorem good_pir_exists (h1 h2 : ∃ n : Nat, n = n) : h1 = h2 := by unchecked (Eq.refl h1)
theorem good_pir_false (h1 h2 : False) : h1 = h2 := by unchecked (Eq.refl h1)
theorem good_pir_nonempty (h1 h2 : Nonempty Nat) : h1 = h2 := by unchecked (Eq.refl h1)
theorem good_pir_heq_same (h1 h2 : 1 = 1) : HEq h1 h2 := by unchecked (HEq.refl h1)
theorem bad_pir_heq_diff (h1 : 1 = 1) (h2 : 2 = 2) : HEq h1 h2 := by unchecked (HEq.refl h1)
theorem good_pir_fun_arg (f : (1 = 1) → Nat) (h1 h2 : 1 = 1) : f h1 = f h2 := by unchecked (Eq.refl (f h1))
theorem good_pir_under_binder (p : Prop) (h : p) : (fun (x : p) => x) = (fun _ => h) := by unchecked (Eq.refl (fun _ : p => h))
theorem bad_pir_under_binder (p : Prop) (h : p) : (fun (x : p) => x) = (fun _ : p => h) := by
  have : (fun (x : p) => x) = (fun _ : p => h) := by unchecked (Eq.refl (fun (x : p) => x))
  exact this
theorem good_pir_struct_field (h1 h2 : 0 < 1) : (⟨0, h1⟩ : Fin 1) = ⟨0, h2⟩ := by unchecked (Eq.refl (⟨0, h1⟩ : Fin 1))
theorem good_pir_sigma_prop (p : Prop) (h1 h2 : p) :
    (⟨0, h1⟩ : PSigma (fun _ : Nat => p)) = ⟨0, h2⟩ := by unchecked (Eq.refl (⟨0, h1⟩ : PSigma (fun _ : Nat => p)))
theorem good_pir_classical_choice (h1 h2 : Nonempty Nat) : Classical.choice h1 = Classical.choice h2 := by unchecked (Eq.refl (Classical.choice h1))
theorem good_pir_quot_sound (r : Nat → Nat → Prop) (h1 h2 : r 0 1) :
    @Quot.sound Nat r 0 1 h1 = @Quot.sound Nat r 0 1 h2 := by unchecked (Eq.refl (@Quot.sound Nat r 0 1 h1))
theorem good_pir_decidable_true : (inferInstance : Decidable True) = isTrue trivial := by unchecked (Eq.refl (inferInstance : Decidable True))
theorem good_pir_decidable_false : (inferInstance : Decidable False) = isFalse id := by unchecked (Eq.refl (inferInstance : Decidable False))
theorem bad_pir_decidable (p : Prop) (d1 d2 : Decidable p) : d1 = d2 := by unchecked (Eq.refl d1)
theorem bad_pir_prop_arrow (p : Prop) (a b : p → Nat) : a = b := by unchecked (Eq.refl a)
theorem good_pir_pi_codomain (p : Prop) (h : p) : (Nat → p) = (Nat → p) := by unchecked (Eq.refl (Nat → p))
theorem good_pir_pi_domain (p q : Prop) : ((h : p) → q) = (p → q) := by unchecked (Eq.refl (p → q))
theorem good_pir_imax_zero_inst (α : Sort (imax u v)) (h : v = 0) : True := trivial
-- Theorem values as proofs of a proposition whose lhs reduces.
theorem pirThm : 1 = 1 := rfl
theorem pirThm2 : 1 + 0 = 1 := rfl
theorem pirThmChain : 1 = 1 := pirThm
theorem good_pir_eq_rec_theorem : (Eq.rec (motive := fun _ _ => Nat) 7 pirThm : Nat) = 7 := by unchecked (Eq.refl 7)
theorem good_pir_eq_rec_theorem2 : (Eq.rec (motive := fun _ _ => Nat) 7 pirThm2 : Nat) = 7 := by unchecked (Eq.refl 7)
theorem bad_pir_eq_rec_theorem : (Eq.rec (motive := fun _ _ => Nat) 7 pirThm : Nat) = 8 := by unchecked (Eq.refl 7)
theorem good_pir_eq_rec_chain : (Eq.rec (motive := fun _ _ => Nat) 7 pirThmChain : Nat) = 7 := by unchecked (Eq.refl 7)
theorem pirTrue : True := trivial
theorem pirTrueChain : True := pirTrue
theorem good_pir_true_rec_theorem : True.rec (motive := fun _ => Nat) 7 pirTrueChain = 7 := by unchecked (Eq.refl 7)
