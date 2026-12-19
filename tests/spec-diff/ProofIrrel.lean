import SpecForge
/-!
Proof irrelevance: when a type is a proposition (Lean4Lean: `isProp`,
`isDefEqProofIrrel`), including propositions whose sort is only `Prop`
after level normalization.
-/
set_option debug.skipKernelTC true
universe u v

theorem good_pi_basic (p : Prop) (h₁ h₂ : p) : h₁ = h₂ := rfl
theorem good_pi_stuck_prop (P : Nat → Prop) (h₁ h₂ : P 3) : h₁ = h₂ := rfl
theorem good_pi_forall (f g : ∀ n : Nat, n = n) : f = g := rfl
theorem good_pi_under_binder (p : Prop) (h₀ : p) : (fun (h : p) => h) = fun _ => h₀ := rfl
theorem good_pi_in_data (h₁ h₂ : 0 < 3) : (⟨0, h₁⟩ : Fin 3) = ⟨0, h₂⟩ := rfl
theorem good_pi_subtype (h₁ h₂ : 1 > 0) : (⟨1, h₁⟩ : {n : Nat // n > 0}) = ⟨1, h₂⟩ := rfl
theorem good_pi_heq_reduced (h₁ : 2 + 2 = 4) (h₂ : 4 = 4) : HEq h₁ h₂ := HEq.rfl
theorem good_pi_reducible_prop (h₁ h₂ : (fun _ : Nat => True) 0) : h₁ = h₂ := rfl
theorem bad_pi_sort_param (α : Sort u) (a b : α) : a = b := by unchecked (Eq.refl a)
theorem bad_pi_type (a b : Nat) : a = b := by unchecked (Eq.refl a)
theorem bad_pi_decidable (p : Prop) (d₁ d₂ : Decidable p) : d₁ = d₂ := by unchecked (Eq.refl d₁)
theorem bad_pi_heq_different_props (h₁ : 1 = 1) (h₂ : 2 = 2) : HEq h₁ h₂ := by unchecked (HEq.refl h₁)
theorem bad_pi_data_after_proof (h₁ : 0 < 3) (h₂ : 1 < 3) : (⟨0, h₁⟩ : Fin 3) = ⟨1, h₂⟩ := by
  unchecked (Eq.refl (⟨0, h₁⟩ : Fin 3))
-- Sorts that are `Prop` only after normalizing the level.
theorem probe_pi_imax_zero (α : Sort (imax u 0)) (a b : α) : a = b := by unchecked (Eq.refl a)
theorem probe_pi_max_zero (α : Sort (max 0 0)) (a b : α) : a = b := by unchecked (Eq.refl a)
theorem probe_pi_reducible_sort (α : (fun _ : Nat => Prop) 0) (a b : α) : a = b := by
  unchecked (Eq.refl a)
-- `imax u 1` is never `Prop`.
theorem bad_pi_imax_one (α : Sort (imax u 1)) (a b : α) : a = b := by unchecked (Eq.refl a)
