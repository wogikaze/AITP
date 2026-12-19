import SpecForge
/-!
Projections and quotients (Lean4Lean: `inferProj`, `reduceProj`,
`quotReduceRec`): projections of constructors, literals and values behind
definitions; `Quot.lift`/`Quot.ind` on `Quot.mk`, also behind definitions
and with extra arguments.
-/
set_option debug.skipKernelTC true

/-! ## Projections -/
theorem good_proj_fn_vs_proj (p : Nat × Bool) : Prod.fst p = p.1 := rfl
theorem good_proj_of_ctor (a : Nat) (b : Bool) : (Prod.mk a b).2 = b := rfl
def pairDef : Nat × Nat := (3, 4)
theorem good_proj_behind_def : pairDef.2 = 4 := rfl
theorem bad_proj_behind_def : pairDef.2 = 3 := by unchecked (Eq.refl 3)
theorem good_proj_dependent (p : (n : Nat) × Fin (n + 1)) :
    (⟨p.1, p.2⟩ : (n : Nat) × Fin (n + 1)).2 = p.2 := rfl
theorem good_proj_prop_field (a b : Prop) (h : a ∧ b) : h.2 = h.2 := rfl
theorem good_proj_nested : ((1, 2), 3).1.2 = 2 := rfl
theorem bad_proj_nested : ((1, 2), 3).1.2 = 1 := by unchecked (Eq.refl 1)
theorem good_proj_under_binder :
    (fun n : Nat => (n, n + 1).2) = fun n => n + 1 := rfl
structure Big where
  a : Nat
  b : Nat → Nat
  c : Bool
theorem good_proj_fn_field : ({ a := 1, b := (· + 2), c := true } : Big).b 3 = 5 := rfl
theorem bad_proj_wrong_field : ({ a := 1, b := (· + 2), c := true } : Big).a = 3 := by
  unchecked (Eq.refl 3)

/-! ## Quotients -/
def r (a b : Nat) : Prop := a % 2 = b % 2
theorem good_quot_lift_mk (f : Nat → Bool) (h : ∀ a b, r a b → f a = f b) :
    Quot.lift f h (Quot.mk r 3) = f 3 := rfl
theorem bad_quot_lift_open (f : Nat → Bool) (h : ∀ a b, r a b → f a = f b) (q : Quot r) :
    Quot.lift f h q = f 0 := by unchecked (Eq.refl (f 0))
def q3 : Quot r := Quot.mk r 3
theorem good_quot_lift_behind_def (f : Nat → Bool) (h : ∀ a b, r a b → f a = f b) :
    Quot.lift f h q3 = f 3 := rfl
theorem good_quot_lift_extra_arg (f : Nat → Nat → Nat) (h : ∀ a b, r a b → f a = f b) :
    Quot.lift f h (Quot.mk r 3) 5 = f 3 5 := rfl
theorem bad_quot_lift_other_rep (f : Nat → Bool) (h : ∀ a b, r a b → f a = f b) :
    Quot.lift f h (Quot.mk r 3) = f 5 := by unchecked (Eq.refl (f 5))
theorem good_quot_ind (β : Quot r → Prop) (mk : ∀ a, β (Quot.mk r a)) :
    Quot.ind mk (Quot.mk r 2) = mk 2 := rfl
theorem good_quot_lift_eta (f : Nat → Bool) (h : ∀ a b, r a b → f a = f b) :
    (fun a => Quot.lift f h (Quot.mk r a)) = f := rfl
