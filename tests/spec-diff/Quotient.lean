import SpecForge
/-! Quotients: `Quot`/`Quotient` constructors, eliminators, soundness and
    definitional reduction on `Quot.mk`. -/
set_option debug.skipKernelTC true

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
theorem good_quot_sound (a b : Nat) (h : r a b) : Quot.mk r a = Quot.mk r b := Quot.sound h
theorem bad_quot_sound (a b : Nat) : Quot.mk r a = Quot.mk r b :=
  by unchecked (Eq.refl (Quot.mk r a))
theorem good_quot_sound_refl : Quot.mk r 3 = Quot.mk r 3 := Quot.sound rfl
theorem bad_quot_mk_neq : Quot.mk r 0 = Quot.mk r 1 := by unchecked (Eq.refl (Quot.mk r 0))
theorem probe_quot_prop_irrel (p q : Quot (fun (_ _ : True) => True)) : p = q := rfl

def eqSetoid : Setoid Nat where
  r := fun a b => a = b
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

theorem good_quotient_lift_mk (f : Nat → Bool) :
    Quotient.lift f (fun a b (h : a = b) => by subst h; rfl) (Quotient.mk eqSetoid 3) = f 3 := rfl
theorem bad_quotient_lift_open (f : Nat → Bool) (q : Quotient eqSetoid) :
    Quotient.lift f (fun a b (h : a = b) => by subst h; rfl) q = f 0 :=
  by unchecked (Eq.refl (f 0))
theorem good_quotient_sound : Quotient.mk eqSetoid 3 = Quotient.mk eqSetoid 3 :=
  Quotient.sound (rfl : (3 : Nat) = 3)
theorem bad_quotient_mk_neq : Quotient.mk eqSetoid 3 = Quotient.mk eqSetoid 4 :=
  by unchecked (Eq.refl (Quotient.mk eqSetoid 3))
