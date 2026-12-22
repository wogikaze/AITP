import SpecForge
/-! Extra conversion cases: K-like reduction with definitionally equal
indices, proof arguments of quotient lifts, Prop-valued inductive families,
and Eq recursor motives. -/
set_option debug.skipKernelTC true
universe u v

inductive PropFam (α : Type) : Nat → Prop
  | mk : PropFam α 0
inductive TypeFam (p : Prop) : Type
  | mk : TypeFam p
structure PropStruct2 : Prop where
  a : True
  b : True

def qEq (a b : Nat) : Prop := a = b
axiom axEqDef : (1 + 0 : Nat) = 1
axiom axEqDef2 : (0 + 1 : Nat) = 1
axiom axHEqDef : HEq (1 + 0 : Nat) 1
axiom axEq12 : (1 : Nat) = 2
theorem thEqDef : (1 + 0 : Nat) = 1 := rfl
def dEqDef : (1 + 0 : Nat) = 1 := rfl
opaque oEqDef : (1 + 0 : Nat) = 1 := rfl
axiom axFun (n : Nat) : Nat
axiom axLiftProof : ∀ a b : Nat, qEq a b → (fun n : Nat => n + 1) a = (fun n : Nat => n + 1) b
axiom axTrue : True

theorem good_more_k_eq_def_axiom : Eq.rec (motive := fun _ _ => Nat) 7 axEqDef = 7 := by unchecked (Eq.refl 7)
theorem good_more_k_eq_def_axiom2 : Eq.rec (motive := fun _ _ => Nat) 7 axEqDef2 = 7 := by unchecked (Eq.refl 7)
theorem bad_more_k_eq_def_axiom : Eq.rec (motive := fun _ _ => Nat) 7 axEqDef = 8 := by unchecked (Eq.refl 7)
theorem good_more_k_eq_def_theorem : Eq.rec (motive := fun _ _ => Nat) 7 thEqDef = 7 := by unchecked (Eq.refl 7)
theorem good_more_k_eq_def_def : Eq.rec (motive := fun _ _ => Nat) 7 dEqDef = 7 := by unchecked (Eq.refl 7)
theorem good_more_k_eq_def_opaque : Eq.rec (motive := fun _ _ => Nat) 7 oEqDef = 7 := by unchecked (Eq.refl 7)
theorem good_more_k_eq_def_var (h : (1 + 0 : Nat) = 1) : Eq.rec (motive := fun _ _ => Nat) 7 h = 7 := by unchecked (Eq.refl 7)
theorem bad_more_k_eq_def_var (h : (1 : Nat) = 2) : Eq.rec (motive := fun _ _ => Nat) 7 h = 7 := by unchecked (Eq.refl 7)
theorem good_more_k_heq_def_axiom : HEq.rec (motive := fun _ _ => Nat) 3 axHEqDef = 3 := by unchecked (Eq.refl 3)
theorem bad_more_k_heq_def_axiom : HEq.rec (motive := fun _ _ => Nat) 3 axHEqDef = 4 := by unchecked (Eq.refl 3)
theorem bad_more_k_eq_ax12 : Eq.rec (motive := fun _ _ => Nat) 7 axEq12 = 7 := by unchecked (Eq.refl 7)
theorem good_more_k_true_axiom : True.rec (motive := fun _ => Nat) 7 axTrue = 7 := by unchecked (Eq.refl 7)
theorem good_more_eq_ndrec : Eq.ndrec (motive := fun _ => Nat) 7 (Eq.refl (1 : Nat)) = 7 := by unchecked (Eq.refl 7)
theorem good_more_eq_mp : (Eq.mp (Eq.refl (1 = 1)) (rfl : 1 = 1) : 1 = 1) = rfl := by unchecked (Eq.refl (rfl : 1 = 1))
theorem good_more_eq_mpr : (Eq.mpr (Eq.refl (1 = 1)) (rfl : 1 = 1) : 1 = 1) = rfl := by unchecked (Eq.refl (rfl : 1 = 1))
theorem good_more_eqrec_motive (a : Nat) (h : a = a) :
    Eq.rec (motive := fun _ _ => Bool) true h = true := by unchecked (Eq.refl true)
theorem bad_more_eqrec_motive_bad (a : Nat) (h : a = a) :
    Eq.rec (motive := fun _ _ => Bool) true h = false := by unchecked (Eq.refl true)

theorem good_more_propfam (α : Type) (n : Nat) (h1 h2 : PropFam α n) : h1 = h2 := by unchecked (Eq.refl h1)
theorem good_more_typefam (p : Prop) (a b : TypeFam p) : a = b := by unchecked (Eq.refl a)
theorem good_more_propstruct (a b : PropStruct2) : a = b := by unchecked (Eq.refl a)
theorem good_more_propstruct_eta (a : PropStruct2) : a = ⟨a.a, a.b⟩ := by unchecked (Eq.refl a)
theorem good_more_propstruct_eta_trivial (a : PropStruct2) : a = ⟨a.a, trivial⟩ := by unchecked (Eq.refl a)

theorem good_more_quot_lift_axproof :
    Quot.lift (fun n : Nat => n + 1) axLiftProof (Quot.mk qEq 3) = 4 := by unchecked (Eq.refl 4)
theorem bad_more_quot_lift_axproof :
    Quot.lift (fun n : Nat => n + 1) axLiftProof (Quot.mk qEq 3) = 5 := by unchecked (Eq.refl 4)
theorem good_more_quot_lift_axfun :
    Quot.lift (fun n : Nat => axFun n) (fun a b p => by subst p; rfl) (Quot.mk qEq 3) = axFun 3 := by unchecked (Eq.refl (axFun 3))
theorem good_more_quot_lift_prop :
    Quot.lift (fun n : Nat => n = n) (fun a b p => by subst p; rfl) (Quot.mk qEq 3) = (3 = 3) := by unchecked (Eq.refl (Quot.lift (fun n : Nat => n = n) (fun a b p => by subst p; rfl) (Quot.mk qEq 3)))
theorem good_more_quot_lift_type :
    Quot.lift (fun n : Nat => Fin n) (fun a b p => by subst p; rfl) (Quot.mk qEq 3) = Fin 3 := by unchecked (Eq.refl (Quot.lift (fun n : Nat => Fin n) (fun a b p => by subst p; rfl) (Quot.mk qEq 3)))
theorem good_more_quot_lift_beta_fun :
    Quot.lift (fun n : Nat => n * 2) (fun a b p => by subst p; rfl) ((fun n : Nat => Quot.mk qEq (n + 1)) 2) = 6 := by unchecked (Eq.refl 6)
theorem good_more_quot_lift_def_fun :
    Quot.lift (fun n : Nat => n * 2) (fun a b p => by subst p; rfl) (let q : Quot qEq := Quot.mk qEq 2; q) = 4 := by unchecked (Eq.refl 4)
