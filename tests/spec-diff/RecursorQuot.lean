import SpecForge
/-! Recursor iota with majors behind definitions/lets/opaques/axioms, K-like
reduction, extra arguments, partial applications, structure eta of majors, and
quotient reduction (lift/ind/rec). -/
set_option debug.skipKernelTC true
universe u v

def rqNat : Nat := 3
def rqNat2 : Nat := rqNat
opaque rqONat : Nat := 3
axiom rqANat : Nat
def rqBool : Bool := true
opaque rqOBool : Bool := true
def rqList : List Nat := [1, 2, 3]
opaque rqOList : List Nat := [1, 2, 3]
def rqOpt : Option Nat := some 3
opaque rqOOpt : Option Nat := some 3
def rqPair : Nat × Nat := (1, 2)
opaque rqOPair : Nat × Nat := (1, 2)
def rqSigma : (n : Nat) × Fin (n + 1) := ⟨2, ⟨0, Nat.succ_pos 2⟩⟩
opaque rqOSigma : (n : Nat) × Fin (n + 1) := ⟨2, ⟨0, Nat.succ_pos 2⟩⟩
def rqSub : {n : Nat // n > 0} := ⟨3, by decide⟩
opaque rqOSub : {n : Nat // n > 0} := ⟨3, by decide⟩

theorem rqAcc : Acc (fun _ _ : Nat => False) 0 := Acc.intro 0 fun _ h => h.elim
def rqAccDef : Acc (fun _ _ : Nat => False) 0 := Acc.intro 0 fun _ h => h.elim
opaque rqAccOpaque : Acc (fun _ _ : Nat => False) 0 := Acc.intro 0 fun _ h => h.elim
axiom rqAccAxiom : Acc (fun _ _ : Nat => False) 0
theorem rqAnd : True ∧ True := And.intro trivial trivial
def rqAndDef : True ∧ True := And.intro trivial trivial
opaque rqAndOpaque : True ∧ True := And.intro trivial trivial
axiom rqAndAxiom : True ∧ True
theorem rqEq0 : (0 : Nat) = 0 := rfl
def rqEq0Def : (0 : Nat) = 0 := rfl
axiom rqEqAA : (1 : Nat) = 1
axiom rqEq12 : (1 : Nat) = 2
axiom rqTrue : True
axiom rqFalse : False
axiom rqHEq11 : HEq (1 : Nat) 1
axiom rqHEq12 : HEq (1 : Nat) 2

/-! ## Iota on Nat majors -/
theorem good_rq_nat_def : Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 1) rqNat = 3 := by unchecked (Eq.refl 3)
theorem bad_rq_nat_def : Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 1) rqNat = 4 := by unchecked (Eq.refl 3)
theorem good_rq_nat_def2 : Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 1) rqNat2 = 3 := by unchecked (Eq.refl 3)
theorem good_rq_nat_let : (let n := 3; Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 1) n) = 3 := by unchecked (Eq.refl 3)
theorem good_rq_nat_beta : ((fun n : Nat => Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 1) n) 3) = 3 := by unchecked (Eq.refl 3)
theorem bad_rq_nat_opaque : Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 1) rqONat = 3 := by unchecked (Eq.refl 3)
theorem bad_rq_nat_axiom : Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 1) rqANat = 0 := by unchecked (Eq.refl 0)
theorem good_rq_nat_succ_open (n : Nat) : Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 1) (Nat.succ n) = Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 1) n + 1 := by unchecked (Eq.refl (Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 1) n + 1))
theorem good_rq_nat_add1_open (n : Nat) : Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 1) (n + 1) = Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 1) n + 1 := by unchecked (Eq.refl (Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 1) n + 1))
theorem bad_rq_nat_add0_open (n : Nat) : Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 1) (0 + n) = 0 := by unchecked (Eq.refl 0)
theorem good_rq_nat_add0_right (n : Nat) : Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 1) (n + 0) = Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 1) n := by unchecked (Eq.refl (Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 1) n))
theorem good_rq_nat_extra : Nat.rec (motive := fun _ => Nat → Nat) (fun n => n) (fun _ ih n => ih n + 1) 3 5 = 8 := by unchecked (Eq.refl 8)
theorem bad_rq_nat_extra : Nat.rec (motive := fun _ => Nat → Nat) (fun n => n) (fun _ ih n => ih n + 1) 3 5 = 7 := by unchecked (Eq.refl 8)
theorem probe_rq_nat_partial : (Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 1)) = (fun n : Nat => n) := by unchecked (Eq.refl (fun n : Nat => n))
theorem good_rq_nat_cases_def : Nat.casesOn (motive := fun _ => Nat) rqNat 7 (fun k => k) = 2 := by unchecked (Eq.refl 2)
theorem bad_rq_nat_cases_def : Nat.casesOn (motive := fun _ => Nat) rqNat 7 (fun k => k) = 3 := by unchecked (Eq.refl 2)

/-! ## Iota on Bool/List/Option -/
theorem good_rq_bool_def : Bool.rec (motive := fun _ => Nat) 1 2 rqBool = 2 := by unchecked (Eq.refl 2)
theorem bad_rq_bool_def : Bool.rec (motive := fun _ => Nat) 1 2 rqBool = 1 := by unchecked (Eq.refl 2)
theorem bad_rq_bool_opaque : Bool.rec (motive := fun _ => Nat) 1 2 rqOBool = 2 := by unchecked (Eq.refl 2)
theorem good_rq_list_def : List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => ih + 1) rqList = 3 := by unchecked (Eq.refl 3)
theorem bad_rq_list_def : List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => ih + 1) rqList = 2 := by unchecked (Eq.refl 3)
theorem bad_rq_list_opaque : List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => ih + 1) rqOList = 3 := by unchecked (Eq.refl 3)
theorem good_rq_opt_def : Option.rec (motive := fun _ => Nat) 0 (fun n => n) rqOpt = 3 := by unchecked (Eq.refl 3)
theorem bad_rq_opt_def : Option.rec (motive := fun _ => Nat) 0 (fun n => n) rqOpt = 0 := by unchecked (Eq.refl 3)
theorem bad_rq_opt_opaque : Option.rec (motive := fun _ => Nat) 0 (fun n => n) rqOOpt = 3 := by unchecked (Eq.refl 3)
theorem good_rq_prod_def : Prod.rec (motive := fun _ => Nat) (fun a b => a + b) rqPair = 3 := by unchecked (Eq.refl 3)
theorem probe_rq_prod_opaque : Prod.rec (motive := fun _ => Nat) (fun a b => a + b) rqOPair = 3 := by unchecked (Eq.refl 3)
theorem bad_rq_prod_def : Prod.rec (motive := fun _ => Nat) (fun a b => a + b) rqPair = 4 := by unchecked (Eq.refl 3)
theorem good_rq_sigma_def : Sigma.rec (motive := fun _ => Nat) (fun a _ => a) rqSigma = 2 := by unchecked (Eq.refl 2)
theorem probe_rq_sigma_opaque : Sigma.rec (motive := fun _ => Nat) (fun a _ => a) rqOSigma = 2 := by unchecked (Eq.refl 2)
theorem good_rq_sub_def : Subtype.rec (motive := fun _ => Nat) (fun a _ => a) rqSub = 3 := by unchecked (Eq.refl 3)
theorem probe_rq_sub_opaque : Subtype.rec (motive := fun _ => Nat) (fun a _ => a) rqOSub = 3 := by unchecked (Eq.refl 3)
theorem bad_rq_sub_def : Subtype.rec (motive := fun _ => Nat) (fun a _ => a) rqSub = 4 := by unchecked (Eq.refl 3)

/-! ## K-like reduction -/
theorem good_rq_k_true_axiom : True.rec (motive := fun _ => Nat) 7 rqTrue = 7 := by unchecked (Eq.refl 7)
theorem bad_rq_k_true_axiom : True.rec (motive := fun _ => Nat) 7 rqTrue = 8 := by unchecked (Eq.refl 7)
theorem good_rq_k_eq_axiom : Eq.rec (motive := fun _ _ => Nat) 7 rqEqAA = 7 := by unchecked (Eq.refl 7)
theorem bad_rq_k_eq_axiom : Eq.rec (motive := fun _ _ => Nat) 7 rqEqAA = 8 := by unchecked (Eq.refl 7)
theorem good_rq_k_eq_def : Eq.rec (motive := fun _ _ => Nat) 7 rqEq0Def = 7 := by unchecked (Eq.refl 7)
theorem good_rq_k_eq_theorem : Eq.rec (motive := fun _ _ => Nat) 7 rqEq0 = 7 := by unchecked (Eq.refl 7)
theorem bad_rq_k_eq_neq : Eq.rec (motive := fun _ _ => Nat) 7 rqEq12 = 7 := by unchecked (Eq.refl 7)
theorem probe_rq_k_eq_var (a b : Nat) (h : a = b) : Eq.rec (motive := fun _ _ => Nat) 7 h = 7 := by unchecked (Eq.refl 7)
theorem good_rq_k_eq_var_extra (a : Nat) (h : a = a) : Eq.rec (motive := fun _ _ => Nat → Nat) (fun n => n) h 5 = 5 := by unchecked (Eq.refl 5)
theorem good_rq_k_heq_axiom : HEq.rec (motive := fun _ _ => Nat) 3 rqHEq11 = 3 := by unchecked (Eq.refl 3)
theorem bad_rq_k_heq_axiom : HEq.rec (motive := fun _ _ => Nat) 3 rqHEq12 = 3 := by unchecked (Eq.refl 3)
theorem bad_rq_false_rec : False.rec (motive := fun _ => Nat) rqFalse = 0 := by unchecked (Eq.refl 0)

/-! ## Acc and And majors -/
theorem good_rq_acc_theorem : Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 7) rqAcc = 7 := by unchecked (Eq.refl 7)
theorem good_rq_acc_def : Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 7) rqAccDef = 7 := by unchecked (Eq.refl 7)
theorem bad_rq_acc_opaque : Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 7) rqAccOpaque = 7 := by unchecked (Eq.refl 7)
theorem bad_rq_acc_axiom : Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 7) rqAccAxiom = 7 := by unchecked (Eq.refl 7)
theorem good_rq_acc_extra : Acc.rec (motive := fun _ _ => Nat → Nat) (fun _ _ _ n => n + 1) rqAccDef 5 = 6 := by unchecked (Eq.refl 6)
theorem good_rq_acc_let : (let a : Acc (fun _ _ : Nat => False) 0 := Acc.intro 0 (fun _ (h : False) => h.elim); Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 7) a) = 7 := by unchecked (Eq.refl 7)
theorem good_rq_and_def : And.rec (motive := fun _ => Nat) (fun _ _ => 7) rqAndDef = 7 := by unchecked (Eq.refl 7)
theorem good_rq_and_theorem : And.rec (motive := fun _ => Nat) (fun _ _ => 7) rqAnd = 7 := by unchecked (Eq.refl 7)
theorem either_rq_and_opaque : And.rec (motive := fun _ => Nat) (fun _ _ => 7) rqAndOpaque = 7 := by unchecked (Eq.refl 7)
theorem either_rq_and_axiom : And.rec (motive := fun _ => Nat) (fun _ _ => 7) rqAndAxiom = 7 := by unchecked (Eq.refl 7)

/-! ## Quotients -/
def qEq (a b : Nat) : Prop := a = b
def qmk3 : Quot qEq := Quot.mk qEq 3
opaque qOpaque : Quot qEq := Quot.mk qEq 0
axiom qAxiom : Quot qEq

theorem good_rq_quot_lift_mk : Quot.lift (fun n : Nat => n + 1) (fun a b p => by subst p; rfl) (Quot.mk qEq 3) = 4 := by unchecked (Eq.refl 4)
theorem bad_rq_quot_lift_mk : Quot.lift (fun n : Nat => n + 1) (fun a b p => by subst p; rfl) (Quot.mk qEq 3) = 5 := by unchecked (Eq.refl 4)
theorem good_rq_quot_lift_def : Quot.lift (fun n : Nat => n + 1) (fun a b p => by subst p; rfl) qmk3 = 4 := by unchecked (Eq.refl 4)
theorem good_rq_quot_lift_let : Quot.lift (fun n : Nat => n + 1) (fun a b p => by subst p; rfl) (let q := Quot.mk qEq 3; q) = 4 := by unchecked (Eq.refl 4)
theorem good_rq_quot_lift_beta : Quot.lift (fun n : Nat => n + 1) (fun a b p => by subst p; rfl) ((fun n : Nat => Quot.mk qEq n) 3) = 4 := by unchecked (Eq.refl 4)
theorem good_rq_quot_lift_extra : Quot.lift (fun (n m : Nat) => n + m) (fun a b p => by subst p; rfl) (Quot.mk qEq 3) 5 = 8 := by unchecked (Eq.refl 8)
theorem bad_rq_quot_lift_extra : Quot.lift (fun (n m : Nat) => n + m) (fun a b p => by subst p; rfl) (Quot.mk qEq 3) 5 = 7 := by unchecked (Eq.refl 8)
theorem good_rq_quot_lift_pair : Quot.lift (fun n : Nat => (n, n + 1)) (fun a b p => by subst p; rfl) (Quot.mk qEq 3) = (3, 4) := by unchecked (Eq.refl (3, 4))
theorem good_rq_quot_lift_fun : Quot.lift (fun n : Nat => fun m : Nat => n + m) (fun a b p => by subst p; rfl) (Quot.mk qEq 3) = (fun m : Nat => 3 + m) := by unchecked (Eq.refl (fun m : Nat => 3 + m))
theorem bad_rq_quot_lift_opaque : Quot.lift (fun n : Nat => n + 1) (fun a b p => by subst p; rfl) qOpaque = 4 := by unchecked (Eq.refl 4)
theorem bad_rq_quot_lift_axiom : Quot.lift (fun n : Nat => n + 1) (fun a b p => by subst p; rfl) qAxiom = 4 := by unchecked (Eq.refl 4)
theorem good_rq_quot_ind_mk : Quot.ind (β := fun _ => True) (fun _ => trivial) (Quot.mk qEq 3) = trivial := by unchecked (Eq.refl trivial)
theorem good_rq_quot_rec_mk : Quot.rec (motive := fun _ => Nat) (fun _ => 0) (fun a b p => by subst p; rfl) (Quot.mk qEq 3) = 0 := by unchecked (Eq.refl 0)
theorem bad_rq_quot_rec_mk : Quot.rec (motive := fun _ => Nat) (fun _ => 0) (fun a b p => by subst p; rfl) (Quot.mk qEq 3) = 1 := by unchecked (Eq.refl 0)
theorem good_rq_quot_rec_def : Quot.rec (motive := fun _ => Nat) (fun _ => 0) (fun a b p => by subst p; rfl) qmk3 = 0 := by unchecked (Eq.refl 0)
theorem bad_rq_quot_rec_opaque : Quot.rec (motive := fun _ => Nat) (fun _ => 0) (fun a b p => by subst p; rfl) qOpaque = 0 := by unchecked (Eq.refl 0)
theorem good_rq_quot_mk_eq : Quot.mk qEq 3 = Quot.mk qEq 3 := by unchecked (Eq.refl (Quot.mk qEq 3))
theorem bad_rq_quot_mk_neq : Quot.mk qEq 3 = Quot.mk qEq 4 := by unchecked (Eq.refl (Quot.mk qEq 3))
theorem good_rq_quot_sound_eq (h1 h2 : Quot.mk qEq 3 = Quot.mk qEq 3) : h1 = h2 := by unchecked (Eq.refl h1)
