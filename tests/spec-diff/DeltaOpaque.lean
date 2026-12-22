import SpecForge
/-! Delta: definitions, abbrev, irreducible, opaque, axioms, theorems
(unfolding in major premises), universe-instantiated definitions. -/
set_option debug.skipKernelTC true
universe u v

def dA : Nat := 3
def dChain1 : Nat := 3
def dChain2 : Nat := dChain1
def dChain3 : Nat := dChain2
def dFun (n : Nat) : Nat := n + 1
def dAlias : Nat := dA
abbrev abA : Nat := 3
@[irreducible] def irA : Nat := 3
opaque oA : Nat := 5
opaque oB : Bool := true
axiom axA : Nat
axiom axB : Bool
axiom axEq : (1 : Nat) = 2
axiom axAnd : True ∧ True
opaque oAnd : True ∧ True := And.intro trivial trivial
def dAnd : True ∧ True := And.intro trivial trivial

theorem good_delta_def : dA = 3 := by unchecked (Eq.refl dA)
theorem bad_delta_def : dA = 4 := by unchecked (Eq.refl dA)
theorem good_delta_chain : dChain3 = 3 := by unchecked (Eq.refl dChain3)
theorem bad_delta_chain : dChain3 = 2 := by unchecked (Eq.refl dChain3)
theorem good_delta_chain_mid : dChain3 = dChain1 := by unchecked (Eq.refl dChain3)
theorem good_delta_alias : dAlias = 3 := by unchecked (Eq.refl dAlias)
theorem good_delta_fun : dFun 2 = 3 := by unchecked (Eq.refl (dFun 2))
theorem good_delta_fun_eq : dFun = (fun n : Nat => n + 1) := by unchecked (Eq.refl dFun)
theorem bad_delta_fun_eq : dFun = (fun n : Nat => 1 + n) := by unchecked (Eq.refl dFun)
theorem good_delta_abbrev : abA = 3 := by unchecked (Eq.refl abA)
theorem bad_delta_abbrev : abA = 4 := by unchecked (Eq.refl abA)
theorem good_delta_irreducible : irA = 3 := by unchecked (Eq.refl irA)
theorem bad_delta_irreducible : irA = 4 := by unchecked (Eq.refl irA)
theorem good_delta_opaque_self : oA = oA := by unchecked (Eq.refl oA)
theorem bad_delta_opaque : oA = 5 := by unchecked (Eq.refl oA)
theorem bad_delta_opaque_bool : oB = true := by unchecked (Eq.refl oB)
theorem good_delta_opaque_alias : (let x := oA; x) = oA := by unchecked (Eq.refl oA)
theorem bad_delta_opaque_alias : (let x := oA; x) = 5 := by unchecked (Eq.refl oA)
theorem good_delta_axiom_self : axA = axA := by unchecked (Eq.refl axA)
theorem bad_delta_axiom : axA = 0 := by unchecked (Eq.refl axA)
theorem bad_delta_axiom_bool : axB = true := by unchecked (Eq.refl axB)

theorem dTrue : True := trivial
theorem dTrueChain : True := dTrue
theorem dAndT : True ∧ True := And.intro trivial trivial
theorem dAndChain : True ∧ True := dAndT
theorem dAndLet : True ∧ True := let h := And.intro trivial trivial; h
theorem dOrL : True ∨ False := Or.inl trivial
theorem dOrR : False ∨ True := Or.inr trivial
theorem dEx : ∃ n : Nat, n = 0 := ⟨0, rfl⟩
theorem dEq0 : (0 : Nat) = 0 := rfl

theorem good_delta_theorem_and : And.rec (motive := fun _ => Nat) (fun _ _ => 7) dAndT = 7 := by unchecked (Eq.refl 7)
theorem bad_delta_theorem_and : And.rec (motive := fun _ => Nat) (fun _ _ => 7) dAndT = 8 := by unchecked (Eq.refl 7)
theorem good_delta_theorem_and_chain : And.rec (motive := fun _ => Nat) (fun _ _ => 7) dAndChain = 7 := by unchecked (Eq.refl 7)
theorem good_delta_theorem_and_let : And.rec (motive := fun _ => Nat) (fun _ _ => 7) dAndLet = 7 := by unchecked (Eq.refl 7)
theorem good_delta_theorem_eq : Eq.rec (motive := fun _ _ => Nat) 7 dEq0 = 7 := by unchecked (Eq.refl 7)
theorem good_delta_def_and : And.rec (motive := fun _ => Nat) (fun _ _ => 7) dAnd = 7 := by unchecked (Eq.refl 7)
theorem bad_delta_def_and : And.rec (motive := fun _ => Nat) (fun _ _ => 7) dAnd = 8 := by unchecked (Eq.refl 7)
theorem either_delta_axiom_and : And.rec (motive := fun _ => Nat) (fun _ _ => 7) axAnd = 7 := by unchecked (Eq.refl 7)
theorem either_delta_opaque_and : And.rec (motive := fun _ => Nat) (fun _ _ => 7) oAnd = 7 := by unchecked (Eq.refl 7)
theorem bad_delta_axiom_eq : Eq.rec (motive := fun _ _ => Nat) 7 axEq = 7 := by unchecked (Eq.refl 7)
theorem good_delta_let_and : (let h := And.intro trivial trivial; And.rec (motive := fun _ => Nat) (fun _ _ => 7) h) = 7 := by unchecked (Eq.refl 7)
theorem good_delta_beta_and : And.rec (motive := fun _ => Nat) (fun _ _ => 7) (And.intro trivial trivial) = 7 := by unchecked (Eq.refl 7)
theorem good_delta_true_rec : True.rec (motive := fun _ => Nat) 7 dTrue = 7 := by unchecked (Eq.refl 7)
theorem good_delta_true_rec_chain : True.rec (motive := fun _ => Nat) 7 dTrueChain = 7 := by unchecked (Eq.refl 7)

def UnivDef : Type 1 := Sort 1
def UnivDef2 : Type := Sort 0
def idDef (α : Sort u) (a : α) : α := a
def constDef (α : Sort u) (a : α) (β : Sort u) (b : β) : α := a
def typeDef : Type := Nat
def sortDef : Type 1 := Type

theorem good_delta_univ0 : UnivDef2 = Prop := by unchecked (Eq.refl UnivDef2)
theorem bad_delta_univ0 : UnivDef2 = Int := by unchecked (Eq.refl UnivDef2)
theorem good_delta_univ1 : UnivDef = Type := by unchecked (Eq.refl UnivDef)
theorem bad_delta_univ1 : UnivDef = (Prop → Type) := by unchecked (Eq.refl UnivDef)
theorem good_delta_univ_inst : idDef.{1} Nat 3 = 3 := by unchecked (Eq.refl (idDef.{1} Nat 3))
theorem bad_delta_univ_inst : idDef.{1} Nat 3 = 4 := by unchecked (Eq.refl (idDef.{1} Nat 3))
theorem good_delta_univ_inst_prop : idDef.{0} True trivial = trivial := by unchecked (Eq.refl (idDef.{0} True trivial))
theorem good_delta_const_univ : constDef.{1} Nat 3 Int 4 = 3 := by unchecked (Eq.refl (constDef.{1} Nat 3 Int 4))
theorem good_delta_univ_poly : idDef.{u} = (fun (α : Sort u) (a : α) => a) := by unchecked (Eq.refl (idDef.{u}))
theorem good_delta_univ_poly2 : @idDef.{u} = @idDef.{u} := by unchecked (Eq.refl @idDef.{u})
theorem good_delta_type_def : typeDef = Nat := by unchecked (Eq.refl typeDef)
theorem bad_delta_type_def : typeDef = Int := by unchecked (Eq.refl typeDef)
theorem good_delta_sort_def : sortDef = Type := by unchecked (Eq.refl sortDef)
theorem bad_delta_sort_def : sortDef = (Prop → Type) := by unchecked (Eq.refl sortDef)
theorem good_delta_univ_imax : (UnivDef2 → UnivDef2) = (Prop → Prop) := by unchecked (Eq.refl (UnivDef2 → UnivDef2))

mutual
def evenD : Nat → Bool
  | 0 => true
  | n + 1 => oddD n
def oddD : Nat → Bool
  | 0 => false
  | n + 1 => evenD n
end

theorem good_delta_mutual_even : evenD 4 = true := by unchecked (Eq.refl (evenD 4))
theorem good_delta_mutual_odd : oddD 4 = false := by unchecked (Eq.refl (oddD 4))
theorem bad_delta_mutual_even : evenD 4 = false := by unchecked (Eq.refl (evenD 4))
theorem good_delta_mutual_even3 : evenD 3 = false := by unchecked (Eq.refl (evenD 3))

def factD : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factD n
theorem good_delta_fact : factD 4 = 24 := by unchecked (Eq.refl (factD 4))
theorem bad_delta_fact : factD 4 = 23 := by unchecked (Eq.refl (factD 4))
theorem good_delta_fact5 : factD 5 = 120 := by unchecked (Eq.refl (factD 5))

def fibD : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fibD n + fibD (n + 1)
theorem good_delta_fib : fibD 10 = 55 := by unchecked (Eq.refl (fibD 10))
theorem bad_delta_fib : fibD 10 = 54 := by unchecked (Eq.refl (fibD 10))
