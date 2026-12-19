import SpecForge
/-!
Recursors: iota reduction (also on literals and nested/mutual families),
K-like reduction, and structure eta of the major premise.
Lean4Lean: `Lean4Lean/Inductive/Reduce.lean` (`inductiveReduceRec`,
`toCtorWhenK`, `toCtorWhenStructure`).
-/
set_option debug.skipKernelTC true
universe u

/-! ## Iota on literals -/
theorem good_nat_rec_lit :
    Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 2) 5 = 10 := rfl
theorem good_nat_rec_lit_zero :
    Nat.rec (motive := fun _ => Bool) true (fun _ _ => false) 0 = true := rfl
theorem good_nat_rec_big_lit :
    Nat.rec (motive := fun _ => Bool) true (fun _ _ => false) 100000000000000000000 = false := rfl
theorem bad_nat_rec_lit :
    Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 2) 5 = 11 := by unchecked (Eq.refl 11)
theorem bad_nat_rec_big_lit :
    Nat.rec (motive := fun _ => Bool) true (fun _ _ => false) 100000000000000000000 = true := by
  unchecked (Eq.refl true)
-- `Nat.casesOn` of an open successor
theorem good_nat_cases_succ (n : Nat) :
    Nat.casesOn (motive := fun _ => Nat) (n + 1) 7 (fun k => k) = n := rfl
theorem bad_nat_cases_open (n : Nat) :
    Nat.casesOn (motive := fun _ => Nat) n 7 (fun k => k + 1) = n := by unchecked (Eq.refl n)

/-! ## K-like reduction -/
theorem good_k_eq_var {α : Sort u} (a : α) (h : a = a) (m : Nat) :
    (Eq.rec (motive := fun _ _ => Nat) m h : Nat) = m := rfl
theorem good_k_heq (a : Nat) (h : HEq a a) :
    (HEq.rec (motive := fun _ _ => Nat) 3 h : Nat) = 3 := rfl
theorem good_k_true (h : True) : True.rec (motive := fun _ => Nat) 3 h = 3 := rfl
theorem bad_k_heq_type (a : Nat) (b : Int) (h : HEq a b) :
    (HEq.rec (motive := fun _ _ => Nat) 3 h : Nat) = 3 := by unchecked (Eq.refl 3)

inductive Eq3 {α : Type} (a : α) : α → α → Prop
  | refl : Eq3 a a a
theorem good_k_eq3 (a : Nat) (h : Eq3 a a a) :
    Eq3.rec (motive := fun _ _ _ => Nat) 7 h = 7 := rfl
theorem bad_k_eq3_second (a b : Nat) (h : Eq3 a a b) :
    Eq3.rec (motive := fun _ _ _ => Nat) 7 h = 7 := by unchecked (Eq.refl 7)
theorem bad_k_eq3_first (a b : Nat) (h : Eq3 a b a) :
    Eq3.rec (motive := fun _ _ _ => Nat) 7 h = 7 := by unchecked (Eq.refl 7)

-- One field, so not K-like even though it is a proposition. Structure eta
-- of the major makes it reduce: the official kernel does not do that for
-- propositions, AITP does for those that eliminate into every sort, as the
-- arena allows (corner-cases/eta-struct-major-and, lean4#15371).
inductive PK : Prop
  | mk : True → PK
theorem either_not_k_field (h : PK) : PK.rec (motive := fun _ => Nat) (fun _ => 5) h = 5 := by
  unchecked (Eq.refl 5)
-- Two constructors without fields: not K-like either.
inductive Two : Prop
  | a | b
theorem good_k_like_or_irrelevant (h : Two) :
    Two.rec (motive := fun _ => True) trivial trivial h = trivial := rfl

/-! ## Structure eta of the major premise -/
theorem good_struct_major_prod (p : Nat × Bool) :
    Prod.rec (motive := fun _ => Nat) (fun a _ => a) p = p.1 := rfl
theorem good_struct_major_sigma (p : (n : Nat) × Fin (n + 1)) :
    Sigma.rec (motive := fun _ => Nat) (fun a _ => a) p = p.1 := rfl
theorem either_struct_major_and (a b : Prop) (h : a ∧ b) :
    And.rec (motive := fun _ => Nat) (fun _ _ => 5) h = 5 := by unchecked (Eq.refl 5)
structure PS : Prop where
  x : True
  y : True
theorem either_struct_major_prop_struct (h : PS) :
    PS.rec (motive := fun _ => Nat) (fun _ _ => 5) h = 5 := by unchecked (Eq.refl 5)
-- `Exists` eliminates only into `Prop`: no projections, so no eta.
theorem good_exists_major (p : Nat → Prop) (h : ∃ n, p n) :
    Exists.rec (motive := fun _ => True) (fun _ _ => trivial) h = trivial := rfl
-- Indexed families are not structure-like.
set_option inductive.autoPromoteIndices false in
inductive IVec : Nat → Type
  | mk (n : Nat) : IVec n
theorem bad_struct_major_indexed (n : Nat) (v : IVec n) :
    IVec.rec (motive := fun _ _ => Nat) (fun k => k) v = n := by unchecked (Eq.refl n)
-- Recursive (nested) single-constructor types are not structure-like.
inductive NRose
  | mk : List NRose → NRose
theorem bad_struct_major_nested (t : NRose) :
    NRose.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat)
      (fun _ _ => 1) 0 (fun _ _ _ _ => 0) t = 1 := by unchecked (Eq.refl 1)

/-! ## Nested and mutual families -/
inductive Tree (α : Type)
  | node : α → List (Tree α) → Tree α
noncomputable def Tree.size {α} : Tree α → Nat :=
  Tree.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat)
    (fun _ _ ih => ih + 1) 0 (fun _ _ ih₁ ih₂ => ih₁ + ih₂)
theorem good_nested_iota :
    Tree.size (Tree.node 0 [Tree.node 1 [], Tree.node 2 [Tree.node 3 []]]) = 4 := rfl
theorem bad_nested_iota :
    Tree.size (Tree.node 0 [Tree.node 1 [], Tree.node 2 [Tree.node 3 []]]) = 3 := by
  unchecked (Eq.refl 3)

inductive Deep
  | mk : Array (Option (Deep × Nat)) → Deep
theorem good_nested_deep_struct : (Deep.mk #[none]) = Deep.mk #[none] := rfl

mutual
inductive Ev : Nat → Prop
  | zero : Ev 0
  | succ : Od n → Ev (n + 1)
inductive Od : Nat → Prop
  | succ : Ev n → Od (n + 1)
end
mutual
inductive MA
  | leaf : MA
  | node : MB → MA
inductive MB
  | wrap : List MA → MB
end
noncomputable def MA.count : MA → Nat :=
  MA.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat) (motive_3 := fun _ => Nat)
    1 (fun _ ih => ih) (fun _ ih => ih + 1) 0 (fun _ _ ih₁ ih₂ => ih₁ + ih₂)
theorem good_mutual_nested_iota :
    MA.count (.node (.wrap [.leaf, .node (.wrap [.leaf])])) = 4 := rfl
theorem bad_mutual_nested_iota :
    MA.count (.node (.wrap [.leaf, .node (.wrap [.leaf])])) = 3 := by unchecked (Eq.refl 3)
theorem good_mutual_prop (h : Ev 2) : Ev 2 := h

-- Reflexive (function-typed recursive field).
inductive W (α : Type) (β : α → Type)
  | sup (a : α) (f : β a → W α β) : W α β
theorem good_reflexive_iota_shape (a : Nat) (f : Unit → W Nat (fun _ => Unit)) :
    W.rec (motive := fun _ => Nat) (fun _ _ ih => ih () + 1) (W.sup a f)
      = W.rec (motive := fun _ => Nat) (fun _ _ ih => ih () + 1) (f ()) + 1 := rfl
