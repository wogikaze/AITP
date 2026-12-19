import SpecForge
/-!
Eta: functions, structures (both directions, nested, dependent, under
binders) and unit-like types. Lean4Lean: `tryEtaExpansion`,
`tryEtaStruct`, `isDefEqUnitLike` in `Lean4Lean/TypeChecker.lean`.
-/
set_option debug.skipKernelTC true
universe u v

/-! ## Function eta -/
theorem good_fun_eta (f : Nat → Nat) : (fun x => f x) = f := rfl
theorem good_fun_eta_dep (f : (n : Nat) → Fin (n + 1)) : (fun x => f x) = f := rfl
theorem good_fun_eta_two (f : Nat → Nat → Nat) : (fun x y => f x y) = f := rfl
theorem good_fun_eta_partial (f : Nat → Nat → Nat) : (fun y => f 1 y) = f 1 := rfl
theorem good_fun_eta_ctor : (fun (b : Bool) => Prod.mk 1 b) = Prod.mk 1 := rfl
theorem bad_fun_eta_swapped (f : Nat → Nat → Nat) : (fun x y => f y x) = f := by unchecked (Eq.refl f)
theorem bad_fun_eta_capture (f : Nat → Nat → Nat) (z : Nat) : (fun x => f x x) = f z := by
  unchecked (Eq.refl (f z))
-- Eta must not change the binder domain.
theorem bad_fun_eta_domain (f : Nat → Nat) :
    @Eq (Nat → Nat) (fun (x : Nat) => f x) (fun (_ : Nat) => f 0) := by unchecked (Eq.refl f)

/-! ## Structure eta -/
theorem good_struct_eta_prod (p : Nat × Bool) : p = (p.1, p.2) := rfl
theorem good_struct_eta_prod_symm (p : Nat × Bool) : (p.1, p.2) = p := rfl
theorem good_struct_eta_nested (p : (Nat × Nat) × Bool) : p = ((p.1.1, p.1.2), p.2) := rfl
theorem good_struct_eta_sigma (p : (n : Nat) × Fin (n + 1)) : p = ⟨p.1, p.2⟩ := rfl
theorem good_struct_eta_subtype (p : {n : Nat // n > 0}) : p = ⟨p.1, p.2⟩ := rfl
theorem good_struct_eta_subtype_other_proof (p : {n : Nat // n > 0}) (h : p.1 > 0) :
    p = ⟨p.1, h⟩ := rfl
theorem good_struct_eta_under_binder :
    (fun p : Nat × Bool => p) = (fun p => (p.1, p.2)) := rfl
theorem good_struct_eta_fun_field (s : (Nat → Nat) × Nat) : s = (fun x => s.1 x, s.2) := rfl
theorem bad_struct_eta_swapped (p : Nat × Nat) : p = (p.2, p.1) := by unchecked (Eq.refl p)
theorem bad_struct_eta_wrong_field (p : Nat × Nat) : p = (p.1, p.1) := by unchecked (Eq.refl p)
theorem bad_struct_eta_other_struct (p q : Nat × Nat) : p = (p.1, q.2) := by unchecked (Eq.refl p)
-- Not structures: no eta.
theorem bad_struct_eta_bool (b : Bool) : b = Bool.rec false true b := by unchecked (Eq.refl b)
theorem bad_struct_eta_list (l : List Nat) : l = List.rec [] (fun a l _ => a :: l) l := by
  unchecked (Eq.refl l)
set_option inductive.autoPromoteIndices false in
inductive IBox : Nat → Type
  | mk (n : Nat) (x : Bool) : IBox n
noncomputable def IBox.x {n} (b : IBox n) : Bool := IBox.rec (motive := fun _ _ => Bool) (fun _ x => x) b
theorem bad_struct_eta_indexed (b : IBox 0) : b = IBox.mk 0 b.x := by unchecked (Eq.refl b)
-- Recursive structure-like types are not structures for eta.
inductive RS
  | mk : (Nat → RS) → RS
noncomputable def RS.f (r : RS) : Nat → RS := RS.rec (motive := fun _ => Nat → RS) (fun f _ => f) r
theorem bad_struct_eta_recursive (r : RS) : r = RS.mk r.f := by unchecked (Eq.refl r)
inductive NS
  | mk : List NS → NS
noncomputable def NS.xs (r : NS) : List NS :=
  NS.rec (motive_1 := fun _ => List NS) (motive_2 := fun _ => Unit) (fun xs _ => xs) () (fun _ _ _ _ => ()) r
theorem bad_struct_eta_nested (r : NS) : r = NS.mk r.xs := by unchecked (Eq.refl r)

/-! ## Unit-like types -/
theorem good_unit_like_unit (a b : Unit) : a = b := rfl
theorem good_unit_like_punit (a b : PUnit.{u}) : a = b := rfl
structure Empty' where
theorem good_unit_like_struct (a b : Empty') : a = b := rfl
structure WithParam (α : Type) where
theorem good_unit_like_param (a b : WithParam Nat) : a = b := rfl
theorem good_unit_like_under_binder :
    (fun (_ : Nat) (a : Unit) => a) = (fun _ _ => ()) := rfl
-- A type-directed conversion (McTT's NbE) would identify these; Lean's
-- kernel only looks for unit-like types at the head, not under Pi or Prod.
theorem probe_unit_like_fn (f g : Nat → Unit) : f = g := by unchecked (Eq.refl f)
theorem probe_unit_like_struct_of_units (a b : Unit × PUnit.{1}) : a = b := by unchecked (Eq.refl a)
structure ProofField' : Type where
  p : True
theorem probe_unit_like_proof_field (a b : ProofField') : a = b := by unchecked (Eq.refl a)
theorem probe_unit_like_nested (a b : (Bool → Unit) × PLift True) : a = b := by unchecked (Eq.refl a)
theorem probe_unit_like_sigma (a b : (_ : Unit) × (Nat → PUnit.{1})) : a = b := by unchecked (Eq.refl a)
theorem bad_unit_like_fn_bool (f g : Unit → Bool) : f = g := by unchecked (Eq.refl f)
theorem bad_unit_like_sigma_nat (a b : (_ : Unit) × Nat) : a = b := by unchecked (Eq.refl a)
theorem bad_unit_like_bool (a b : Bool) : a = b := by unchecked (Eq.refl a)
theorem bad_unit_like_one_field (a b : Fin 1) : a = b := by unchecked (Eq.refl a)
inductive Two'
  | a | b
theorem bad_unit_like_two_ctors (x y : Two') : x = y := by unchecked (Eq.refl x)
set_option inductive.autoPromoteIndices false in
inductive IUnit : Nat → Type
  | mk : IUnit 0
theorem bad_unit_like_indexed (x y : IUnit 0) : x = y := by unchecked (Eq.refl x)
inductive UR
  | mk : UR → UR
theorem bad_unit_like_recursive (x y : UR) : x = y := by unchecked (Eq.refl x)
