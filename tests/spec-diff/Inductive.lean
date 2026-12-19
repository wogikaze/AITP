import SpecForge
/-!
Inductive declarations forged past the elaborator (Lean4Lean:
`Lean4Lean/Inductive/Add.lean`: universe checks of fields, positivity,
`elimOnlyAtUniverseZero`). Each `bad_` inductive is its own export, so the
whole block must be rejected.
-/
set_option debug.skipKernelTC true
universe u v

/-! ## Universe of constructor fields -/
inductive bad_ind_field_too_big.{w} : Type (w + 1)
  | mk : Type w → bad_ind_field_too_big
#forge_type bad_ind_field_too_big : Type w
inductive bad_ind_field_max.{w} : Sort (max 1 (w + 1))
  | mk : Sort w → bad_ind_field_max
#forge_type bad_ind_field_max : Sort (max 1 w)
inductive good_ind_field_max.{w} : Sort (max 1 (w + 1))
  | mk : Sort w → good_ind_field_max
inductive good_ind_prop_any_field : Prop
  | mk : Type 3 → good_ind_prop_any_field
-- A field of sort `imax (w+1) v`: fits `max (w+1) v`, not `max 1 v`.
inductive good_ind_field_imax.{w, x} (β : Sort x) : Sort (max 1 (w + 1) x)
  | mk : (Sort w → β) → good_ind_field_imax β
inductive bad_ind_field_imax.{w, x} (β : Sort x) : Sort (max 1 (w + 1) x)
  | mk : (Sort w → β) → bad_ind_field_imax β
#forge_type bad_ind_field_imax : Sort x → Sort (max 1 x)
inductive probe_ind_field_imax_geq.{w, x} (β : Sort x) : Sort (max 1 (w + 1) x)
  | mk : (Sort w → β) → probe_ind_field_imax_geq β
#forge_type probe_ind_field_imax_geq : Sort x → Sort (max 1 (imax (w + 1) x))
-- A parameter's universe does not constrain the inductive.
inductive good_ind_param_big (α : Type 5) : Type
  | mk : good_ind_param_big α

/-! ## Positivity -/
axiom Ph : Type
inductive bad_ind_negative
  | mk : Ph → bad_ind_negative
#forge_replace bad_ind_negative.mk bad_ind_negative.rec : Ph => bad_ind_negative → Nat
inductive bad_ind_non_strict
  | mk : Ph → bad_ind_non_strict
#forge_replace bad_ind_non_strict.mk bad_ind_non_strict.rec : Ph => (bad_ind_non_strict → Nat) → Nat
inductive bad_ind_negative_dep
  | mk : Ph → bad_ind_negative_dep
#forge_replace bad_ind_negative_dep.mk bad_ind_negative_dep.rec :
  Ph => (n : Nat) → Fin n → bad_ind_negative_dep → Bool
def Arrow (α β : Type) : Type := α → β
inductive bad_ind_negative_delta
  | mk : Ph → bad_ind_negative_delta
#forge_replace bad_ind_negative_delta.mk bad_ind_negative_delta.rec :
  Ph => Arrow bad_ind_negative_delta Nat
inductive good_ind_positive_fn
  | mk : (Nat → good_ind_positive_fn) → good_ind_positive_fn
inductive good_ind_positive_dep_fn
  | mk : ((n : Nat) → Fin n → good_ind_positive_dep_fn) → good_ind_positive_dep_fn

/-! ## Large elimination (`elimOnlyAtUniverseZero`)

The field `b` must be one of the indices of the constructor's result, as an
argument of the type, not merely occur in one. -/
def g (_ : Bool) : Unit := ()
set_option inductive.autoPromoteIndices false in
inductive Box4 : Unit → Prop
  | mk (b : Bool) : Box4 (g b)
#forge_type Box4.rec.{w} : {motive : (a : Unit) → Box4 a → Sort w} →
  ((b : Bool) → motive (g b) (Box4.mk b)) → {a : Unit} → (t : Box4 a) → motive a t
#forge_rule Box4.rec 0 := fun (motive : (a : Unit) → Box4 a → Sort w)
  (mk : (b : Bool) → motive (g b) (Box4.mk b)) (b : Bool) => mk b
noncomputable def read4 (h : Box4 ()) : Bool := Box4.rec (motive := fun _ _ => Bool) (fun b => b) h
theorem bad_large_elim_occurs_not_index : False :=
  have h₁ : read4 (Box4.mk true) = true := rfl
  have h₂ : read4 (Box4.mk false) = false := rfl
  have e : Box4.mk true = Box4.mk false := rfl
  Bool.noConfusion (h₁.symm.trans ((congrArg read4 e).trans h₂))
-- `id b` is also not `b`, although nothing goes wrong here.
set_option inductive.autoPromoteIndices false in
inductive BoxId : Bool → Prop
  | mk (b : Bool) : BoxId (id b)
#forge_type BoxId.rec.{w} : {motive : (a : Bool) → BoxId a → Sort w} →
  ((b : Bool) → motive (id b) (BoxId.mk b)) → {a : Bool} → (t : BoxId a) → motive a t
#forge_rule BoxId.rec 0 := fun (motive : (a : Bool) → BoxId a → Sort w)
  (mk : (b : Bool) → motive (id b) (BoxId.mk b)) (b : Bool) => mk b
noncomputable def bad_large_elim_id_index (h : BoxId true) : Bool :=
  BoxId.rec (motive := fun _ _ => Bool) (fun b => b) h
-- A `Prop` field does not need to be an index; a `Type` field in `Prop` that is
-- an index does.
inductive good_large_elim_prop_fields : Prop
  | mk : True → (1 = 1) → good_large_elim_prop_fields
noncomputable def good_large_elim_prop_fields_use (h : good_large_elim_prop_fields) : Nat :=
  good_large_elim_prop_fields.rec (motive := fun _ => Nat) (fun _ _ => 3) h
set_option inductive.autoPromoteIndices false in
inductive BoxIx : Nat → Prop
  | mk (n : Nat) : BoxIx n
noncomputable def good_large_elim_index_field (h : BoxIx 3) : Nat :=
  BoxIx.rec (motive := fun _ _ => Nat) (fun n => n) h
