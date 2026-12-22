import SpecForge
/-! Projections: constructors, definitions, lets, beta, recursors, opaque and
axiom sources, nested/class/subtype/sigma/recursive structures. -/
set_option debug.skipKernelTC true
universe u v

structure PJ where
  a : Nat
  h : True
structure PDep (n : Nat) where
  fin : Fin (n + 1)
  tag : Nat
structure PRec where
  val : Nat
  next : Option PRec
structure PFun where
  f : Nat → Nat
  n : Nat
class PClass (α : Type) where
  val : α
  tag : Nat
instance : PClass Nat := ⟨0, 1⟩

opaque pjOpaque : Nat × Nat := (1, 2)
axiom pjAxiom : Nat × Nat
opaque pjOpaqueNested : (Nat × Nat) × Nat := ((1, 2), 3)
def pjDef : Nat × Nat := (1, 2)
def pjDefAlias : Nat × Nat := pjOpaque
def pjRec (n : Nat) : Nat × Nat := (n, n + 1)
def pjFunStruct : PFun := ⟨fun x : Nat => x + 1, 7⟩
def pjClassInst : PClass Nat := inferInstance

theorem good_proj_ctor_fst : (1, 2).1 = 1 := by unchecked (Eq.refl 1)
theorem bad_proj_ctor_fst : (1, 2).1 = 2 := by unchecked (Eq.refl 1)
theorem good_proj_ctor_snd : (1, 2).2 = 2 := by unchecked (Eq.refl 2)
theorem bad_proj_ctor_snd : (1, 2).2 = 1 := by unchecked (Eq.refl 2)
theorem good_proj_def : pjDef.1 = 1 := by unchecked (Eq.refl pjDef.1)
theorem bad_proj_def : pjDef.1 = 2 := by unchecked (Eq.refl pjDef.1)
theorem good_proj_def_snd : pjDef.2 = 2 := by unchecked (Eq.refl pjDef.2)
theorem good_proj_let : (let p := (1, 2); p.1) = 1 := by unchecked (Eq.refl 1)
theorem bad_proj_let : (let p := (1, 2); p.1) = 2 := by unchecked (Eq.refl 1)
theorem good_proj_beta : ((fun p : Nat × Nat => p) (1, 2)).1 = 1 := by unchecked (Eq.refl 1)
theorem good_proj_if : (if true then (1, 2) else (3, 4)).1 = 1 := by unchecked (Eq.refl 1)
theorem bad_proj_if : (if true then (1, 2) else (3, 4)).1 = 3 := by unchecked (Eq.refl 1)
theorem good_proj_opaque_self : pjOpaque.1 = pjOpaque.1 := by unchecked (Eq.refl pjOpaque.1)
theorem bad_proj_opaque : pjOpaque.1 = 1 := by unchecked (Eq.refl pjOpaque.1)
theorem good_proj_opaque_nested_self : pjOpaqueNested.1.2 = pjOpaqueNested.1.2 := by unchecked (Eq.refl pjOpaqueNested.1.2)
theorem bad_proj_opaque_nested : pjOpaqueNested.1.2 = 2 := by unchecked (Eq.refl pjOpaqueNested.1.2)
theorem good_proj_opaque_alias_self : pjDefAlias.1 = pjDefAlias.1 := by unchecked (Eq.refl pjDefAlias.1)
theorem bad_proj_opaque_alias : pjDefAlias.1 = 1 := by unchecked (Eq.refl pjDefAlias.1)
theorem good_proj_axiom_self : pjAxiom.2 = pjAxiom.2 := by unchecked (Eq.refl pjAxiom.2)
theorem bad_proj_axiom : pjAxiom.2 = 2 := by unchecked (Eq.refl pjAxiom.2)
theorem good_proj_rec : (pjRec 3).2 = 4 := by unchecked (Eq.refl (pjRec 3).2)
theorem bad_proj_rec : (pjRec 3).2 = 3 := by unchecked (Eq.refl (pjRec 3).2)
theorem good_proj_rec_fst : (pjRec 3).1 = 3 := by unchecked (Eq.refl (pjRec 3).1)
theorem good_proj_nested : ((1, 2), 3).1.2 = 2 := by unchecked (Eq.refl ((1, 2), 3).1.2)
theorem bad_proj_nested : ((1, 2), 3).1.2 = 1 := by unchecked (Eq.refl ((1, 2), 3).1.2)
theorem good_proj_under_binder : (fun p : Nat × Nat => p.1) = Prod.fst := by unchecked (Eq.refl (fun p : Nat × Nat => p.1))
theorem bad_proj_under_binder : (fun p : Nat × Nat => p.1) = Prod.snd := by unchecked (Eq.refl (fun p : Nat × Nat => p.1))
theorem good_proj_class : (inferInstance : PClass Nat).val = 0 := by unchecked (Eq.refl (inferInstance : PClass Nat).val)
theorem bad_proj_class : (inferInstance : PClass Nat).val = 1 := by unchecked (Eq.refl (inferInstance : PClass Nat).val)
theorem good_proj_class_def : pjClassInst.tag = 1 := by unchecked (Eq.refl pjClassInst.tag)
theorem good_proj_subtype : (⟨3, by decide⟩ : {n : Nat // n > 0}).1 = 3 := by unchecked (Eq.refl (⟨3, by decide⟩ : {n : Nat // n > 0}).1)
theorem bad_proj_subtype : (⟨3, by decide⟩ : {n : Nat // n > 0}).1 = 4 := by unchecked (Eq.refl (⟨3, by decide⟩ : {n : Nat // n > 0}).1)
theorem good_proj_subtype_prop (h : 3 > 0) : (⟨3, h⟩ : {n : Nat // n > 0}).2 = h := by unchecked (Eq.refl (⟨3, h⟩ : {n : Nat // n > 0}).2)
theorem good_proj_sigma : (⟨3, (⟨0, Nat.succ_pos 3⟩ : Fin 4)⟩ : (n : Nat) × Fin (n + 1)).1 = 3 := by unchecked (Eq.refl (⟨3, (⟨0, Nat.succ_pos 3⟩ : Fin 4)⟩ : (n : Nat) × Fin (n + 1)).1)
theorem bad_proj_sigma : (⟨3, (⟨0, Nat.succ_pos 3⟩ : Fin 4)⟩ : (n : Nat) × Fin (n + 1)).1 = 4 := by unchecked (Eq.refl (⟨3, (⟨0, Nat.succ_pos 3⟩ : Fin 4)⟩ : (n : Nat) × Fin (n + 1)).1)
theorem good_proj_dep_struct : (⟨(⟨0, Nat.succ_pos 2⟩ : Fin 3), 5⟩ : PDep 2).tag = 5 := by unchecked (Eq.refl (⟨(⟨0, Nat.succ_pos 2⟩ : Fin 3), 5⟩ : PDep 2).tag)
theorem bad_proj_dep_struct : (⟨(⟨0, Nat.succ_pos 2⟩ : Fin 3), 5⟩ : PDep 2).tag = 4 := by unchecked (Eq.refl (⟨(⟨0, Nat.succ_pos 2⟩ : Fin 3), 5⟩ : PDep 2).tag)
theorem good_proj_proof_field : (⟨4, trivial⟩ : PJ).a = 4 := by unchecked (Eq.refl (⟨4, trivial⟩ : PJ).a)
theorem bad_proj_proof_field : (⟨4, trivial⟩ : PJ).a = 5 := by unchecked (Eq.refl (⟨4, trivial⟩ : PJ).a)
theorem good_proj_proof_field_proof : (⟨4, trivial⟩ : PJ).h = trivial := by unchecked (Eq.refl (⟨4, trivial⟩ : PJ).h)
theorem good_proj_fun_field : pjFunStruct.f 2 = 3 := by unchecked (Eq.refl (pjFunStruct.f 2))
theorem bad_proj_fun_field : pjFunStruct.f 2 = 4 := by unchecked (Eq.refl (pjFunStruct.f 2))
theorem good_proj_fun_field_eta : pjFunStruct.f = (fun x : Nat => x + 1) := by unchecked (Eq.refl pjFunStruct.f)
theorem good_proj_ctor_param : (@Prod.mk Nat Bool 1 true).1 = 1 := by unchecked (Eq.refl (@Prod.mk Nat Bool 1 true).1)
theorem bad_proj_ctor_param : (@Prod.mk Nat Bool 1 true).1 = 2 := by unchecked (Eq.refl (@Prod.mk Nat Bool 1 true).1)
theorem good_proj_fun_prod : ((((fun x : Nat => x + 1), 2) : (Nat → Nat) × Nat).1 3) = 4 := by unchecked (Eq.refl ((((fun x : Nat => x + 1), 2) : (Nat → Nat) × Nat).1 3))
theorem good_proj_rec_fst0 : (Nat.rec (motive := fun _ => Nat × Nat) (1, 2) (fun _ _ => (3, 4)) 0).2 = 2 := by unchecked (Eq.refl (Nat.rec (motive := fun _ => Nat × Nat) (1, 2) (fun _ _ => (3, 4)) 0).2)
theorem good_proj_rec_fst3 : (Nat.rec (motive := fun _ => Nat × Nat) (1, 2) (fun _ _ => (3, 4)) 3).1 = 3 := by unchecked (Eq.refl (Nat.rec (motive := fun _ => Nat × Nat) (1, 2) (fun _ _ => (3, 4)) 3).1)
theorem bad_proj_rec_fst3 : (Nat.rec (motive := fun _ => Nat × Nat) (1, 2) (fun _ _ => (3, 4)) 3).1 = 1 := by unchecked (Eq.refl (Nat.rec (motive := fun _ => Nat × Nat) (1, 2) (fun _ _ => (3, 4)) 3).1)
theorem good_proj_casesOn : (Nat.casesOn (motive := fun _ => Nat × Nat) 0 (1, 2) (fun _ => (3, 4))).1 = 1 := by unchecked (Eq.refl (Nat.casesOn (motive := fun _ => Nat × Nat) 0 (1, 2) (fun _ => (3, 4))).1)
theorem good_proj_casesOn5 : (Nat.casesOn (motive := fun _ => Nat × Nat) 5 (1, 2) (fun _ => (3, 4))).2 = 4 := by unchecked (Eq.refl (Nat.casesOn (motive := fun _ => Nat × Nat) 5 (1, 2) (fun _ => (3, 4))).2)
theorem good_proj_eta : (p : Nat × Nat) → (p.1, p.2).1 = p.1 := by
  intro p; unchecked (Eq.refl (p.1, p.2).1)
theorem good_proj_struct_eta : (p : Nat × Nat) → (p.1, p.2).2 = p.2 := by
  intro p; unchecked (Eq.refl (p.1, p.2).2)
theorem good_proj_let_proj : (let p : Nat × Nat := (1, 2); p.2) = 2 := by unchecked (Eq.refl 2)
theorem good_proj_of_eta_let : (let p := (1, 2); (p.1, p.2).1) = 1 := by unchecked (Eq.refl 1)
theorem good_proj_rec_struct : (⟨1, none⟩ : PRec).val = 1 := by unchecked (Eq.refl (⟨1, none⟩ : PRec).val)
theorem good_proj_rec_struct_next : (⟨1, none⟩ : PRec).next = none := by unchecked (Eq.refl (⟨1, none⟩ : PRec).next)
theorem probe_proj_rec_struct_eta (p : PRec) : p = ⟨p.val, p.next⟩ := by unchecked (Eq.refl p)
theorem good_proj_let_fun : (let f := fun x : Nat => x; f) 3 = 3 := by unchecked (Eq.refl 3)
