import SpecForge
/-! Eta for functions and structures: opaque/axiom heads, parameters, dependent
fields, classes, proof fields, universes. -/
set_option debug.skipKernelTC true
universe u v

opaque etaOpaqueFun : Nat → Nat
axiom etaAxiomFun : Nat → Nat
opaque etaOpaquePair : Nat × Bool
axiom etaAxiomPair : Nat × Bool
axiom etaOpaqueSigma : (n : Nat) × Fin (n + 1)
axiom etaOpaqueSub : {n : Nat // n > 0}

/-! ## Function eta -/
theorem good_eta_fun_poly {α : Sort u} (f : α → α) : (fun x => f x) = f := by unchecked (Eq.refl f)
theorem good_eta_fun_dep2 (f : (n : Nat) → (m : Fin n) → Nat) : (fun n m => f n m) = f := by unchecked (Eq.refl f)
theorem good_eta_fun_partial2 (f : Nat → Nat → Nat) : (fun x => f x 1) = (fun x => f x 1) := by unchecked (Eq.refl (fun x : Nat => f x 1))
theorem bad_eta_fun_partial2 (f : Nat → Nat → Nat) : (fun x => f x 1) = (fun x => f x 2) := by unchecked (Eq.refl (fun x : Nat => f x 1))
theorem good_eta_fun_under_lam : (fun g : Nat → Nat => (fun x => g x)) = (fun g : Nat → Nat => g) := by unchecked (Eq.refl (fun g : Nat → Nat => g))
theorem good_eta_fun_opaque : (fun x => etaOpaqueFun x) = etaOpaqueFun := by unchecked (Eq.refl etaOpaqueFun)
theorem bad_eta_fun_opaque : (fun x => etaOpaqueFun x) = (fun x => etaOpaqueFun 0) := by unchecked (Eq.refl (fun x : Nat => etaOpaqueFun x))
theorem good_eta_fun_axiom : (fun x => etaAxiomFun x) = etaAxiomFun := by unchecked (Eq.refl etaAxiomFun)
theorem good_eta_fun_prop : (f : True → True) → (fun h => f h) = f := by
  intro f; unchecked (Eq.refl f)
theorem good_eta_fun_unit (f : Nat → Unit) : (fun x => f x) = f := by unchecked (Eq.refl f)
theorem good_eta_fun_multi_under :
    (fun (f : Nat → Nat → Nat) => (fun x y => f x y)) = (fun f => f) := by unchecked (Eq.refl (fun (f : Nat → Nat → Nat) => f))
theorem good_eta_fun_eta_eta (f : Nat → Nat → Nat) :
    (fun x => fun y => f x y) = f := by unchecked (Eq.refl f)

/-! ## Structure eta -/
theorem good_eta_struct_prod_opaque : etaOpaquePair = (etaOpaquePair.1, etaOpaquePair.2) := by unchecked (Eq.refl etaOpaquePair)
theorem good_eta_struct_prod_axiom : etaAxiomPair = (etaAxiomPair.1, etaAxiomPair.2) := by unchecked (Eq.refl etaAxiomPair)
theorem good_eta_struct_sigma_opaque : etaOpaqueSigma = ⟨etaOpaqueSigma.1, etaOpaqueSigma.2⟩ := by unchecked (Eq.refl etaOpaqueSigma)
theorem good_eta_struct_sub_opaque : etaOpaqueSub = ⟨etaOpaqueSub.1, etaOpaqueSub.2⟩ := by unchecked (Eq.refl etaOpaqueSub)
theorem good_eta_struct_prod_symm (p : Nat × Bool) : (p.1, p.2) = p := by unchecked (Eq.refl p)
theorem good_eta_struct_prod_under : (fun (p : Nat × Bool) => p) = (fun p => (p.1, p.2)) := by unchecked (Eq.refl (fun (p : Nat × Bool) => p))
theorem bad_eta_struct_prod_under : (fun (p : Nat × Bool) => p) = (fun p : Nat × Bool => (p.1, false)) := by unchecked (Eq.refl (fun (p : Nat × Bool) => p))

structure EtaPair (α : Type) where
  fst : α
  snd : Nat
theorem good_eta_struct_param (p : EtaPair Nat) : p = ⟨p.fst, p.snd⟩ := by unchecked (Eq.refl p)
theorem bad_eta_struct_param (p : EtaPair Nat) : p = ⟨p.fst, p.snd + 1⟩ := by unchecked (Eq.refl p)
theorem good_eta_struct_param_poly {α : Type} (p : EtaPair α) : p = ⟨p.fst, p.snd⟩ := by unchecked (Eq.refl p)

structure EtaDep (n : Nat) where
  fin : Fin (n + 1)
  tag : Nat
theorem good_eta_struct_dep (n : Nat) (p : EtaDep n) : p = ⟨p.fin, p.tag⟩ := by unchecked (Eq.refl p)
theorem bad_eta_struct_dep (n : Nat) (p : EtaDep n) : p = ⟨p.fin, p.tag + 1⟩ := by unchecked (Eq.refl p)

structure EtaProofField where
  a : Nat
  h : True
theorem good_eta_struct_proof_field (p : EtaProofField) : p = ⟨p.a, p.h⟩ := by unchecked (Eq.refl p)
theorem good_eta_struct_proof_field_other (p : EtaProofField) : p = ⟨p.a, trivial⟩ := by unchecked (Eq.refl p)
theorem bad_eta_struct_proof_field (p : EtaProofField) : p = ⟨p.a + 1, p.h⟩ := by unchecked (Eq.refl p)

structure EtaFunField where
  f : Nat → Nat
  n : Nat
theorem good_eta_struct_fun_field (p : EtaFunField) : p = ⟨p.f, p.n⟩ := by unchecked (Eq.refl p)
theorem good_eta_struct_fun_field_eta (p : EtaFunField) : p = ⟨fun x => p.f x, p.n⟩ := by unchecked (Eq.refl p)
theorem bad_eta_struct_fun_field (p : EtaFunField) : p = ⟨fun x => p.f x + 1, p.n⟩ := by unchecked (Eq.refl p)

structure EtaUnitField where
  u : Unit
  n : Nat
theorem good_eta_struct_unit_field (p : EtaUnitField) : p = ⟨p.u, p.n⟩ := by unchecked (Eq.refl p)
theorem good_eta_struct_unit_field_other (p : EtaUnitField) : p = ⟨(), p.n⟩ := by unchecked (Eq.refl p)

class EtaClass (α : Type) where
  val : α
  tag : Nat
instance : EtaClass Nat := ⟨0, 1⟩
theorem good_eta_struct_class (x : EtaClass Nat) : x = ⟨x.val, x.tag⟩ := by unchecked (Eq.refl x)
theorem good_eta_struct_class_inst : (inferInstance : EtaClass Nat) = ⟨0, 1⟩ := by unchecked (Eq.refl (inferInstance : EtaClass Nat))

structure EtaPropStruct : Prop where
  a : True
  b : True
theorem good_eta_prop_struct (p q : EtaPropStruct) : p = q := by unchecked (Eq.refl p)
theorem good_eta_prop_struct_eta (p : EtaPropStruct) : p = ⟨p.a, p.b⟩ := by unchecked (Eq.refl p)

structure EtaNested where
  p : Nat × Nat
  n : Nat
theorem good_eta_struct_nested_field (x : EtaNested) : x = ⟨x.p, x.n⟩ := by unchecked (Eq.refl x)
theorem good_eta_struct_nested_prod (x : (Nat × Nat) × Nat) : x = ((x.1.1, x.1.2), x.2) := by unchecked (Eq.refl x)

def etaFst (p : Nat × Nat) : Nat := p.1
theorem good_eta_struct_proj_wrapper (p : Nat × Nat) : p = (etaFst p, p.2) := by unchecked (Eq.refl p)
theorem good_eta_struct_proj_wrapper_lam : (fun (p : Nat × Nat) => (etaFst p, p.2)) = (fun p => p) := by unchecked (Eq.refl (fun (p : Nat × Nat) => p))
theorem good_eta_struct_let : (let p := (1, 2); p) = ((1, 2) : Nat × Nat) := by unchecked (Eq.refl (1, 2))
theorem good_eta_struct_partial_ctor (p : EtaPair Nat) : p = EtaPair.mk p.fst p.snd := by unchecked (Eq.refl p)
theorem good_eta_struct_proj_of_eta (p : Nat × Bool) : (p.1, p.2).1 = p.1 := by unchecked (Eq.refl p.1)
theorem bad_eta_struct_proj_of_eta (p : Nat × Nat) : (p.1, p.2).1 = p.1 + 1 := by unchecked (Eq.refl p.1)
theorem good_eta_struct_prop_sigma (p : (n : Nat) × PLift True) : p = ⟨p.1, p.2⟩ := by unchecked (Eq.refl p)
theorem good_eta_struct_sigma_symm (p : (n : Nat) × Fin (n + 1)) : ⟨p.1, p.2⟩ = p := by unchecked (Eq.refl p)
theorem good_eta_struct_subtype_symm (p : {n : Nat // n > 0}) : ⟨p.1, p.2⟩ = p := by unchecked (Eq.refl p)
theorem good_eta_struct_subtype_other_proof (p : {n : Nat // n > 0}) (h : p.1 > 0) : p = ⟨p.1, h⟩ := by unchecked (Eq.refl p)
