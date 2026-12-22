import SpecForge
/-! Definition aliases declared before the inductive, so replay order is safe. -/
set_option debug.skipKernelTC true
universe u

def CtorTy (α : Type) := Nat → α
inductive probe_ctor_alias
  | mk : Nat → probe_ctor_alias
#forge_type probe_ctor_alias.mk : CtorTy probe_ctor_alias

def RecTy (α : Type) (c : α) :=
  {motive : α → Sort u} → motive c → (t : α) → motive t
inductive probe_rec_alias
  | mk : probe_rec_alias
#forge_type probe_rec_alias.rec.{u} : RecTy.{u} probe_rec_alias probe_rec_alias.mk

def RuleAlias (α : Type) (c : α) :=
  fun (motive : α → Sort u) (minor : motive c) => minor
inductive probe_rule_alias2
  | mk : probe_rule_alias2
#forge_rule probe_rule_alias2.rec 0 := RuleAlias.{u} probe_rule_alias2 probe_rule_alias2.mk

inductive probe_rule_beta2
  | mk : probe_rule_beta2
#forge_rule probe_rule_beta2.rec 0 :=
  (fun (f : (motive : probe_rule_beta2 → Sort u) → motive probe_rule_beta2.mk → motive probe_rule_beta2.mk) => f)
    (fun (motive : probe_rule_beta2 → Sort u) (minor : motive probe_rule_beta2.mk) => minor)

def CtorTyId (β : Type) := β
inductive probe_ctor_alias_param (α : Type)
  | mk : α → probe_ctor_alias_param α
#forge_type probe_ctor_alias_param.mk : (α : Type) → CtorTyId α → probe_ctor_alias_param α

inductive probe_rec_alias_param (α : Type)
  | mk : probe_rec_alias_param α
#forge_type probe_rec_alias_param.rec.{u} :
  (α : Type) → RecTy.{u} (probe_rec_alias_param α) (@probe_rec_alias_param.mk α)
