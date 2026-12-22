import SpecForge
/-! Definition aliases in inductive declarations. AITP compares inductive
shapes syntactically; the official kernel may unfold definitions. -/
set_option debug.skipKernelTC true
universe u

inductive probe_ctor_type_alias
  | mk : Nat → probe_ctor_type_alias
def CtorTy := Nat → probe_ctor_type_alias
#forge_type probe_ctor_type_alias.mk : CtorTy

inductive probe_ctor_type_beta
  | mk : Nat → probe_ctor_type_beta
#forge_type probe_ctor_type_beta.mk : (fun α => Nat → α) probe_ctor_type_beta

inductive probe_rec_type_alias
  | mk : probe_rec_type_alias
def RecTy :=
  {motive : probe_rec_type_alias → Sort u} →
  motive probe_rec_type_alias.mk →
  (t : probe_rec_type_alias) → motive t
#forge_type probe_rec_type_alias.rec.{u} : RecTy.{u}

inductive bad_ind_type_alias : Nat → Type
  | mk (n : Nat) : bad_ind_type_alias n
def IndTy := Nat → Type
#forge_type bad_ind_type_alias : IndTy

inductive probe_rule_alias
  | mk : probe_rule_alias
def RuleAlias :=
  fun (motive : probe_rule_alias → Sort u) (minor : motive probe_rule_alias.mk) => minor
#forge_rule probe_rule_alias.rec 0 := RuleAlias.{u}

inductive probe_rule_beta
  | mk : probe_rule_beta
#forge_rule probe_rule_beta.rec 0 :=
  (fun (motive : probe_rule_beta → Sort u) (minor : motive probe_rule_beta.mk) => minor)
