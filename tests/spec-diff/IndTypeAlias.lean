import SpecForge
/-! The type of an inductive declaration must be a syntactic telescope. AITP
reduces it with `whnf` (`type_telescope`), so it accepts aliases, lets and
beta-redexes that the official kernel rejects. -/
set_option debug.skipKernelTC true
universe u

def IndTy := Nat → Type
inductive bad_ind_type_def_alias : Nat → Type
  | mk (n : Nat) : bad_ind_type_def_alias n
#forge_type bad_ind_type_def_alias : IndTy

abbrev IndTyAbbrev := Nat → Type
inductive bad_ind_type_abbrev_alias : Nat → Type
  | mk (n : Nat) : bad_ind_type_abbrev_alias n
#forge_type bad_ind_type_abbrev_alias : IndTyAbbrev

inductive bad_ind_type_let : Nat → Type
  | mk (n : Nat) : bad_ind_type_let n
#forge_type bad_ind_type_let : (let X := Nat → Type; X)

inductive bad_ind_type_beta : Nat → Type
  | mk (n : Nat) : bad_ind_type_beta n
#forge_type bad_ind_type_beta : (fun X => X) (Nat → Type)

def Ty := Type
inductive good_ind_sort_def_alias : Nat → Type
  | mk (n : Nat) : good_ind_sort_def_alias n
#forge_type good_ind_sort_def_alias : Nat → Ty

inductive good_ind_sort_let : Nat → Type
  | mk (n : Nat) : good_ind_sort_let n
#forge_type good_ind_sort_let : Nat → (let X := Type; X)

inductive bad_ind_type_id : Nat → Type
  | mk (n : Nat) : bad_ind_type_id n
#forge_type bad_ind_type_id : id (Nat → Type)

mutual
inductive bad_mutual_type_aliasA : Nat → Type
  | mk (n : Nat) : bad_mutual_type_aliasA n
inductive bad_mutual_type_aliasB : Nat → Type
  | mk (n : Nat) : bad_mutual_type_aliasB n
end
#forge_type bad_mutual_type_aliasA : IndTy

def SortTy := Type
inductive good_ind_type_alias_zero
  | mk
#forge_type good_ind_type_alias_zero : SortTy

inductive good_nested_type_alias
  | mk : List good_nested_type_alias → good_nested_type_alias
#forge_type good_nested_type_alias : SortTy
