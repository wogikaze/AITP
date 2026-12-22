import SpecForge
/-! Nested occurrences through definitions. The kernel's positivity check does
not unfold definitions when looking for nested occurrences; AITP's does. -/
set_option debug.skipKernelTC true
universe u

def MyList (α : Type) : Type := List α
inductive bad_nest_def_alias | mk : List bad_nest_def_alias → bad_nest_def_alias
#forge_replace bad_nest_def_alias.mk bad_nest_def_alias.rec : List => MyList
#forge_type bad_nest_def_alias.rec.{u} :
  {motive_1 : bad_nest_def_alias → Sort u} →
  {motive_2 : List bad_nest_def_alias → Sort u} →
  ((a : MyList bad_nest_def_alias) → motive_2 a → motive_1 (bad_nest_def_alias.mk a)) →
  (motive_2 List.nil) →
  ((head : bad_nest_def_alias) → (tail : List bad_nest_def_alias) →
    motive_1 head → motive_2 tail → motive_2 (List.cons head tail)) →
  (t : bad_nest_def_alias) → motive_1 t
