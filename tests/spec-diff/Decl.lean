import SpecForge
/-!
Declaration-level checks (Lean4Lean: `Lean4Lean/Environment/Basic.lean`,
`addDecl`): universe parameters, sorts of types, self reference, safety.
-/
set_option debug.skipKernelTC true
universe u

theorem bad_dup_level_params.{w} : PUnit.{w} = PUnit.{w} := rfl
#forge_levels bad_dup_level_params.{w, w}
theorem bad_undeclared_level.{w} : PUnit.{w} = PUnit.{w} := rfl
#forge_levels bad_undeclared_level.{}
def bad_dup_level_unused : Nat := 0
#forge_levels bad_dup_level_unused.{w, w}
-- The elaborator refuses unused universe parameters; does the kernel?
def probe_unused_level : Nat := 0
#forge_levels probe_unused_level.{w}
axiom bad_axiom_not_type : True
#forge_type bad_axiom_not_type : (1 : Nat)
def bad_def_type_not_type : True := trivial
#forge_type bad_def_type_not_type : trivial
#forge_value bad_def_type_not_type := trivial
def bad_self_reference : Nat := 0
#forge_value bad_self_reference := bad_self_reference + 1
def bad_cycle_a : Nat := 0
def bad_cycle_b : Nat := bad_cycle_a
#forge_value bad_cycle_a := bad_cycle_b
opaque bad_opaque_value : Nat := 5
#forge_value bad_opaque_value := true
-- A theorem whose type is not a proposition.
theorem probe_theorem_not_prop : True := trivial
#forge_type probe_theorem_not_prop : Nat
#forge_value probe_theorem_not_prop := (5 : Nat)
