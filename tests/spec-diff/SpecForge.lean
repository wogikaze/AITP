module

public meta import Lean
import all Lean.Environment

/-!
Helpers for `scripts/spec-diff.py` to write declarations that the elaborator
or the kernel would refuse, as the arena's bug tests do.

* `unchecked t` closes the goal with `t` whatever its type; pair it with
  `set_option debug.skipKernelTC true` so that the C++ kernel does not see it.
* `#forge_type c.{u,…} : T` replaces the type (and universe parameters) of `c`.
* `#forge_levels c.{u,…}` replaces the universe parameters of `c` only.
* `#forge_value c := v` replaces the value of a definition, theorem or opaque.
* `#forge_rule r i := v` replaces the right-hand side of rule `i` of recursor `r`.
* `#level_probe n.{u,…} : l₁ ≟ l₂` adds the theorem
  `@Eq (Sort l₁) PUnit.{l₁} PUnit.{l₂}` proved by `Eq.refl`, unchecked: it is
  well typed exactly if the checker finds `l₁` and `l₂` equivalent.
* `#forge_replace c₁ c₂ … : K => T` replaces the constant `K` by `T` in the
  types, values and recursor rules of `c₁ c₂ …`.
-/

public section
open Lean Elab Command Meta Term

namespace SpecForge

meta def replaceConst (ci : ConstantInfo) : CoreM Unit :=
  modifyEnv fun env => { env with
    base.public.constants.map₁ := env.base.public.constants.map₁.insert ci.name ci
    base.private.constants.map₁ := env.base.private.constants.map₁.insert ci.name ci
    checked := env.checked.map fun e => { e with constants := e.constants.insert ci.name ci } }

meta def mapExprs (ci : ConstantInfo) (f : Expr → Expr) : ConstantInfo :=
  match ci with
  | .axiomInfo v => .axiomInfo { v with type := f v.type }
  | .defnInfo v => .defnInfo { v with type := f v.type, value := f v.value }
  | .thmInfo v => .thmInfo { v with type := f v.type, value := f v.value }
  | .opaqueInfo v => .opaqueInfo { v with type := f v.type, value := f v.value }
  | .quotInfo v => .quotInfo { v with type := f v.type }
  | .inductInfo v => .inductInfo { v with type := f v.type }
  | .ctorInfo v => .ctorInfo { v with type := f v.type }
  | .recInfo v =>
    let rules := v.rules.map fun r => { r with rhs := f r.rhs }
    .recInfo { v with type := f v.type, rules }

meta def setType (ci : ConstantInfo) (us : List Name) (t : Expr) : ConstantInfo :=
  match ci with
  | .axiomInfo v => .axiomInfo { v with type := t, levelParams := us }
  | .defnInfo v => .defnInfo { v with type := t, levelParams := us }
  | .thmInfo v => .thmInfo { v with type := t, levelParams := us }
  | .opaqueInfo v => .opaqueInfo { v with type := t, levelParams := us }
  | .quotInfo v => .quotInfo { v with type := t, levelParams := us }
  | .inductInfo v => .inductInfo { v with type := t, levelParams := us }
  | .ctorInfo v => .ctorInfo { v with type := t, levelParams := us }
  | .recInfo v => .recInfo { v with type := t, levelParams := us }

meta def elabClosed (stx : Term) (us : List Name) (expected? : Option Expr := none) : TermElabM Expr :=
  withLevelNames us do
    let e ← elabTerm stx expected?
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasMVar then throwError "forged term has metavariables: {e}"
    return e

syntax (name := forgeType) "#forge_type " ident (".{" ident,* "}")? " : " term : command
syntax (name := forgeLevels) "#forge_levels " ident ".{" ident,* "}" : command
syntax (name := forgeValue) "#forge_value " ident " := " term : command
syntax (name := forgeRule) "#forge_rule " ident num " := " term : command
syntax (name := forgeReplace) "#forge_replace " ident+ " : " ident " => " term : command

elab_rules : command
  | `(#forge_type $c:ident $[.{ $us,* }]? : $t) => liftTermElabM do
    let ci ← getConstInfo c.getId
    let us := match us with
      | some us => us.getElems.toList.map (·.getId)
      | none => ci.levelParams
    let t ← elabClosed t us
    replaceConst (setType ci us t)
  | `(#forge_levels $c:ident .{ $us,* }) => liftTermElabM do
    let ci ← getConstInfo c.getId
    replaceConst (setType ci (us.getElems.toList.map (·.getId)) ci.type)
  | `(#forge_value $c:ident := $v) => liftTermElabM do
    let ci ← getConstInfo c.getId
    let v ← elabClosed v ci.levelParams
    match ci with
    | .defnInfo d => replaceConst (.defnInfo { d with value := v })
    | .thmInfo d => replaceConst (.thmInfo { d with value := v })
    | .opaqueInfo d => replaceConst (.opaqueInfo { d with value := v })
    | _ => throwError "not a definition, theorem or opaque"
  | `(#forge_rule $r:ident $i:num := $v) => liftTermElabM do
    let .recInfo rv ← getConstInfo r.getId | throwError "not a recursor"
    let v ← elabClosed v rv.levelParams
    let rules := rv.rules.modify i.getNat fun rule => { rule with rhs := v }
    replaceConst (.recInfo { rv with rules })
  | `(#forge_replace $cs* : $k:ident => $t) => liftTermElabM do
    let k ← realizeGlobalConstNoOverload k
    for c in cs do
      let ci ← getConstInfo c.getId
      let t ← elabClosed t ci.levelParams
      replaceConst (mapExprs ci fun e => e.replace fun
        | .const n _ => if n == k then some t else none
        | _ => none)

syntax (name := levelProbe) "#level_probe " ident (".{" ident,* "}")? " : " level " ≟ " level : command

elab_rules : command
  | `(#level_probe $n:ident $[.{ $us,* }]? : $l₁ ≟ $l₂) => liftTermElabM do
    let us := (us.map (·.getElems.toList.map (·.getId))).getD []
    let (l₁, l₂) ← withLevelNames us do return (← elabLevel l₁, ← elabLevel l₂)
    let sort := mkSort l₁
    let type := mkApp3 (mkConst ``Eq [mkLevelSucc l₁]) sort (mkConst ``PUnit [l₁]) (mkConst ``PUnit [l₂])
    let value := mkApp2 (mkConst ``Eq.refl [mkLevelSucc l₁]) sort (mkConst ``PUnit [l₁])
    addDecl (.thmDecl { name := n.getId, levelParams := us, type, value })

/-- Close the goal with a term of any type, see the module docstring. -/
elab "unchecked " t:term : tactic => Tactic.withMainContext do
  let e ← Tactic.elabTerm t none
  Tactic.closeMainGoal `unchecked e (checkUnassigned := false)

end SpecForge
