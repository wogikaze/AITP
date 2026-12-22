-- Source of `casts_good.ndjson` (`goodCasts`) and `casts_bad.ndjson`
-- (`badCast32`): lean4export, Lean v4.34.1. The bad theorem is added without
-- the kernel; its 32 true statements make the rule for `castBy` (threshold 32).
import Lean
open Lean

axiom opq.{u} (α : Sort u) : α → α
axiom opr.{u} (α : Sort u) : α → α
axiom opqEq (a b : Nat) : opq Nat a = opr Nat b

/-- Stuck: `opq α x` and `opr α y` are different constants. -/
def castBy (α : Type) (x y : α) (h : opq α x = opr α y) : Bool :=
  @Eq.rec α (opq α x) (fun _ _ => Bool) true (opr α y) h

/-- `x`, `opq x`, `opq (opq x)`, ...: distinct open terms. -/
def tower (x : Expr) : Nat → Expr
  | 0 => x
  | n + 1 => mkApp2 (mkConst ``opq [1]) (mkConst ``Nat) (tower x n)

/-- `castBy Nat a b h = r`, by `rfl`. -/
def stmt (a b : Expr) (r : Expr) : Expr × Expr :=
  let l := mkAppN (mkConst ``castBy) #[mkConst ``Nat, a, b, mkApp2 (mkConst ``opqEq) a b]
  let b := mkConst ``Bool
  (mkApp3 (mkConst ``Eq [1]) b l r, mkApp2 (mkConst ``Eq.refl [1]) b r)

/-- The cast against its own unfolding: true, and hot. -/
def warm (v a b : Expr) : Expr × Expr :=
  stmt a b (v.beta #[mkConst ``Nat, a, b, mkApp2 (mkConst ``opqEq) a b])

def conj (xs : List (Expr × Expr)) : Expr × Expr :=
  xs.foldr (fun (p, h) (q, k) =>
    (mkApp2 (mkConst ``And) p q, mkApp4 (mkConst ``And.intro) p q h k))
    (mkConst ``True, mkConst ``True.intro)

/-- `∀ x y : Nat, …` over the conjunction. -/
def add (n : Name) (xs : List (Expr × Expr)) : CoreM Unit := do
  let (p, h) := conj xs
  let nat := mkConst ``Nat
  addDecl (.thmDecl { name := n, levelParams := []
                      type := mkForall `x .default nat (mkForall `y .default nat p)
                      value := mkLambda `x .default nat (mkLambda `y .default nat h) })

def warms (n : Nat) : CoreM (List (Expr × Expr)) := do
  let v := (← getConstInfo ``castBy).value!
  return (List.range n).map fun i => warm v (tower (.bvar 1) i) (.bvar 0)

run_cmd Elab.Command.liftCoreM do add `goodCasts (← warms 80)
set_option debug.skipKernelTC true in
run_cmd Elab.Command.liftCoreM do
  for n in [32] do
    add (.mkSimple s!"badCast{n}") ((← warms n) ++ [stmt (tower (.bvar 1) 1000) (.bvar 0) (mkConst ``Bool.true)])
