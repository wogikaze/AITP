import Lean
open Lean

/-!
K-like reduction inside a long computation, on indices of which the compiled
evaluator's values say less than the terms do (relatives of the arena's
`bugs/k-rec-nested-type-index`): types and universe levels are left out.
`{accept,reject}/k-*.ndjson` are exports of single theorems, such as
`leanexport KIndices -- bad_list`.
-/
universe u

/-- `2 ^ n` calls of `Nat.ble`, all `true`. -/
noncomputable def long (n : Nat) : Nat → Bool :=
  Nat.rec (fun k => Nat.ble 0 k)
    (fun _ ih k => and (ih (Nat.add k k)) (ih (Nat.succ (Nat.add k k)))) n

/-- `true` if `x` and `y` are convertible, and stuck otherwise. -/
noncomputable abbrev along {α : Type u} {x y : α} (h : x = y) : Bool :=
  @Eq.rec α x (fun _ _ => Bool) true y h

abbrev P : Prop := ∀ n : Nat, n = n
abbrev Q : Prop := ∀ _ : Nat, True

def poly.{v} : Option Prop := some (∀ α : Sort v, α = α)
def polyFn.{v} : Nat → Prop := fun _ => ∀ α : Sort v, α = α
def polyConst.{v} (_ : Nat) : Prop := ∀ α : Sort v, α = α
def wrap (p : Prop) (n : Nat) : Option Prop := Nat.rec none (fun _ _ => some p) n
def poly1.{v} (n : Nat) : Option Prop := wrap (∀ α : Sort v, α = α) n
structure Box where
  p : Nat → Prop
  n : Nat

macro "case " name:ident " : " x:term " ≟ " y:term : command => do
  let ax := mkIdent (name.getId.appendAfter "_eq")
  `(axiom $ax : $x = $y
    set_option debug.skipKernelTC true in
    run_meta do
      let elab' (t : Term) := Lean.Elab.Term.TermElabM.run' do
        instantiateMVars (← Lean.Elab.Term.elabTermAndSynthesize t none)
      let type ← elab' (← `(and (long 12 1) (along $ax) = true))
      let value ← elab' (← `(@rfl Bool true))
      addDecl <| .thmDecl { name := $(quote name.getId), levelParams := [], type, value })

case bad_type : P ≟ Q
case bad_option : some P ≟ some Q
case bad_function : (fun _ : Nat => P) ≟ (fun _ => Q)
case bad_option_function : some (fun _ : Nat => P) ≟ some (fun _ => Q)
case bad_box : Box.mk (fun _ => P) 3 ≟ Box.mk (fun _ => Q) 3
case bad_list : [P, Q] ≟ [Q, P]
case bad_levels : poly.{0} ≟ poly.{1}
case bad_levels_function : polyFn.{0} ≟ polyFn.{1}
case bad_levels_constant : some polyConst.{0} ≟ some polyConst.{1}
case bad_levels_call : poly1.{0} 2 ≟ poly1.{1} 2
case bad_levels_field : some (poly1.{0} 2) ≟ some (poly1.{1} 2)
case bad_levels_pair : (3, poly.{0}) ≟ (1 + 2, poly.{1})
case bad_levels_partial : some poly1.{0} ≟ some poly1.{1}
case bad_computed : wrap P 2 ≟ wrap Q 2
case bad_partial : some (wrap P) ≟ some (wrap Q)
case bad_types : (some Nat : Option Type) ≟ some Bool
case bad_nat : some 3 ≟ some 4

case good_type : P ≟ (∀ n : Nat, n = id n)
case good_option : some P ≟ some P
case good_function : some (fun _ : Nat => P) ≟ some (fun _ => id P)
case good_levels : poly.{1} ≟ poly.{1}
case good_computed : wrap P 2 ≟ some P
case good_nat : some 3 ≟ some (2 + 1)
case good_levels_field : some (poly1.{1} 2, 3) ≟ some (poly1.{1} 2, 1 + 2)
case good_list : [1, 2, 3, 2 + 2] ≟ 1 :: [2, 3, 4]
case good_proof : (⟨3, by decide⟩ : Fin 5) ≟ ⟨2 + 1, Nat.lt_succ_of_lt (by decide)⟩
