import SpecForge
/-! Strict positivity of constructor fields. -/
set_option debug.skipKernelTC true
universe u

axiom Ph : Type
def Arrow (α β : Type) : Type := α → β

inductive good_pos_direct
  | mk : good_pos_direct → good_pos_direct

inductive good_pos_fn
  | mk : (Nat → good_pos_fn) → good_pos_fn

inductive good_pos_dep
  | mk : ((n : Nat) → Fin n → good_pos_dep) → good_pos_dep

inductive good_pos_list
  | mk : List good_pos_list → good_pos_list

inductive good_pos_option
  | mk : Option good_pos_option → good_pos_option

inductive good_pos_prod
  | mk : Prod good_pos_prod Nat → good_pos_prod

inductive good_pos_sigma
  | mk : Sigma (fun _ : Nat => good_pos_sigma) → good_pos_sigma

inductive good_pos_nested_binder
  | mk : (Nat → List good_pos_nested_binder) → good_pos_nested_binder

inductive bad_pos_neg
  | mk : Ph → bad_pos_neg
#forge_replace bad_pos_neg.mk bad_pos_neg.rec : Ph => bad_pos_neg → Nat

inductive bad_pos_neg_dep
  | mk : Ph → bad_pos_neg_dep
#forge_replace bad_pos_neg_dep.mk bad_pos_neg_dep.rec :
  Ph => (n : Nat) → Fin n → bad_pos_neg_dep → Bool

inductive bad_pos_neg_list
  | mk : Ph → bad_pos_neg_list
#forge_replace bad_pos_neg_list.mk bad_pos_neg_list.rec :
  Ph => List (bad_pos_neg_list → Nat)

inductive bad_pos_neg_option
  | mk : Ph → bad_pos_neg_option
#forge_replace bad_pos_neg_option.mk bad_pos_neg_option.rec :
  Ph => Option (bad_pos_neg_option → Nat)

inductive bad_pos_neg_prod
  | mk : Ph → bad_pos_neg_prod
#forge_replace bad_pos_neg_prod.mk bad_pos_neg_prod.rec :
  Ph => Prod (bad_pos_neg_prod → Nat) Nat

inductive bad_pos_neg_sigma
  | mk : Ph → bad_pos_neg_sigma
#forge_replace bad_pos_neg_sigma.mk bad_pos_neg_sigma.rec :
  Ph => Sigma (fun _ : Nat => bad_pos_neg_sigma → Nat)

inductive bad_pos_neg_binder
  | mk : Ph → bad_pos_neg_binder
#forge_replace bad_pos_neg_binder.mk bad_pos_neg_binder.rec :
  Ph => List ((n : Nat) → (bad_pos_neg_binder → Nat) → Nat)

inductive bad_pos_neg_delta
  | mk : Ph → bad_pos_neg_delta
#forge_replace bad_pos_neg_delta.mk bad_pos_neg_delta.rec :
  Ph => Arrow bad_pos_neg_delta Nat

inductive bad_pos_nonuniform (α : Type)
  | mk : Ph → bad_pos_nonuniform α
#forge_replace bad_pos_nonuniform.mk bad_pos_nonuniform.rec :
  Ph => bad_pos_nonuniform Nat

inductive bad_pos_recursor
  | mk : Ph → bad_pos_recursor
#forge_replace bad_pos_recursor.mk bad_pos_recursor.rec :
  Ph => (n : Nat) → Nat.rec (motive := fun _ => Type) bad_pos_recursor (fun _ x => x) n

inductive bad_pos_let
  | mk : Ph → bad_pos_let
#forge_replace bad_pos_let.mk bad_pos_let.rec :
  Ph => (let F := (bad_pos_let → Nat); F)

inductive bad_pos_nested_mutual
  | mk : Ph → bad_pos_nested_mutual
#forge_replace bad_pos_nested_mutual.mk bad_pos_nested_mutual.rec :
  Ph => (bad_pos_nested_mutual → Nat) × Nat
