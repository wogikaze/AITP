import SpecForge
/-!
Conversion checking (McTT: NbE with typed readback; Lean4Lean:
`isDefEq`, `lazyDeltaReduction`, `whnfCore`): beta/zeta/delta under binders,
de Bruijn shifting, lets, Pi types, opaque constants and universe
instantiation of definitions.
-/
set_option debug.skipKernelTC true
universe u

theorem good_beta_under_binder : (fun x : Nat => (fun y => y + x) 1) = (fun x => 1 + x) := rfl
theorem good_beta_shift : (fun x : Nat => (fun _ z => z + x : Nat → Nat → Nat) x) = fun x z => z + x := rfl
theorem good_beta_shift_keep : (fun (x : Nat) => (fun y (_ : Nat) => y) x) = fun x _ => x := rfl
theorem bad_beta_shift_wrong : (fun (x : Nat) => (fun y (_ : Nat) => y) x) = fun _ z => z := by
  unchecked (Eq.refl fun (_ : Nat) (z : Nat) => z)
theorem bad_binder_swap : (fun (x _ : Nat) => x) = fun _ y => y := by
  unchecked (Eq.refl fun (_ y : Nat) => y)
theorem good_zeta : (let x := 1; x + x) = 2 := rfl
theorem good_zeta_type : (let T := Nat; (fun (t : T) => t) 0) = 0 := rfl
theorem good_zeta_shadow : (let x := 1; let x := x + 1; x) = 2 := rfl
theorem good_zeta_under_binder : (fun n : Nat => let m := n + 1; m) = fun n => n + 1 := rfl
theorem bad_zeta_shadow : (let x := 1; let x := x + 1; x) = 1 := by unchecked (Eq.refl 1)
theorem good_let_dep_type (n : Nat) :
    (let k := n; (⟨0, Nat.succ_pos k⟩ : Fin (k + 1))) = (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) := rfl
theorem good_delta_univ : @id.{u + 1} = fun (α : Sort (u + 1)) (a : α) => a := rfl
def lvlSort.{v} : Type (v + 1) := Sort (v + 1)
theorem bad_delta_univ_inst : lvlSort.{1} = (Type 1 → Type 1) := by unchecked (Eq.refl lvlSort.{1})
theorem good_delta_univ_inst : lvlSort.{0} = Type := rfl
def c₁ : Nat := 1
def c₂ : Nat := c₁
def c₃ : Nat := c₂ + 0
theorem good_lazy_delta_heights : c₃ = c₁ := rfl
theorem bad_lazy_delta_heights : c₃ = c₁ + 1 := by unchecked (Eq.refl c₃)
opaque o : Nat := 5
theorem bad_opaque_unfold : o = 5 := by unchecked (Eq.refl 5)
theorem good_proj_of_ctor_under_binder :
    (fun p : Nat × Nat => (p.2, p.1).1) = fun p => p.2 := rfl
theorem good_eta_beta : (fun f : Nat → Nat => fun x => f x) = fun f => f := rfl
theorem good_pi_domain_defeq : ((x : id Nat) → Fin x) = ((x : Nat) → Fin x) := rfl
theorem bad_pi_domain : (Nat → Nat) = (Int → Nat) := by unchecked (Eq.refl (Nat → Nat))
theorem bad_pi_codomain_dep : ((x : Nat) → Fin (x + 1)) = ((x : Nat) → Fin (x + 2)) := by
  unchecked (Eq.refl ((x : Nat) → Fin (x + 1)))
theorem good_app_congr_lazy (f : Nat → Nat) : f (c₃ + 0) = f c₁ := rfl
theorem bad_app_congr (f : Nat → Nat → Nat) (a b : Nat) : f a b = f b a := by
  unchecked (Eq.refl (f a b))
/-! ## Theorems are unfolded (`has_value`), e.g. a recursor's major premise -/
theorem accZero : Acc (fun _ _ : Nat => False) 0 := Acc.intro 0 fun _ h => h.elim
theorem accZero' : Acc (fun _ _ : Nat => False) 0 := accZero
axiom accAx : Acc (fun _ _ : Nat => False) 0
theorem good_theorem_unfold_major :
    Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 7) accZero = 7 := by unchecked (Eq.refl 7)
theorem good_theorem_unfold_chain :
    Acc.rec (motive := fun _ _ => Nat) (fun x _ _ => x + 7) accZero' = 7 := by unchecked (Eq.refl 7)
theorem bad_theorem_unfold_value :
    Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 7) accZero = 8 := by unchecked (Eq.refl 8)
theorem bad_axiom_major :
    Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 7) accAx = 7 := by unchecked (Eq.refl 7)
-- Theorem values may be used before they are checked: a forged cycle must
-- not make the checker loop.
theorem accLoop : Acc (fun _ _ : Nat => False) 0 := accZero
#forge_value accLoop := accLoop
theorem bad_theorem_self_major :
    Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 7) accLoop = 7 := by unchecked (Eq.refl 7)
theorem accCycle₁ : Acc (fun _ _ : Nat => False) 0 := accZero
theorem accCycle₂ : Acc (fun _ _ : Nat => False) 0 := accCycle₁
#forge_value accCycle₁ := accCycle₂
theorem bad_theorem_cycle_major :
    Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 7) accCycle₂ = 7 := by unchecked (Eq.refl 7)
-- Well-founded recursion reduces in the kernel through such theorems.
def wfSum (n : Nat) : Nat := if h : n = 0 then 0 else n + wfSum (n - 1)
termination_by n
decreasing_by omega
theorem probe_wf_reduce : wfSum 3 = 6 := by unchecked (Eq.refl 6)
theorem bad_wf_reduce : wfSum 3 = 7 := by unchecked (Eq.refl 7)
