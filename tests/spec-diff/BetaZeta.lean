import SpecForge
/-! Beta, zeta, de Bruijn shifts, let, Pi and lambda conversion matrices. -/
set_option debug.skipKernelTC true
universe u v

def bzId (α : Type) : Type := α
def bzN : Nat := 3
def bzF (n : Nat) : Nat := n + 1

/-! ## Beta -/
theorem good_bz_beta_id : (fun x : Nat => x) 3 = 3 := by unchecked (Eq.refl 3)
theorem bad_bz_beta_id : (fun x : Nat => x) 3 = 4 := by unchecked (Eq.refl 3)
theorem good_bz_beta_nested : (fun x : Nat => (fun y : Nat => y + x) 1) 2 = 3 := by unchecked (Eq.refl 3)
theorem bad_bz_beta_nested : (fun x : Nat => (fun y : Nat => y + x) 1) 2 = 4 := by unchecked (Eq.refl 3)
theorem good_bz_beta_under_binder :
    (fun n : Nat => (fun m : Nat => m + n) 1) = (fun n : Nat => 1 + n) := by unchecked (Eq.refl (fun n : Nat => 1 + n))
theorem bad_bz_beta_under_binder :
    (fun n : Nat => (fun m : Nat => m + n) 1) = (fun n : Nat => n + 1) := by unchecked (Eq.refl (fun n : Nat => 1 + n))
theorem good_bz_beta_shift1 : (fun x : Nat => (fun y : Nat => x) 0) = (fun x : Nat => x) := by unchecked (Eq.refl (fun x : Nat => x))
theorem good_bz_beta_shift2 : (fun x y : Nat => (fun z : Nat => x) y) = (fun x _ : Nat => x) := by unchecked (Eq.refl (fun x _ : Nat => x))
theorem bad_bz_beta_shift2 : (fun x y : Nat => (fun z : Nat => y) x) = (fun x _ : Nat => x) := by unchecked (Eq.refl (fun x y : Nat => y))
theorem good_bz_beta_alpha :
    (fun x : Nat => fun y : Nat => x) = (fun a : Nat => fun b : Nat => a) := by unchecked (Eq.refl (fun x : Nat => fun y : Nat => x))
theorem good_bz_beta_swap :
    (fun x y : Nat => (fun a b : Nat => b) y x) = (fun x y : Nat => x) := by unchecked (Eq.refl (fun x y : Nat => x))
theorem bad_bz_beta_swap :
    (fun x y : Nat => (fun a b : Nat => a) y x) = (fun x y : Nat => x) := by unchecked (Eq.refl (fun x y : Nat => y))
theorem good_bz_beta_dep : (fun (α : Type) (x : α) => x) Nat 5 = 5 := by unchecked (Eq.refl 5)
theorem bad_bz_beta_dep : (fun (α : Type) (x : α) => x) Nat 5 = 6 := by unchecked (Eq.refl 5)
theorem good_bz_beta_type : (fun (T : Type) (x : T) => x) Nat 0 = 0 := by unchecked (Eq.refl 0)
theorem good_bz_beta_let : (fun x : Nat => let y := x + 1; y) 2 = 3 := by unchecked (Eq.refl 3)
theorem good_bz_beta_pi : ((fun (T : Type) => T → T) Nat) = (Nat → Nat) := by unchecked (Eq.refl (Nat → Nat))
theorem bad_bz_beta_pi : ((fun (T : Type) => T → T) Nat) = (Int → Nat) := by unchecked (Eq.refl (Nat → Nat))
theorem good_bz_beta_pi2 : ((fun (f : Nat → Nat) => f 1) (fun x : Nat => x + 1)) = 2 := by unchecked (Eq.refl 2)
theorem good_bz_beta_proof_arg : (fun (p : True) => 7) trivial = 7 := by unchecked (Eq.refl 7)
theorem bad_bz_beta_proof_arg : (fun (p : True) => 7) trivial = 8 := by unchecked (Eq.refl 7)
theorem good_bz_beta_extra : (fun x y : Nat => x) 1 2 = 1 := by unchecked (Eq.refl 1)
theorem bad_bz_beta_extra : (fun x y : Nat => x) 1 2 = 2 := by unchecked (Eq.refl 1)
theorem good_bz_beta_partial : ((fun x y : Nat => x + y) 1) = (fun y : Nat => 1 + y) := by unchecked (Eq.refl (fun y : Nat => 1 + y))
theorem bad_bz_beta_partial : ((fun x y : Nat => x + y) 1) = (fun y : Nat => y + 1) := by unchecked (Eq.refl (fun y : Nat => 1 + y))
theorem good_bz_beta_let_shadow : (fun (x : Nat) => let x := x + 1; x) = (fun x : Nat => x + 1) := by unchecked (Eq.refl (fun x : Nat => x + 1))
theorem good_bz_beta_capture :
    (fun (x y : Nat) => (fun (z : Nat) => (fun (x : Nat) => x) z) y) = (fun x y : Nat => y) := by unchecked (Eq.refl (fun x y : Nat => y))
theorem good_bz_beta_capture2 :
    (fun (x y : Nat) => (fun (z : Nat) => (fun (y : Nat) => z) y) x) = (fun x _ : Nat => x) := by unchecked (Eq.refl (fun x _ : Nat => x))
theorem good_bz_beta_const_lam : (fun (x : Nat) => fun (y : Nat) => x) 4 5 = 4 := by unchecked (Eq.refl 4)
theorem good_bz_beta_three : (fun x y z : Nat => z) 1 2 3 = 3 := by unchecked (Eq.refl 3)
theorem bad_bz_beta_three : (fun x y z : Nat => z) 1 2 3 = 2 := by unchecked (Eq.refl 3)
theorem good_bz_beta_apply_let : (let f := fun x : Nat => x * 2; f 3) = 6 := by unchecked (Eq.refl 6)

/-! ## Zeta -/
theorem good_bz_zeta_basic : (let x := 3; x) = 3 := by unchecked (Eq.refl 3)
theorem bad_bz_zeta_basic : (let x := 3; x) = 4 := by unchecked (Eq.refl 3)
theorem good_bz_zeta_nested : (let x := 1; let y := x + 1; y) = 2 := by unchecked (Eq.refl 2)
theorem good_bz_zeta_shadow3 : (let x := 1; let x := x + 1; let x := x + 1; x) = 3 := by unchecked (Eq.refl 3)
theorem bad_bz_zeta_shadow3 : (let x := 1; let x := x + 1; let x := x + 1; x) = 2 := by unchecked (Eq.refl 3)
theorem good_bz_zeta_under_binder : (fun n : Nat => let m := n + 1; m) = (fun n : Nat => n + 1) := by unchecked (Eq.refl (fun n : Nat => n + 1))
theorem good_bz_zeta_in_type : (let T := Nat; T) = Nat := by unchecked (Eq.refl Nat)
theorem bad_bz_zeta_in_type : (let T := Nat; T) = Int := by unchecked (Eq.refl Nat)
theorem good_bz_zeta_in_type2 : (let T := Nat; T → T) = (Nat → Nat) := by unchecked (Eq.refl (Nat → Nat))
theorem good_bz_zeta_let_type : (let x : Nat := 2; x + x) = 4 := by unchecked (Eq.refl 4)
theorem good_bz_zeta_dep :
    (let n := 2; (⟨0, Nat.succ_pos n⟩ : Fin (n + 1))) = (⟨0, Nat.succ_pos 2⟩ : Fin 3) := by unchecked (Eq.refl (⟨0, Nat.succ_pos 2⟩ : Fin 3))
theorem good_bz_zeta_let_value_open : (fun n : Nat => let m := n; m) = (fun n : Nat => n) := by unchecked (Eq.refl (fun n : Nat => n))
theorem good_bz_zeta_let_body_open : (fun n : Nat => let m := 1; n + m) = (fun n : Nat => n + 1) := by unchecked (Eq.refl (fun n : Nat => n + 1))
theorem good_bz_zeta_let_shadow_open : (fun n : Nat => let n := n + 1; n) = (fun n : Nat => n + 1) := by unchecked (Eq.refl (fun n : Nat => n + 1))
theorem bad_bz_zeta_let_shadow_open : (fun n : Nat => let n := n + 1; n) = (fun n : Nat => n) := by unchecked (Eq.refl (fun n : Nat => n + 1))
theorem good_bz_zeta_let_fun : (let f := fun x : Nat => x + 1; f 2) = 3 := by unchecked (Eq.refl 3)
theorem good_bz_zeta_let_pi : (let P := fun n : Nat => Fin (n + 1); P 2) = Fin 3 := by unchecked (Eq.refl (Fin 3))
theorem good_bz_zeta_let_hidden : (let x := 5; 7) = 7 := by unchecked (Eq.refl 7)
theorem good_bz_zeta_let_bool : (let b := true; if b then 1 else 2) = 1 := by unchecked (Eq.refl 1)
theorem bad_bz_zeta_let_bool : (let b := true; if b then 1 else 2) = 2 := by unchecked (Eq.refl 1)
theorem good_bz_zeta_let_in_let_type : (let T := Nat; let x : T := 0; x) = 0 := by unchecked (Eq.refl 0)
theorem bad_bz_zeta_bad : (let x := 1; x + 1) = 3 := by unchecked (Eq.refl 2)
theorem good_bz_zeta_let_lam : (let f := fun x : Nat => x; f) = (fun x : Nat => x) := by unchecked (Eq.refl (fun x : Nat => x))
theorem good_bz_zeta_let_pi_type : (let T := Nat; let x : T := 1; x) = 1 := by unchecked (Eq.refl 1)

/-! ## Pi and lambda -/
theorem good_bz_pi_domain_def : ((x : bzId Nat) → Fin x) = ((x : Nat) → Fin x) := by unchecked (Eq.refl ((x : Nat) → Fin x))
theorem bad_bz_pi_domain_def : ((x : bzId Nat) → Fin x) = ((x : Nat) → Fin (x + 1)) := by unchecked (Eq.refl ((x : Nat) → Fin x))
theorem good_bz_pi_codomain_def : ((x : Nat) → Fin (bzN + x)) = ((x : Nat) → Fin (3 + x)) := by unchecked (Eq.refl ((x : Nat) → Fin (3 + x)))
theorem bad_bz_pi_domain_bad : (Nat → Nat) = (Int → Nat) := by unchecked (Eq.refl (Nat → Nat))
theorem bad_bz_pi_codomain_bad : ((x : Nat) → Fin (x + 1)) = ((x : Nat) → Fin (x + 2)) := by unchecked (Eq.refl ((x : Nat) → Fin (x + 1)))
theorem good_bz_pi_prop : ((x : Nat) → True) = ((y : Nat) → True) := by unchecked (Eq.refl ((x : Nat) → True))
theorem good_bz_pi_sort : (Sort 0 → Sort 0) = (Prop → Prop) := by unchecked (Eq.refl (Prop → Prop))
theorem good_bz_pi_arrow_assoc : (Nat → Nat → Nat) = (Nat → (Nat → Nat)) := by unchecked (Eq.refl (Nat → Nat → Nat))
theorem good_bz_pi_imax : ((α : Type) → α → α) = ((α : Type) → α → α) := by unchecked (Eq.refl ((α : Type) → α → α))
theorem good_bz_pi_domain_proof : ((h : True) → Nat) = (True → Nat) := by unchecked (Eq.refl (True → Nat))
theorem bad_bz_pi_domain_proof : ((h : True) → Nat) = (False → Nat) := by unchecked (Eq.refl (True → Nat))
theorem good_bz_pi_codomain_proof : (Nat → True) = (Nat → True) := by unchecked (Eq.refl (Nat → True))
theorem good_bz_lambda_domain_def : (fun (x : bzId Nat) => x) = (fun (x : Nat) => x) := by unchecked (Eq.refl (fun (x : Nat) => x))
theorem bad_bz_lambda_domain_bad : HEq (fun (x : Nat) => x) (fun (x : Int) => x) := by unchecked (HEq.refl (fun (x : Nat) => x))
theorem good_bz_lambda_body_def : (fun (x : Nat) => bzId Nat) = (fun (x : Nat) => Nat) := by unchecked (Eq.refl (fun (x : Nat) => Nat))
theorem good_bz_lambda_let : (fun x : Nat => let y := x; y) = (fun x : Nat => x) := by unchecked (Eq.refl (fun x : Nat => x))
theorem good_bz_lambda_beta_eta : (fun x : Nat => (fun y : Nat => y) x) = (fun x : Nat => x) := by unchecked (Eq.refl (fun x : Nat => x))
theorem good_bz_lambda_under_let : (let f := fun x : Nat => x; f) = (fun x : Nat => x) := by unchecked (Eq.refl (fun x : Nat => x))
theorem good_bz_lambda_proof_domain : (fun (h : True) => 0) = (fun (h : True) => 0) := by unchecked (Eq.refl (fun (h : True) => 0))
theorem bad_bz_lambda_body_bad : (fun x : Nat => x + 1) = (fun x : Nat => x + 2) := by unchecked (Eq.refl (fun x : Nat => x + 1))
theorem good_bz_pi_beta_apply : ((fun (T : Type) => (x : T) → T) Nat) = ((x : Nat) → Nat) := by unchecked (Eq.refl ((x : Nat) → Nat))
theorem good_bz_let_pi_body : (let f := fun (α : Type) => α → α; f Nat) = (Nat → Nat) := by unchecked (Eq.refl (Nat → Nat))
