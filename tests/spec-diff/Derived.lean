import SpecForge
/-! Generated `below`/`brecOn`, `noConfusion` and `recOn`/`casesOn` rules. -/
set_option debug.skipKernelTC true

theorem good_below_zero :
    Nat.below (motive := fun _ => Nat) 0 = PUnit := rfl

theorem good_brecOn_zero :
    Nat.brecOn (motive := fun _ => Nat) 0 (fun n _ => n) = 0 := rfl

theorem good_brecOn_three :
    Nat.brecOn (motive := fun _ => Nat) 3 (fun n _ => n) = 3 := rfl

theorem good_brecOn_const :
    Nat.brecOn (motive := fun _ => Nat) 5 (fun _ _ => 7) = 7 := rfl

theorem bad_brecOn_const :
    Nat.brecOn (motive := fun _ => Nat) 5 (fun _ _ => 7) = 8 := by
  unchecked (Eq.refl 8)

theorem good_list_brecOn :
    List.brecOn (motive := fun _ => Nat) [1, 2] (fun _ _ => 7) = 7 := rfl

theorem good_recOn_nat :
    Nat.recOn 3 0 (fun _ ih => ih + 1) = 3 := rfl

theorem bad_recOn_nat :
    Nat.recOn 3 0 (fun _ ih => ih + 1) = 4 := by
  unchecked (Eq.refl 4)

theorem good_recOn_list :
    List.recOn [1, 2] 0 (fun _ _ ih => ih + 1) = 2 := rfl

theorem good_casesOn_option :
    Option.casesOn (some 3) 0 (fun n => n + 1) = 4 := rfl

theorem good_noConfusionType_nat_0_1 :
    Nat.noConfusionType Nat 0 1 = Nat := rfl

theorem good_noConfusionType_nat_1_0 :
    Nat.noConfusionType Nat 1 0 = Nat := rfl

theorem good_noConfusion_nat_refl :
    (Nat.noConfusion (P := Nat) (t := 0) (t' := 0) (Eq.refl 0)) 5 = 5 := rfl

theorem bad_noConfusion_nat_refl :
    (Nat.noConfusion (P := Nat) (t := 0) (t' := 0) (Eq.refl 0)) 5 = 6 := by
  unchecked (Eq.refl 6)

inductive probe_D
  | base
  | step : probe_D → probe_D

theorem good_D_below_base :
    probe_D.below (motive := fun _ => Nat) probe_D.base = PUnit := rfl

theorem good_D_brecOn :
    probe_D.brecOn (motive := fun _ => Nat) (probe_D.step probe_D.base) (fun _ _ => 7) = 7 := rfl
