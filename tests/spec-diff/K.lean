import SpecForge
/-! K-like recursors with several indices, and singleton elimination. -/
set_option debug.skipKernelTC true
universe u

inductive probe_K2 : Nat → Bool → Prop
  | mk : probe_K2 0 true

theorem good_k2_var (h : probe_K2 0 true) :
    probe_K2.rec (motive := fun _ _ _ => Nat) 5 h = 5 := rfl

theorem bad_k2_wrong (h : probe_K2 0 false) :
    probe_K2.rec (motive := fun _ _ _ => Nat) 5 h = 5 := by
  unchecked (Eq.refl 5)

inductive probe_K3 : Nat → Nat → Prop
  | mk : probe_K3 0 1

theorem good_k3_var (h : probe_K3 0 1) :
    probe_K3.rec (motive := fun _ _ _ => Nat) 5 h = 5 := rfl

theorem bad_k3_swapped (h : probe_K3 1 0) :
    probe_K3.rec (motive := fun _ _ _ => Nat) 5 h = 5 := by
  unchecked (Eq.refl 5)

theorem good_k3_use (h : probe_K3 0 1) :
    probe_K3.rec (motive := fun _ _ _ => Nat) 7 h = 7 := rfl

-- Three indices with a permutation that the kernel must not accept.
inductive probe_K4 : Nat → Nat → Nat → Prop
  | mk : probe_K4 0 1 2

theorem good_k4_var (h : probe_K4 0 1 2) :
    probe_K4.rec (motive := fun _ _ _ _ => Nat) 5 h = 5 := rfl

theorem bad_k4_perm (h : probe_K4 2 0 1) :
    probe_K4.rec (motive := fun _ _ _ _ => Nat) 5 h = 5 := by
  unchecked (Eq.refl 5)

-- Indices that are definitionally equal only after reduction.
inductive probe_K5 : Nat → Nat → Prop
  | mk : probe_K5 (1 + 1) (0 + 2)

theorem good_k5_defeq (h : probe_K5 2 2) :
    probe_K5.rec (motive := fun _ _ _ => Nat) 5 h = 5 := rfl

theorem bad_k5_not_defeq (h : probe_K5 2 3) :
    probe_K5.rec (motive := fun _ _ _ => Nat) 5 h = 5 := by
  unchecked (Eq.refl 5)

-- Singleton elimination into a universe above Prop.
theorem good_k3_large_elim (h : probe_K3 0 1) :
    probe_K3.rec (motive := fun _ _ _ => Nat) 5 h = 5 := rfl

theorem good_k3_sort (h : probe_K3 0 1) :
    probe_K3.rec (motive := fun _ _ _ => Type) Nat h = Nat := rfl

-- A constructor with fields is not K-like.
inductive probe_NotK : Type
  | a
  | b (n : Nat)

theorem bad_not_k (h : probe_NotK) :
    probe_NotK.rec (motive := fun _ => Nat) 0 (fun _ => 5) h = 5 := by
  unchecked (Eq.refl 5)

-- Recursive fields are not K-like either.
inductive probe_Rec : Type
  | mk : probe_Rec → probe_Rec

theorem bad_rec_not_k (h : probe_Rec) :
    probe_Rec.rec (motive := fun _ => Nat) (fun _ _ => 5) h = 5 := by
  unchecked (Eq.refl 5)
