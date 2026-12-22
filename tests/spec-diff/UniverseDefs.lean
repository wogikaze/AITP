import SpecForge
/-! Universe-instantiated definitions and level normalization in `whnf`. -/
set_option debug.skipKernelTC true
universe u v w

def uId (α : Sort u) (a : α) : α := a
def uConst (α : Sort u) (a : α) (β : Sort u) (b : β) : α := a
def uSort : Sort (u + 1) := Sort u
def uType : Type (u + 1) := Type u
def uPi (α : Sort u) (β : Sort u) : Sort u := α → β
def uArrow (α : Sort u) : Sort u := α → α
def uProp (α : Sort 0) : Sort 0 := α
def uA : Sort (u + 1) := Sort u
def uB : Sort (u + 1) := Sort (u + 0)
def uC : Sort (max u v + 1) := Sort (max u v)
def uD : Sort (max u v + 1) := Sort (max v u)
def uG : Sort (u + 2) := Sort (u + 1)
def uH : Sort (u + 2) := Type u
def uI : Sort (u + 2) := Sort (u + 1)

theorem good_u_id {α : Sort u} (a : α) : uId α a = a := by unchecked (Eq.refl a)
theorem bad_u_id {α : Sort u} (a b : α) : uId α a = b := by unchecked (Eq.refl a)
theorem good_u_id1 : uId.{1} Nat 3 = 3 := by unchecked (Eq.refl 3)
theorem bad_u_id1 : uId.{1} Nat 3 = 4 := by unchecked (Eq.refl 3)
theorem good_u_id0 : uId.{0} True trivial = trivial := by unchecked (Eq.refl trivial)
theorem good_u_id_eq : @uId.{u} = (fun (α : Sort u) (a : α) => a) := by unchecked (Eq.refl @uId.{u})
theorem good_u_id_succ {α : Sort u} : @uId.{u + 1} (Sort u) α = α := by unchecked (Eq.refl α)
theorem bad_u_id_succ {α β : Sort u} : @uId.{u + 1} (Sort u) α = β := by unchecked (Eq.refl α)
theorem good_u_id_imax : @uId.{imax u 0} True trivial = trivial := by unchecked (Eq.refl trivial)
theorem bad_u_id_imax : HEq (@uId.{imax u 0} (1 = 1) rfl) (@uId.{imax u 0} (2 = 2) rfl) := by unchecked (HEq.refl (@uId.{imax u 0} (1 = 1) rfl))
theorem good_u_const {α : Sort u} (a : α) {β : Sort u} (b : β) : @uConst.{u} α a β b = a := by unchecked (Eq.refl a)
theorem good_u_const_inst : @uConst.{1} Nat 3 Int 4 = 3 := by unchecked (Eq.refl 3)
theorem bad_u_const_inst : @uConst.{1} Nat 3 Int 4 = 4 := by unchecked (Eq.refl 3)
theorem good_u_sort0 : uSort.{0} = Prop := by unchecked (Eq.refl uSort.{0})
theorem good_u_sort1 : uSort.{1} = Type := by unchecked (Eq.refl uSort.{1})
theorem bad_u_sort0 : uSort.{0} = (Prop → Prop) := by unchecked (Eq.refl uSort.{0})
theorem good_u_type0 : uType.{0} = Type := by unchecked (Eq.refl uType.{0})
theorem good_u_type1 : uType.{1} = Type 1 := by unchecked (Eq.refl uType.{1})
theorem bad_u_type0 : uType.{0} = (Prop → Type) := by unchecked (Eq.refl uType.{0})
theorem good_u_pi {α β : Sort u} : uPi α β = (α → β) := by unchecked (Eq.refl (α → β))
theorem good_u_pi_inst : uPi.{1} Nat Int = (Nat → Int) := by unchecked (Eq.refl (Nat → Int))
theorem bad_u_pi_inst : uPi.{1} Nat Int = (Int → Nat) := by unchecked (Eq.refl (Nat → Int))
theorem good_u_pi_sort : uPi.{1} (Sort 0) (Sort 0) = (Prop → Prop) := by unchecked (Eq.refl (Prop → Prop))
theorem good_u_arrow : uArrow.{1} Nat = (Nat → Nat) := by unchecked (Eq.refl (Nat → Nat))
theorem good_u_arrow_sort : uArrow.{2} (Sort 1) = (Type → Type) := by unchecked (Eq.refl (Type → Type))
theorem bad_u_arrow : uArrow.{1} Nat = (Int → Int) := by unchecked (Eq.refl (Nat → Nat))
theorem good_u_prop : uProp True = True := by unchecked (Eq.refl (uProp True))
theorem good_uA_uB : uA.{u} = uB.{u} := by unchecked (Eq.refl uA.{u})
theorem good_uC_uD : uC.{u, v} = uD.{u, v} := by unchecked (Eq.refl uC.{u, v})
theorem good_uC_uD_swap : uC.{u, v} = uD.{v, u} := by unchecked (Eq.refl uC.{u, v})
theorem good_uG : uG.{u} = Type u := by unchecked (Eq.refl uG.{u})
theorem good_uG_inst : uG.{0} = Type := by unchecked (Eq.refl uG.{0})
theorem bad_uG_inst : uG.{0} = (Prop → Type) := by unchecked (Eq.refl uG.{0})
theorem good_uH : uH.{u} = Type u := by unchecked (Eq.refl uH.{u})
theorem good_uI : uI.{u} = Type u := by unchecked (Eq.refl uI.{u})
theorem good_uH_uI : uH.{u} = uI.{u} := by unchecked (Eq.refl uH.{u})
theorem good_uG_max {α : Sort u} (a : α) : @uId.{max u 0} α a = a := by unchecked (Eq.refl a)
theorem good_uG_max2 {α : Sort u} (a : α) : @uId.{max u u} α a = a := by unchecked (Eq.refl a)
theorem good_uG_max3 {α : Sort u} (a : α) : @uId.{max u (u + 0)} α a = a := by unchecked (Eq.refl a)
