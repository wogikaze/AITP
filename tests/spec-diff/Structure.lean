import SpecForge
/-! Structure eta, projections, classes and nested structures. -/
set_option debug.skipKernelTC true

structure probe_Inner where
  a : Nat
structure probe_Outer where
  inner : probe_Inner
  x : Nat
structure probe_WithProp where
  n : Nat
  h : n = n
structure probe_PropS : Prop where
  p : True
  q : True
structure probe_UnitS where
class probe_C (α : Type) where
  f : α → α

theorem good_eta_inner (i : probe_Inner) : i = ⟨i.a⟩ := rfl
theorem good_eta_outer (o : probe_Outer) : o = ⟨⟨o.inner.a⟩, o.x⟩ := rfl
theorem good_eta_withprop (s : probe_WithProp) : s = ⟨s.n, s.h⟩ := rfl
theorem good_eta_prop (s : probe_PropS) : s = probe_PropS.mk s.p s.q := rfl
theorem good_eta_class (c : probe_C Nat) : c = ⟨c.f⟩ := rfl
theorem good_eta_unit (a b : probe_UnitS) : a = b := rfl

theorem good_proj_outer (o : probe_Outer) : o.inner.a = o.inner.a := rfl
theorem good_proj_nested_ctor :
    (probe_Outer.mk (probe_Inner.mk 3) 4).inner.a = 3 := rfl
theorem bad_proj_nested_ctor :
    (probe_Outer.mk (probe_Inner.mk 3) 4).inner.a = 4 := by
  unchecked (Eq.refl 4)
theorem good_proj_behind_let :
    (let o := probe_Outer.mk (probe_Inner.mk 3) 4; o.inner.a) = 3 := rfl
theorem good_proj_withprop (s : probe_WithProp) : s.n = s.n := rfl
theorem good_proj_class (c : probe_C Nat) : c.f 3 = c.f 3 := rfl
theorem bad_eta_outer_wrong (o : probe_Outer) :
    o = probe_Outer.mk ⟨o.inner.a⟩ 0 := by
  unchecked (Eq.refl o)

def probe_proj_fst (p : Nat × Bool) : Nat := p.1
theorem bad_proj_fst_ctor : probe_proj_fst (2, true) = 2 := rfl
#forge_type probe_proj_fst : Nat × Bool → Bool
