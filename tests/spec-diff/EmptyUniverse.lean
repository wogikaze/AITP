import SpecForge
/-! Empty inductives, universes and larger constructor/field telescopes. -/
set_option debug.skipKernelTC true
universe u

inductive good_empty : Type
noncomputable def good_empty_rec (t : good_empty) : Nat := good_empty.rec (motive := fun _ => Nat) t

inductive good_empty_prop : Prop
noncomputable def good_empty_prop_rec (t : good_empty_prop) : Nat :=
  good_empty_prop.rec (motive := fun _ => Nat) t

mutual
inductive good_empty_mutualA : Type
inductive good_empty_mutualB : Type
end

inductive good_univ : Sort (u + 1)
  | mk : Sort u → good_univ

inductive good_sort2 : Sort 2
  | mk : good_sort2

inductive good_unicode' : Type
  | mk' : good_unicode'

inductive good_many_ctors : Type
  | c00 | c01 | c02 | c03 | c04 | c05 | c06 | c07
  | c08 | c09 | c10 | c11 | c12 | c13 | c14 | c15
  | c16 | c17 | c18 | c19 | c20 | c21 | c22 | c23
  | c24 | c25 | c26 | c27 | c28 | c29 | c30 | c31

inductive good_many_fields : Type
  | mk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
        Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
        good_many_fields

inductive good_many_params (α0 α1 α2 α3 α4 α5 α6 α7 : Type) : Type
  | mk : α0 → α1 → α2 → α3 → α4 → α5 → α6 → α7 → good_many_params α0 α1 α2 α3 α4 α5 α6 α7
