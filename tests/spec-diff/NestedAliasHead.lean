import SpecForge
/-! A nested occurrence whose container head is a definition alias. The
official kernel does not unfold it; AITP's positivity check does. -/
set_option debug.skipKernelTC true
universe u

def MyList (α : Type) : Type := List α

inductive bad_nested_head
  | mk : List bad_nested_head → bad_nested_head

#forge_type bad_nested_head.mk : MyList bad_nested_head → bad_nested_head

#forge_type bad_nested_head.rec.{u} :
  {motive_1 : bad_nested_head → Sort u} →
  {motive_2 : List bad_nested_head → Sort u} →
  ((a : MyList bad_nested_head) → motive_2 a → motive_1 (bad_nested_head.mk a)) →
  (motive_2 List.nil) →
  ((head : bad_nested_head) → (tail : List bad_nested_head) →
    motive_1 head → motive_2 tail → motive_2 (List.cons head tail)) →
  (t : bad_nested_head) → motive_1 t

#forge_type bad_nested_head.rec_1.{u} :
  {motive_1 : bad_nested_head → Sort u} →
  {motive_2 : List bad_nested_head → Sort u} →
  ((a : MyList bad_nested_head) → motive_2 a → motive_1 (bad_nested_head.mk a)) →
  (motive_2 List.nil) →
  ((head : bad_nested_head) → (tail : List bad_nested_head) →
    motive_1 head → motive_2 tail → motive_2 (List.cons head tail)) →
  (t : List bad_nested_head) → motive_2 t

#forge_rule bad_nested_head.rec 0 :=
  fun (motive_1 : bad_nested_head → Sort u)
      (motive_2 : List bad_nested_head → Sort u)
      (mk : (a : MyList bad_nested_head) → motive_2 a → motive_1 (bad_nested_head.mk a))
      (nil : motive_2 List.nil)
      (cons : (head : bad_nested_head) → (tail : List bad_nested_head) →
        motive_1 head → motive_2 tail → motive_2 (List.cons head tail))
      (a : MyList bad_nested_head) =>
    mk a (@bad_nested_head.rec_1 motive_1 motive_2 mk nil cons a)

#forge_rule bad_nested_head.rec_1 0 :=
  fun (motive_1 : bad_nested_head → Sort u)
      (motive_2 : List bad_nested_head → Sort u)
      (mk : (a : MyList bad_nested_head) → motive_2 a → motive_1 (bad_nested_head.mk a))
      (nil : motive_2 List.nil)
      (cons : (head : bad_nested_head) → (tail : List bad_nested_head) →
        motive_1 head → motive_2 tail → motive_2 (List.cons head tail)) =>
    nil

#forge_rule bad_nested_head.rec_1 1 :=
  fun (motive_1 : bad_nested_head → Sort u)
      (motive_2 : List bad_nested_head → Sort u)
      (mk : (a : MyList bad_nested_head) → motive_2 a → motive_1 (bad_nested_head.mk a))
      (nil : motive_2 List.nil)
      (cons : (head : bad_nested_head) → (tail : List bad_nested_head) →
        motive_1 head → motive_2 tail → motive_2 (List.cons head tail))
      (head : bad_nested_head) (tail : List bad_nested_head) =>
    cons head tail (@bad_nested_head.rec motive_1 motive_2 mk nil cons head)
      (@bad_nested_head.rec_1 motive_1 motive_2 mk nil cons tail)
