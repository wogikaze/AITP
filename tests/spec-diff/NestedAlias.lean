import SpecForge
/-! A nested occurrence whose container parameter is a definition alias. The
official kernel rejects the occurrence; AITP's positivity check unfolds the
alias inside the container argument. -/
set_option debug.skipKernelTC true
universe u

def MyId (α : Type) : Type := α

inductive good_nested_alias
  | mk : List good_nested_alias → good_nested_alias

#forge_type good_nested_alias.mk : List (MyId good_nested_alias) → good_nested_alias

#forge_type good_nested_alias.rec.{u} :
  {motive_1 : good_nested_alias → Sort u} →
  {motive_2 : List (MyId good_nested_alias) → Sort u} →
  ((a : List (MyId good_nested_alias)) → motive_2 a → motive_1 (good_nested_alias.mk a)) →
  (motive_2 List.nil) →
  ((head : MyId good_nested_alias) → (tail : List (MyId good_nested_alias)) →
    motive_1 head → motive_2 tail → motive_2 (List.cons head tail)) →
  (t : good_nested_alias) → motive_1 t

#forge_type good_nested_alias.rec_1.{u} :
  {motive_1 : good_nested_alias → Sort u} →
  {motive_2 : List (MyId good_nested_alias) → Sort u} →
  ((a : List (MyId good_nested_alias)) → motive_2 a → motive_1 (good_nested_alias.mk a)) →
  (motive_2 List.nil) →
  ((head : MyId good_nested_alias) → (tail : List (MyId good_nested_alias)) →
    motive_1 head → motive_2 tail → motive_2 (List.cons head tail)) →
  (t : List (MyId good_nested_alias)) → motive_2 t

#forge_rule good_nested_alias.rec 0 :=
  fun (motive_1 : good_nested_alias → Sort u)
      (motive_2 : List (MyId good_nested_alias) → Sort u)
      (mk : (a : List (MyId good_nested_alias)) → motive_2 a → motive_1 (good_nested_alias.mk a))
      (nil : motive_2 List.nil)
      (cons : (head : MyId good_nested_alias) → (tail : List (MyId good_nested_alias)) →
        motive_1 head → motive_2 tail → motive_2 (List.cons head tail))
      (a : List (MyId good_nested_alias)) =>
    mk a (@good_nested_alias.rec_1 motive_1 motive_2 mk nil cons a)

#forge_rule good_nested_alias.rec_1 0 :=
  fun (motive_1 : good_nested_alias → Sort u)
      (motive_2 : List (MyId good_nested_alias) → Sort u)
      (mk : (a : List (MyId good_nested_alias)) → motive_2 a → motive_1 (good_nested_alias.mk a))
      (nil : motive_2 List.nil)
      (cons : (head : MyId good_nested_alias) → (tail : List (MyId good_nested_alias)) →
        motive_1 head → motive_2 tail → motive_2 (List.cons head tail)) =>
    nil

#forge_rule good_nested_alias.rec_1 1 :=
  fun (motive_1 : good_nested_alias → Sort u)
      (motive_2 : List (MyId good_nested_alias) → Sort u)
      (mk : (a : List (MyId good_nested_alias)) → motive_2 a → motive_1 (good_nested_alias.mk a))
      (nil : motive_2 List.nil)
      (cons : (head : MyId good_nested_alias) → (tail : List (MyId good_nested_alias)) →
        motive_1 head → motive_2 tail → motive_2 (List.cons head tail))
      (head : MyId good_nested_alias) (tail : List (MyId good_nested_alias)) =>
    cons head tail (@good_nested_alias.rec motive_1 motive_2 mk nil cons head)
      (@good_nested_alias.rec_1 motive_1 motive_2 mk nil cons tail)
