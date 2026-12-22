import SpecForge
/-! A recursive occurrence through a definition. The official kernel does not
unfold definitions in the positivity check; AITP's does. -/
set_option debug.skipKernelTC true
universe u

def MyId (α : Type) : Type := α

inductive good_rec_def
  | mk : good_rec_def → good_rec_def

#forge_type good_rec_def.mk : MyId good_rec_def → good_rec_def
#forge_type good_rec_def.rec.{u} :
  {motive : good_rec_def → Sort u} →
  ((a : MyId good_rec_def) → motive a → motive (good_rec_def.mk a)) →
  (t : good_rec_def) → motive t
#forge_rule good_rec_def.rec 0 :=
  fun (motive : good_rec_def → Sort u)
      (minor : (a : MyId good_rec_def) → motive a → motive (good_rec_def.mk a))
      (a : MyId good_rec_def) =>
    minor a (@good_rec_def.rec motive minor a)
