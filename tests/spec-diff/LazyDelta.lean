import SpecForge
/-! Lazy delta: definition chains, heights, congruence before unfolding,
definition reduction of Nat/List/Array/String/recursor computations. -/
set_option debug.skipKernelTC true

def lzChain0 : Nat := 0
def lzChain1 : Nat := lzChain0
def lzChain2 : Nat := lzChain1
def lzChain3 : Nat := lzChain2
def lzChain4 : Nat := lzChain3
def lzChain5 : Nat := lzChain4
def lzChain6 : Nat := lzChain5
def lzChain7 : Nat := lzChain6
def lzChain8 : Nat := lzChain7
def lzChain9 : Nat := lzChain8
def lzChain10 : Nat := lzChain9
def lzChain11 : Nat := lzChain10
def lzChain12 : Nat := lzChain11
def lzChain13 : Nat := lzChain12
def lzChain14 : Nat := lzChain13
def lzChain15 : Nat := lzChain14
def lzChain16 : Nat := lzChain15
def lzChain17 : Nat := lzChain16
def lzChain18 : Nat := lzChain17
def lzChain19 : Nat := lzChain18
def lzChain20 : Nat := lzChain19
def lzChain21 : Nat := lzChain20
def lzChain22 : Nat := lzChain21
def lzChain23 : Nat := lzChain22
def lzChain24 : Nat := lzChain23
def lzChain25 : Nat := lzChain24
def lzChain26 : Nat := lzChain25
def lzChain27 : Nat := lzChain26
def lzChain28 : Nat := lzChain27
def lzChain29 : Nat := lzChain28
def lzChain30 : Nat := lzChain29
def lzId (n : Nat) : Nat := n
def lzF (n : Nat) : Nat := n + 1
def lzG (n : Nat) : Nat := n + 1
def lzH (n : Nat) : Nat := n + 0
def lzP : Nat × Nat := (1, 2)
def lzQ : Nat × Nat := (1, 3)
def lzP2 : Nat × Nat := (1, 2)
def lzMix : Nat := lzChain30 + 1
def lzLet : Nat := let x := 1; x + 1
def lzIf (b : Bool) : Nat := if b then 1 else 2
def lzProj (p : Nat × Nat) : Nat := p.1
def lzRec (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 1) n
def lzCases (n : Nat) : Nat := Nat.casesOn (motive := fun _ => Nat) n 7 (fun k => k)
noncomputable def lzBoolRec (b : Bool) : Nat := Bool.rec (motive := fun _ => Nat) 1 2 b
noncomputable def lzListRec (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => ih + 1) l
noncomputable def lzOptionRec (o : Option Nat) : Nat := Option.rec (motive := fun _ => Nat) 0 (fun n => n) o
noncomputable def lzProdRec (p : Nat × Nat) : Nat := Prod.rec (motive := fun _ => Nat) (fun a b => a + b) p
def lzAdd : Nat := 2 + 3
def lzAddSym : Nat := 3 + 2
def lzMul : Nat := 3 * 4
def lzPow : Nat := 2 ^ 10
def lzSub : Nat := 5 - 3
def lzDiv : Nat := 7 / 2
def lzMod : Nat := 7 % 3
def lzBeq : Bool := 3 == 3
def lzDecide : Bool := decide (3 < 4)
def lzList : List Nat := [1, 2, 3]
def lzList2 : List Nat := [1, 2, 3] ++ [4]
def lzOption : Option Nat := some 3
def lzArray : Array Nat := #[1, 2, 3]
def lzString : String := "ab" ++ "cd"

theorem good_lz_chain30 : lzChain30 = 0 := by unchecked (Eq.refl lzChain30)
theorem bad_lz_chain30 : lzChain30 = 1 := by unchecked (Eq.refl lzChain30)
theorem good_lz_chain30_29 : lzChain30 = lzChain29 := by unchecked (Eq.refl lzChain30)
theorem bad_lz_chain30_29 : lzChain30 = lzChain28 := by unchecked (Eq.refl lzChain30)
theorem good_lz_chain_mid : lzChain30 = lzChain10 := by unchecked (Eq.refl lzChain30)
theorem good_lz_id_chain : lzId lzChain30 = lzId 0 := by unchecked (Eq.refl (lzId lzChain30))
theorem bad_lz_id_chain : lzId 0 = lzId 1 := by unchecked (Eq.refl (lzId 0))
theorem good_lz_id_chain2 : lzId lzChain30 = 0 := by unchecked (Eq.refl (lzId lzChain30))
theorem bad_lz_id_chain2 : lzId lzChain30 = 1 := by unchecked (Eq.refl (lzId lzChain30))
theorem good_lz_fg : lzF 2 = lzG 2 := by unchecked (Eq.refl (lzF 2))
theorem bad_lz_fg : lzF 2 = lzG 3 := by unchecked (Eq.refl (lzF 2))
theorem good_lz_h : lzH = (fun n : Nat => n) := by unchecked (Eq.refl lzH)
theorem bad_lz_h : lzH = (fun n : Nat => n + 1) := by unchecked (Eq.refl lzH)
theorem good_lz_mix : lzMix = 1 := by unchecked (Eq.refl lzMix)
theorem bad_lz_mix : lzMix = 2 := by unchecked (Eq.refl lzMix)
theorem good_lz_p_fst : lzP.1 = lzQ.1 := by unchecked (Eq.refl lzP.1)
theorem bad_lz_p_snd : lzP.2 = lzQ.2 := by unchecked (Eq.refl lzP.2)
theorem good_lz_p2 : lzP2 = lzP := by unchecked (Eq.refl lzP2)
theorem good_lz_p2_snd : lzP2.2 = 2 := by unchecked (Eq.refl lzP2.2)
theorem bad_lz_p2_snd : lzP2.2 = 1 := by unchecked (Eq.refl lzP2.2)
theorem good_lz_let : lzLet = 2 := by unchecked (Eq.refl lzLet)
theorem bad_lz_let : lzLet = 3 := by unchecked (Eq.refl lzLet)
theorem good_lz_if_true : lzIf true = 1 := by unchecked (Eq.refl (lzIf true))
theorem good_lz_if_false : lzIf false = 2 := by unchecked (Eq.refl (lzIf false))
theorem bad_lz_if_true : lzIf true = 2 := by unchecked (Eq.refl (lzIf true))
theorem good_lz_proj : lzProj (1, 2) = 1 := by unchecked (Eq.refl (lzProj (1, 2)))
theorem bad_lz_proj : lzProj (1, 2) = 2 := by unchecked (Eq.refl (lzProj (1, 2)))
theorem good_lz_proj_def : lzProj lzP = 1 := by unchecked (Eq.refl (lzProj lzP))
theorem good_lz_rec5 : lzRec 5 = 5 := by unchecked (Eq.refl (lzRec 5))
theorem bad_lz_rec5 : lzRec 5 = 4 := by unchecked (Eq.refl (lzRec 5))
theorem good_lz_rec_chain : lzRec lzChain30 = 0 := by unchecked (Eq.refl (lzRec lzChain30))
theorem good_lz_rec_chain5 : lzRec (lzChain30 + 5) = 5 := by unchecked (Eq.refl (lzRec (lzChain30 + 5)))
theorem bad_lz_rec_chain5 : lzRec (lzChain30 + 5) = 4 := by unchecked (Eq.refl (lzRec (lzChain30 + 5)))
theorem good_lz_cases_zero : lzCases lzChain30 = 7 := by unchecked (Eq.refl (lzCases lzChain30))
theorem good_lz_cases_three : lzCases 3 = 2 := by unchecked (Eq.refl (lzCases 3))
theorem bad_lz_cases_three : lzCases 3 = 3 := by unchecked (Eq.refl (lzCases 3))
theorem good_lz_boolrec_true : lzBoolRec true = 2 := by unchecked (Eq.refl (lzBoolRec true))
theorem good_lz_boolrec_false : lzBoolRec false = 1 := by unchecked (Eq.refl (lzBoolRec false))
theorem bad_lz_boolrec_true : lzBoolRec true = 1 := by unchecked (Eq.refl (lzBoolRec true))
theorem good_lz_listrec : lzListRec [1, 2, 3] = 3 := by unchecked (Eq.refl (lzListRec [1, 2, 3]))
theorem bad_lz_listrec : lzListRec [1, 2, 3] = 2 := by unchecked (Eq.refl (lzListRec [1, 2, 3]))
theorem good_lz_optionrec_some : lzOptionRec (some 5) = 5 := by unchecked (Eq.refl (lzOptionRec (some 5)))
theorem good_lz_optionrec_none : lzOptionRec none = 0 := by unchecked (Eq.refl (lzOptionRec none))
theorem bad_lz_optionrec : lzOptionRec (some 5) = 0 := by unchecked (Eq.refl (lzOptionRec (some 5)))
theorem good_lz_prodrec : lzProdRec (1, 2) = 3 := by unchecked (Eq.refl (lzProdRec (1, 2)))
theorem bad_lz_prodrec : lzProdRec (1, 2) = 2 := by unchecked (Eq.refl (lzProdRec (1, 2)))
theorem good_lz_add : lzAdd = 5 := by unchecked (Eq.refl lzAdd)
theorem bad_lz_add : lzAdd = 6 := by unchecked (Eq.refl lzAdd)
theorem good_lz_addsym : lzAdd = lzAddSym := by unchecked (Eq.refl lzAdd)
theorem good_lz_mul : lzMul = 12 := by unchecked (Eq.refl lzMul)
theorem bad_lz_mul : lzMul = 11 := by unchecked (Eq.refl lzMul)
theorem good_lz_pow : lzPow = 1024 := by unchecked (Eq.refl lzPow)
theorem bad_lz_pow : lzPow = 1023 := by unchecked (Eq.refl lzPow)
theorem good_lz_sub : lzSub = 2 := by unchecked (Eq.refl lzSub)
theorem good_lz_div : lzDiv = 3 := by unchecked (Eq.refl lzDiv)
theorem good_lz_mod : lzMod = 1 := by unchecked (Eq.refl lzMod)
theorem good_lz_beq : lzBeq = true := by unchecked (Eq.refl lzBeq)
theorem bad_lz_beq : lzBeq = false := by unchecked (Eq.refl lzBeq)
theorem good_lz_decide : lzDecide = true := by unchecked (Eq.refl lzDecide)
theorem bad_lz_decide : lzDecide = false := by unchecked (Eq.refl lzDecide)
theorem good_lz_list : lzList.length = 3 := by unchecked (Eq.refl lzList.length)
theorem bad_lz_list : lzList.length = 2 := by unchecked (Eq.refl lzList.length)
theorem good_lz_list2 : lzList2 = [1, 2, 3, 4] := by unchecked (Eq.refl lzList2)
theorem bad_lz_list2 : lzList2 = [1, 2, 3] := by unchecked (Eq.refl lzList2)
theorem good_lz_option : lzOption.getD 0 = 3 := by unchecked (Eq.refl (lzOption.getD 0))
theorem good_lz_array : lzArray.size = 3 := by unchecked (Eq.refl lzArray.size)
theorem bad_lz_array : lzArray.size = 2 := by unchecked (Eq.refl lzArray.size)
theorem good_lz_array_list : lzArray.toList = [1, 2, 3] := by unchecked (Eq.refl lzArray.toList)
theorem good_lz_string : lzString.length = 4 := by unchecked (Eq.refl lzString.length)
