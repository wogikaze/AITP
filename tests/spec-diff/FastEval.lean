import SpecForge
/-! Closed computations: the fast evaluator path (default) against
`AITP_FAST_EVAL=0` and the official kernel. Covers Nat/List/Array/String/
ByteArray/Quot/Decidable/well-founded and structural recursion, and stuck
opaque/axiom computations that the fast evaluator must not unfold. -/
set_option debug.skipKernelTC true
universe u

def feFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * feFact n
def feFib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => feFib n + feFib (n + 1)
def feAck : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => feAck m 1
  | m + 1, n + 1 => feAck m (feAck (m + 1) n)
mutual
def feEven : Nat → Bool
  | 0 => true
  | n + 1 => feOdd n
def feOdd : Nat → Bool
  | 0 => false
  | n + 1 => feEven n
end
inductive FeTree
  | leaf : FeTree
  | node : FeTree → FeTree → FeTree
def feTreeSize : FeTree → Nat
  | .leaf => 0
  | .node l r => feTreeSize l + feTreeSize r + 1
def feTree : FeTree := .node (.node .leaf .leaf) (.node .leaf (.node .leaf .leaf))
noncomputable def feWfSum (n : Nat) : Nat := if h : n = 0 then 0 else n + feWfSum (n - 1)
termination_by n
decreasing_by omega

def feBool1 : Bool := decide ((List.range 10).length = 10)
def feBool2 : Bool := (List.range 20).all (fun n => n < 20)
def feBool3 : Bool := (List.range 20).any (fun n => n == 19)
def feBool4 : Bool := (List.range 20).all (fun n => n < 19)
def feNat1 : Nat := (List.range 100).foldl (fun acc n => acc + n) 0
def feNat2 : Nat := (List.range 10).map (fun n => n * n) |>.sum
def feNat3 : Nat := (List.range 10).filter (fun n => n % 2 == 0) |>.length
def feNat4 : Nat := (List.range 10).reverse.headD 0
def feNat5 : Nat := (List.range 10).drop 3 |>.headD 0
def feNat6 : Nat := (List.range 5).map (fun n => (List.range n).length) |>.sum
def feNat7 : Nat := feFact 12
def feNat8 : Nat := feFib 20
def feNat9 : Nat := feAck 2 3
def feNat10 : Nat := feAck 3 3
def feNat11 : Nat := feTreeSize feTree
noncomputable def feNat12 : Nat := feWfSum 5
def feNat13 : Nat := (List.range 1000).length
def feNat14 : Nat := (List.range 100).foldl (· + ·) 0
def feNat15 : Nat := (List.range 10).map (fun n => feFib n) |>.sum
def feNat16 : Nat := (List.range 15).map (fun n => feFact n) |>.length
def feBool5 : Bool := feEven 10
def feBool6 : Bool := feOdd 10
def feBool7 : Bool := feEven 11
def feStr1 : Nat := ("hello" ++ " world").length
def feStr2 : List Char := "abc".toList
def feStr3 : Bool := "abc" == "abc"
def feStr4 : Bool := "abc" == "abd"
def feStr5 : String := "ab".push 'c'
def feStr6 : Nat := "αβ".length
def feStr7 : String := "abc" ++ ""
def feStr8 : String := String.ofList ['a', 'b']
def feArr1 : Nat := (#[1, 2, 3, 4] : Array Nat).foldl (fun acc n => acc + n) 0
def feArr2 : List Nat := (#[1, 2, 3] : Array Nat).toList
def feArr3 : Nat := ((#[1, 2, 3] : Array Nat).toList).drop 1 |>.headD 0
def feArr4 : List Nat := ((#[1, 2] : Array Nat).push 3).toList
def feArr5 : Nat := (#[] : Array Nat).size
def feArr6 : List Nat := ((#[1, 2, 3] : Array Nat).map (fun n => n * 2)).toList
def feArr7 : List Nat := ((#[1, 2] : Array Nat) ++ #[3]).toList
def feOpt1 : Nat := (some 5 : Option Nat).getD 0
def feOpt2 : Nat := (none : Option Nat).getD 7
def feOpt3 : Nat := ((some 3).map (fun n => n + 1) : Option Nat).getD 0
def feProd1 : Nat := ((3, 4) : Nat × Nat).1 + ((3, 4) : Nat × Nat).2
def feDite1 : Nat := if h : 1 = 1 then 1 else 2
def feDite2 : Nat := if h : 1 = 2 then 1 else 2
def feDecide1 : Bool := decide (Nat.gcd 12 18 = 6)
def feDecide2 : Bool := decide (Nat.gcd 0 0 = 0)
def feDecide3 : Bool := decide ((2 ^ 20 : Nat) % 7 = 4)
def feDecide4 : Bool := decide ((List.range 100).length = 100)
def feDecide5 : Bool := decide ((2 ^ 64 : Nat) = 18446744073709551616)
noncomputable def feQuot1 : Nat := Quot.lift (fun n : Nat => n * n) (fun a b p => by subst p; rfl) (Quot.mk (fun a b : Nat => a = b) 7)
noncomputable def feQuot2 : Nat := Quot.rec (motive := fun _ => Nat) (fun n => n + 1) (fun a b p => by subst p; rfl) (Quot.mk (fun a b : Nat => a = b) 7)
def feBig1 : Nat := 2 ^ 64
def feBig2 : Nat := (2 ^ 128 + 7) % (2 ^ 64)
def feBig3 : Nat := Nat.gcd (2 ^ 64) (2 ^ 64)
def feBA1 : Nat := ByteArray.empty.size
def feBA2 : Nat := (ByteArray.push ByteArray.empty 65).size
def feBA3 : UInt8 := (ByteArray.push ByteArray.empty 65).get! 0
def feBA4 : Bool := (ByteArray.push ByteArray.empty 65) == (ByteArray.push ByteArray.empty 65)
def feBA5 : List UInt8 := (ByteArray.push ByteArray.empty 65).toList
def feInt1 : Int := (3 : Int) + 4
def feInt2 : Int := (3 : Int) - 5
def feInt3 : Bool := (3 : Int) < 4

theorem feTh : (1 : Nat) = 1 := rfl
axiom feAxEqAA : (1 : Nat) = 1
opaque feOpaqueEq : (1 : Nat) = 1 := rfl
noncomputable def feUseTh : Nat := Eq.rec (motive := fun _ _ => Nat) 7 feTh
noncomputable def feUseAx : Nat := Eq.rec (motive := fun _ _ => Nat) 7 feAxEqAA
noncomputable def feUseOpaqueEq : Nat := Eq.rec (motive := fun _ _ => Nat) 7 feOpaqueEq

opaque feOpaqueNat : Nat := 5
opaque feOpaqueBool : Bool := true
opaque feOpaqueList : List Nat := [1, 2]
opaque feOpaqueQuot : Quot (fun a b : Nat => a = b) := Quot.mk _ 0
axiom feAxNat : Nat
axiom feAxBool : Bool
noncomputable def feOpaqueUse : Nat := feOpaqueNat + 1
noncomputable def feOpaqueUse2 : Nat := feOpaqueUse + 0
noncomputable def feOpaqueBoolUse : Bool := match feOpaqueBool with | true => true | false => false
noncomputable def feOpaqueListUse : Nat := feOpaqueList.length
noncomputable def feOpaqueQuotUse : Nat := Quot.lift (fun n : Nat => n + 1) (fun a b p => by subst p; rfl) feOpaqueQuot
noncomputable def feStuckNat : Nat := feAxNat + 1
noncomputable def feStuckBool : Bool := match feAxBool with | true => true | false => false
noncomputable def feStuckDecide : Bool := decide (feAxNat = 0)

theorem good_fe_bool1 : feBool1 = true := by unchecked (Eq.refl feBool1)
theorem bad_fe_bool1 : feBool1 = false := by unchecked (Eq.refl feBool1)
theorem good_fe_bool2 : feBool2 = true := by unchecked (Eq.refl feBool2)
theorem bad_fe_bool2 : feBool2 = false := by unchecked (Eq.refl feBool2)
theorem good_fe_bool3 : feBool3 = true := by unchecked (Eq.refl feBool3)
theorem good_fe_bool4 : feBool4 = false := by unchecked (Eq.refl feBool4)
theorem bad_fe_bool4 : feBool4 = true := by unchecked (Eq.refl feBool4)
theorem good_fe_nat1 : feNat1 = 4950 := by unchecked (Eq.refl feNat1)
theorem bad_fe_nat1 : feNat1 = 4951 := by unchecked (Eq.refl feNat1)
theorem good_fe_nat2 : feNat2 = 285 := by unchecked (Eq.refl feNat2)
theorem bad_fe_nat2 : feNat2 = 284 := by unchecked (Eq.refl feNat2)
theorem good_fe_nat3 : feNat3 = 5 := by unchecked (Eq.refl feNat3)
theorem good_fe_nat4 : feNat4 = 9 := by unchecked (Eq.refl feNat4)
theorem good_fe_nat5 : feNat5 = 3 := by unchecked (Eq.refl feNat5)
theorem bad_fe_nat5 : feNat5 = 4 := by unchecked (Eq.refl feNat5)
theorem good_fe_nat6 : feNat6 = 10 := by unchecked (Eq.refl feNat6)
theorem good_fe_nat7 : feNat7 = 479001600 := by unchecked (Eq.refl feNat7)
theorem bad_fe_nat7 : feNat7 = 479001599 := by unchecked (Eq.refl feNat7)
theorem good_fe_nat8 : feNat8 = 6765 := by unchecked (Eq.refl feNat8)
theorem bad_fe_nat8 : feNat8 = 6764 := by unchecked (Eq.refl feNat8)
theorem probe_fe_nat9 : feNat9 = 9 := by unchecked (Eq.refl feNat9)
theorem bad_fe_nat9 : feNat9 = 8 := by unchecked (Eq.refl feNat9)
theorem probe_fe_nat10 : feNat10 = 61 := by unchecked (Eq.refl feNat10)
theorem bad_fe_nat10 : feNat10 = 60 := by unchecked (Eq.refl feNat10)
theorem probe_fe_nat11 : feNat11 = 9 := by unchecked (Eq.refl feNat11)
theorem bad_fe_nat11 : feNat11 = 8 := by unchecked (Eq.refl feNat11)
theorem good_fe_nat12 : feNat12 = 15 := by unchecked (Eq.refl feNat12)
theorem bad_fe_nat12 : feNat12 = 14 := by unchecked (Eq.refl feNat12)
theorem good_fe_nat13 : feNat13 = 1000 := by unchecked (Eq.refl feNat13)
theorem good_fe_nat14 : feNat14 = 4950 := by unchecked (Eq.refl feNat14)
theorem good_fe_nat15 : feNat15 = 88 := by unchecked (Eq.refl feNat15)
theorem bad_fe_nat15 : feNat15 = 87 := by unchecked (Eq.refl feNat15)
theorem good_fe_nat16 : feNat16 = 15 := by unchecked (Eq.refl feNat16)
theorem good_fe_bool5 : feBool5 = true := by unchecked (Eq.refl feBool5)
theorem good_fe_bool6 : feBool6 = false := by unchecked (Eq.refl feBool6)
theorem good_fe_bool7 : feBool7 = false := by unchecked (Eq.refl feBool7)
theorem bad_fe_bool5 : feBool5 = false := by unchecked (Eq.refl feBool5)
theorem good_fe_str1 : feStr1 = 11 := by unchecked (Eq.refl feStr1)
theorem bad_fe_str1 : feStr1 = 10 := by unchecked (Eq.refl feStr1)
theorem good_fe_str2 : feStr2 = ['a', 'b', 'c'] := by unchecked (Eq.refl feStr2)
theorem bad_fe_str2 : feStr2 = ['a', 'b'] := by unchecked (Eq.refl feStr2)
theorem good_fe_str3 : feStr3 = true := by unchecked (Eq.refl feStr3)
theorem good_fe_str4 : feStr4 = false := by unchecked (Eq.refl feStr4)
theorem good_fe_str5 : feStr5 = "abc" := by unchecked (Eq.refl feStr5)
theorem good_fe_str6 : feStr6 = 2 := by unchecked (Eq.refl feStr6)
theorem good_fe_str7 : feStr7 = "abc" := by unchecked (Eq.refl feStr7)
theorem good_fe_str8 : feStr8 = "ab" := by unchecked (Eq.refl feStr8)
theorem good_fe_arr1 : feArr1 = 10 := by unchecked (Eq.refl feArr1)
theorem bad_fe_arr1 : feArr1 = 9 := by unchecked (Eq.refl feArr1)
theorem good_fe_arr2 : feArr2 = [1, 2, 3] := by unchecked (Eq.refl feArr2)
theorem good_fe_arr3 : feArr3 = 2 := by unchecked (Eq.refl feArr3)
theorem bad_fe_arr3 : feArr3 = 1 := by unchecked (Eq.refl feArr3)
theorem good_fe_arr4 : feArr4 = [1, 2, 3] := by unchecked (Eq.refl feArr4)
theorem good_fe_arr5 : feArr5 = 0 := by unchecked (Eq.refl feArr5)
theorem good_fe_arr6 : feArr6 = [2, 4, 6] := by unchecked (Eq.refl feArr6)
theorem good_fe_arr7 : feArr7 = [1, 2, 3] := by unchecked (Eq.refl feArr7)
theorem good_fe_opt1 : feOpt1 = 5 := by unchecked (Eq.refl feOpt1)
theorem good_fe_opt2 : feOpt2 = 7 := by unchecked (Eq.refl feOpt2)
theorem good_fe_opt3 : feOpt3 = 4 := by unchecked (Eq.refl feOpt3)
theorem good_fe_prod1 : feProd1 = 7 := by unchecked (Eq.refl feProd1)
theorem good_fe_dite1 : feDite1 = 1 := by unchecked (Eq.refl feDite1)
theorem bad_fe_dite1 : feDite1 = 2 := by unchecked (Eq.refl feDite1)
theorem good_fe_dite2 : feDite2 = 2 := by unchecked (Eq.refl feDite2)
theorem bad_fe_dite2 : feDite2 = 1 := by unchecked (Eq.refl feDite2)
theorem good_fe_decide1 : feDecide1 = true := by unchecked (Eq.refl feDecide1)
theorem good_fe_decide2 : feDecide2 = true := by unchecked (Eq.refl feDecide2)
theorem good_fe_decide3 : feDecide3 = true := by unchecked (Eq.refl feDecide3)
theorem bad_fe_decide3 : feDecide3 = false := by unchecked (Eq.refl feDecide3)
theorem good_fe_decide4 : feDecide4 = true := by unchecked (Eq.refl feDecide4)
theorem good_fe_decide5 : feDecide5 = true := by unchecked (Eq.refl feDecide5)
theorem bad_fe_decide5 : feDecide5 = false := by unchecked (Eq.refl feDecide5)
theorem good_fe_quot1 : feQuot1 = 49 := by unchecked (Eq.refl feQuot1)
theorem bad_fe_quot1 : feQuot1 = 48 := by unchecked (Eq.refl feQuot1)
theorem good_fe_quot2 : feQuot2 = 8 := by unchecked (Eq.refl feQuot2)
theorem bad_fe_quot2 : feQuot2 = 7 := by unchecked (Eq.refl feQuot2)
theorem good_fe_big1 : feBig1 = 18446744073709551616 := by unchecked (Eq.refl feBig1)
theorem bad_fe_big1 : feBig1 = 18446744073709551615 := by unchecked (Eq.refl feBig1)
theorem good_fe_big2 : feBig2 = 7 := by unchecked (Eq.refl feBig2)
theorem good_fe_big3 : feBig3 = 18446744073709551616 := by unchecked (Eq.refl feBig3)
theorem good_fe_ba1 : feBA1 = 0 := by unchecked (Eq.refl feBA1)
theorem good_fe_ba2 : feBA2 = 1 := by unchecked (Eq.refl feBA2)
theorem good_fe_ba3 : feBA3 = 65 := by unchecked (Eq.refl feBA3)
theorem bad_fe_ba3 : feBA3 = 64 := by unchecked (Eq.refl feBA3)
theorem good_fe_ba4 : feBA4 = true := by unchecked (Eq.refl feBA4)
theorem good_fe_ba5 : feBA5 = [65] := by unchecked (Eq.refl feBA5)
theorem good_fe_int1 : feInt1 = 7 := by unchecked (Eq.refl feInt1)
theorem good_fe_int2 : feInt2 = -2 := by unchecked (Eq.refl feInt2)
theorem good_fe_int3 : feInt3 = true := by unchecked (Eq.refl feInt3)
theorem good_fe_useTh : feUseTh = 7 := by unchecked (Eq.refl feUseTh)
theorem bad_fe_useTh : feUseTh = 8 := by unchecked (Eq.refl feUseTh)
theorem good_fe_useAx : feUseAx = 7 := by unchecked (Eq.refl feUseAx)
theorem good_fe_useOpaqueEq : feUseOpaqueEq = 7 := by unchecked (Eq.refl feUseOpaqueEq)
theorem bad_fe_useOpaqueEq : feUseOpaqueEq = 8 := by unchecked (Eq.refl feUseOpaqueEq)
theorem good_fe_opaqueUse : feOpaqueUse = Nat.succ feOpaqueNat := by unchecked (Eq.refl feOpaqueUse)
theorem bad_fe_opaqueUse : feOpaqueUse = 6 := by unchecked (Eq.refl feOpaqueUse)
theorem good_fe_opaqueUse2 : feOpaqueUse2 = Nat.succ feOpaqueNat := by unchecked (Eq.refl feOpaqueUse2)
theorem bad_fe_opaqueUse2 : feOpaqueUse2 = 6 := by unchecked (Eq.refl feOpaqueUse2)
theorem probe_fe_opaqueBoolUse : feOpaqueBoolUse = feOpaqueBool := by unchecked (Eq.refl feOpaqueBoolUse)
theorem bad_fe_opaqueBoolUse : feOpaqueBoolUse = true := by unchecked (Eq.refl feOpaqueBoolUse)
theorem good_fe_opaqueListUse : feOpaqueListUse = feOpaqueList.length := by unchecked (Eq.refl feOpaqueListUse)
theorem bad_fe_opaqueListUse : feOpaqueListUse = 2 := by unchecked (Eq.refl feOpaqueListUse)
theorem good_fe_opaqueQuotUse : feOpaqueQuotUse = Quot.lift (fun n : Nat => n + 1) (fun a b p => by subst p; rfl) feOpaqueQuot := by unchecked (Eq.refl feOpaqueQuotUse)
theorem bad_fe_opaqueQuotUse : feOpaqueQuotUse = 1 := by unchecked (Eq.refl feOpaqueQuotUse)
theorem good_fe_stuckNat : feStuckNat = Nat.succ feAxNat := by unchecked (Eq.refl feStuckNat)
theorem bad_fe_stuckNat : feStuckNat = 1 := by unchecked (Eq.refl feStuckNat)
theorem good_fe_stuckBool : feStuckBool = feStuckBool := by unchecked (Eq.refl feStuckBool)
theorem bad_fe_stuckBool : feStuckBool = true := by unchecked (Eq.refl feStuckBool)
theorem bad_fe_stuckDecide : feStuckDecide = true := by unchecked (Eq.refl feStuckDecide)
