/-
Fast fork of lean4export (upstream Export.lean, Apache-2.0).

Same CLI as upstream lean4export 3.1.0, and byte-identical output
(verified on Init, Std, and a 353 MiB openai/math slice export).
Speedups over upstream:
* records are built as strings directly (keys in the same alphabetical
  order) instead of constructing a `Json` tree and `.compress`-ing it,
* records are written with `IO.FS.Stream.write` instead of
  `IO.println` of the compressed string,
* `dumpConstant` tests the visited set before `env.find?`,
* `getUsedConstants` results are memoized across constants.
The `mdata`-stripping traversal (`stripMData`, with `letE` nonDep
normalized to `false` unless `--export-mdata`) is kept from upstream:
it is required for identical structural dedup, because stored types
carry `mdata` on binder domains. Measured single-threaded wall time
(Init / Std / slice, dump+import): 26.7s→18.4s, 42.9s→37.2s,
36.4s→31.3s. The remaining cost is dominated by `HashMap<Expr, _>`
lookups (32-bit cached hash + alpha-equivalence) and environment
import; see `profiling/2026-12-13-openai-math-slice.md`.
-/
import Lean
import Std.Data.HashMap.Basic

open Lean
open Std (HashMap)

namespace FastExport

/- JSON string escaping, compatible with Lean's `Json.compress`. -/
def jsonQuote (s : String) : String := Id.run do
  let mut needs := false
  for c in s.toList do
    if c == '"' || c == '\\' || c.toNat < 0x20 then needs := true
  if !needs then
    return "\"" ++ s ++ "\""
  let mut out : String := "\""
  for c in s.toList do
    match c with
    | '"' => out := out ++ "\\\""
    | '\\' => out := out ++ "\\\\"
    | '\n' => out := out ++ "\\n"
    | '\r' => out := out ++ "\\r"
    | '\t' => out := out ++ "\\t"
    | _ =>
      if c.toNat == 8 then
        out := out ++ "\\b"
      else if c.toNat == 12 then
        out := out ++ "\\f"
      else if c.toNat < 0x20 then
        let n := c.toNat
        let hexd := fun d : Nat => Char.ofNat (if d < 10 then 48 + d else 87 + d)
        out := out ++ "\\u00"
        out := out.push (hexd (n / 16))
        out := out.push (hexd (n % 16))
      else
        out := out.push c
  out ++ "\""

def boolStr (b : Bool) : String := if b then "true" else "false"

def binderInfoStr : BinderInfo → String
  | .default => "\"default\""
  | .implicit => "\"implicit\""
  | .strictImplicit => "\"strictImplicit\""
  | .instImplicit => "\"instImplicit\""

def hintsStr : ReducibilityHints → String
  | .opaque => "\"opaque\""
  | .abbrev => "\"abbrev\""
  | .regular n => "{\"regular\":" ++ toString n.toNat ++ "}"

def quotKindStr : QuotKind → String
  | .type => "\"type\""
  | .ctor => "\"ctor\""
  | .lift => "\"lift\""
  | .ind => "\"ind\""

def safetyStr : DefinitionSafety → String
  | DefinitionSafety.«unsafe» => "\"unsafe\""
  | DefinitionSafety.safe => "\"safe\""
  | DefinitionSafety.partial => "\"partial\""

/-- KVMap JSON (only used for `mdata` nodes with `--export-mdata`). -/
def kvMapJsonStr (kvs : Lean.KVMap) : String :=
  (Json.mkObj <| kvs.entries.map (fun (k, v) => (k.toString, reprStr v))).compress

def natArrStr (xs : Array Nat) : String :=
  "[" ++ String.intercalate "," (xs.toList.map toString) ++ "]"

def natListStr (xs : List Nat) : String :=
  "[" ++ String.intercalate "," (xs.map toString) ++ "]"

structure Context where
  env : Environment
  handle : IO.FS.Stream

structure State where
  visitedNames : HashMap Name Nat := HashMap.emptyWithCapacity 200000 |>.insert .anonymous 0
  visitedLevels : HashMap Level Nat := HashMap.emptyWithCapacity 1000 |>.insert .zero 0
  visitedExprs : HashMap Expr Nat := HashMap.emptyWithCapacity 10000000
  visitedConstants : NameHashSet := {}
  noMDataExprs : HashMap Expr Expr := HashMap.emptyWithCapacity 1024
  usedConstsMemo : HashMap Expr (Array Name) := HashMap.emptyWithCapacity 1024
  exportMData : Bool := false
  exportUnsafe : Bool := false
  ignoreMissing : Bool := false
  recursorMap : NameMap NameSet := {}

abbrev M := ReaderT Context <| StateT State IO

def emit (s : String) : M Unit := do
  (← read).handle.write (s.toByteArray.push 10)

def flushOut : M Unit :=
  pure ()

def M.run (env : Environment) (act : M α) : IO α := do
  let handle ← IO.getStdout
  let (a, _st) ← StateT.run (s := {}) do
    ReaderT.run (r := { env, handle }) do
      act
  return a

def initState (env : Environment) (cliOptions : List String := []) : M Unit := do
  let mut recursorMap : NameMap NameSet := {}
  for (_, constInfo) in env.constants do
    if let .recInfo recVal := constInfo then
      for indName in recVal.all do
        recursorMap := recursorMap.alter indName <|
          fun
          | none => some <| NameSet.empty.insert recVal.name
          | some recNames => some <| recNames.insert recVal.name
  modify fun st => { st with
    exportMData   := cliOptions.any (· == "--export-mdata")
    exportUnsafe  := cliOptions.any (· == "--export-unsafe")
    ignoreMissing := cliOptions.any (· == "--ignore-missing")
    recursorMap
  }

partial def dumpName (n : Name) : M Nat := do
  if let some idx := (← get).visitedNames[n]? then
    return idx
  match n with
  | .anonymous => unreachable!
  | .str pre s =>
    let preIdx ← dumpName pre
    let idx := (← get).visitedNames.size
    emit ("{\"in\":" ++ toString idx ++ ",\"str\":{\"pre\":" ++ toString preIdx
      ++ ",\"str\":" ++ jsonQuote s ++ "}}")
    modify fun st => { st with visitedNames := st.visitedNames.insert n idx }
    return idx
  | .num pre i =>
    let preIdx ← dumpName pre
    let idx := (← get).visitedNames.size
    emit ("{\"in\":" ++ toString idx ++ ",\"num\":{\"i\":" ++ toString i
      ++ ",\"pre\":" ++ toString preIdx ++ "}}")
    modify fun st => { st with visitedNames := st.visitedNames.insert n idx }
    return idx

partial def dumpLevel (l : Level) : M Nat := do
  if let some idx := (← get).visitedLevels[l]? then
    return idx
  match l with
  | .zero | .mvar _ => unreachable!
  | .succ l =>
    let c ← dumpLevel l
    let idx := (← get).visitedLevels.size
    emit ("{\"il\":" ++ toString idx ++ ",\"succ\":" ++ toString c ++ "}")
    modify fun st => { st with visitedLevels := st.visitedLevels.insert (.succ l) idx }
    return idx
  | .max l1 l2 =>
    let a ← dumpLevel l1
    let b ← dumpLevel l2
    let idx := (← get).visitedLevels.size
    emit ("{\"il\":" ++ toString idx ++ ",\"max\":[" ++ toString a ++ "," ++ toString b ++ "]}")
    modify fun st => { st with visitedLevels := st.visitedLevels.insert (.max l1 l2) idx }
    return idx
  | .imax l1 l2 =>
    let a ← dumpLevel l1
    let b ← dumpLevel l2
    let idx := (← get).visitedLevels.size
    emit ("{\"il\":" ++ toString idx ++ ",\"imax\":[" ++ toString a ++ "," ++ toString b ++ "]}")
    modify fun st => { st with visitedLevels := st.visitedLevels.insert (.imax l1 l2) idx }
    return idx
  | .param n =>
    let c ← dumpName n
    let idx := (← get).visitedLevels.size
    emit ("{\"il\":" ++ toString idx ++ ",\"param\":" ++ toString c ++ "}")
    modify fun st => { st with visitedLevels := st.visitedLevels.insert (.param n) idx }
    return idx

def dumpUparams (uparams : List Name) : M (Array Nat) := do
  let nameIdxs ← uparams.mapM dumpName
  let _ ← (uparams.map (Level.param)).mapM dumpLevel
  pure nameIdxs.toArray

def dumpNames (names : List Name) : M (Array Nat) := do
  let idxs ← names.mapM dumpName
  pure idxs.toArray

def emitExpr (e : Expr) (mk : Nat → String) : M Nat := do
  let idx := (← get).visitedExprs.size
  emit (mk idx)
  modify fun st => { st with visitedExprs := st.visitedExprs.insert e idx }
  return idx

/-- Strip `mdata` (and normalize `letE` nonDep to `false`), memoizing
results in the state across constants. Subtrees without `mdata` are
returned pointer-identical via the `updateX!` helpers. -/
partial def stripMData (e : Expr) : M Expr := do
  if let some x := (← get).noMDataExprs[e]? then
    return x
  let e' ← match e with
  | .mdata _ e' => stripMData e'
  | .fvar .. | .mvar .. => pure e
  | .bvar .. | .sort .. | .const .. | .lit _ => pure e
  | .app f a =>
    pure <| e.updateApp! (← stripMData f) (← stripMData a)
  | .lam _ d b _ =>
    pure <| e.updateLambdaE! (← stripMData d) (← stripMData b)
  | .letE _ d v b _ =>
    pure <| e.updateLet! (← stripMData d) (← stripMData v) (← stripMData b) false
  | .forallE _ d b _ =>
    pure <| e.updateForallE! (← stripMData d) (← stripMData b)
  | .proj _ _ st =>
    pure <| e.updateProj! (← stripMData st)
  modify fun st => { st with noMDataExprs := st.noMDataExprs.insert e e' }
  pure e'

mutual
/-- Dump an already-stripped expression (no `mdata` unless exporting it). -/
partial def dumpStripped (e : Expr) : M Nat := do
  if let some idx := (← get).visitedExprs[e]? then
    return idx
  match e with
  | .fvar .. | .mvar .. => panic! "cannot export free variables or metavariables"
  | .mdata a e' =>
    let child ← dumpStripped e'
    emitExpr e fun idx => "{\"ie\":" ++ toString idx ++ ",\"mdata\":{\"data\":" ++ kvMapJsonStr a
      ++ ",\"expr\":" ++ toString child ++ "}}"
  | .bvar i =>
    emitExpr e fun idx => "{\"bvar\":" ++ toString i ++ ",\"ie\":" ++ toString idx ++ "}"
  | .lit (.natVal i) =>
    let nat := ``Nat
    if !(← get).visitedConstants.contains nat && ((← read).env.find? nat).isSome then
      dumpConstant nat
    emitExpr e fun idx => "{\"ie\":" ++ toString idx ++ ",\"natVal\":" ++ jsonQuote (toString i) ++ "}"
  | .lit (.strVal s) =>
    let charOfNat := ``Char.ofNat
    if !(← get).visitedConstants.contains charOfNat && ((← read).env.find? charOfNat).isSome then
      dumpConstant charOfNat
    let stringOfList := ``String.ofList
    if !(← get).visitedConstants.contains stringOfList && ((← read).env.find? stringOfList).isSome then
      dumpConstant stringOfList
    emitExpr e fun idx => "{\"ie\":" ++ toString idx ++ ",\"strVal\":" ++ jsonQuote s ++ "}"
  | .sort l =>
    let li ← dumpLevel l
    emitExpr e fun idx => "{\"ie\":" ++ toString idx ++ ",\"sort\":" ++ toString li ++ "}"
  | .const n us =>
    let ni ← dumpName n
    let usIdxs ← us.mapM dumpLevel
    emitExpr e fun idx => "{\"const\":{\"name\":" ++ toString ni ++ ",\"us\":" ++ natListStr usIdxs
      ++ "},\"ie\":" ++ toString idx ++ "}"
  | .app f a =>
    let fi ← dumpStripped f
    let ai ← dumpStripped a
    emitExpr e fun idx => "{\"app\":{\"arg\":" ++ toString ai ++ ",\"fn\":" ++ toString fi
      ++ "},\"ie\":" ++ toString idx ++ "}"
  | .lam name dom body bi =>
    let ni ← dumpName name
    let ti ← dumpStripped dom
    let bi2 ← dumpStripped body
    emitExpr e fun idx => "{\"ie\":" ++ toString idx ++ ",\"lam\":{\"binderInfo\":" ++ binderInfoStr bi
      ++ ",\"body\":" ++ toString bi2 ++ ",\"name\":" ++ toString ni
      ++ ",\"type\":" ++ toString ti ++ "}}"
  | .forallE name dom body bi =>
    let ni ← dumpName name
    let ti ← dumpStripped dom
    let bi2 ← dumpStripped body
    emitExpr e fun idx => "{\"forallE\":{\"binderInfo\":" ++ binderInfoStr bi
      ++ ",\"body\":" ++ toString bi2 ++ ",\"name\":" ++ toString ni
      ++ ",\"type\":" ++ toString ti ++ "},\"ie\":" ++ toString idx ++ "}"
  | .letE name dom val body nondep =>
    let ni ← dumpName name
    let ti ← dumpStripped dom
    let vi ← dumpStripped val
    let bi2 ← dumpStripped body
    let nd := if (← get).exportMData then nondep else false
    emitExpr e fun idx => "{\"ie\":" ++ toString idx ++ ",\"letE\":{\"body\":" ++ toString bi2
      ++ ",\"name\":" ++ toString ni ++ ",\"nondep\":" ++ boolStr nd
      ++ ",\"type\":" ++ toString ti ++ ",\"value\":" ++ toString vi ++ "}}"
  | .proj s i st =>
    let ni ← dumpName s
    let si ← dumpStripped st
    emitExpr e fun idx => "{\"ie\":" ++ toString idx ++ ",\"proj\":{\"idx\":" ++ toString i
      ++ ",\"struct\":" ++ toString si ++ ",\"typeName\":" ++ toString ni ++ "}}"

/-- Dump an expression, stripping `mdata` first unless `--export-mdata`. -/
partial def dumpExpr (e : Expr) : M Nat := do
  if (← get).exportMData then
    dumpStripped e
  else
    modify fun st => { st with noMDataExprs := HashMap.emptyWithCapacity 1024 }
    dumpStripped (← stripMData e)

partial def dumpConstant (c : Name) : M Unit := do
  if (← get).visitedConstants.contains c then
    return
  let some declar := (← read).env.find? c
    | if (← get).ignoreMissing then return else panic! s!"Constant {c} not found in environment."
  if (declar.isUnsafe || declar.isPartial) && !(← get).exportUnsafe then
    return
  modify fun st => { st with visitedConstants := st.visitedConstants.insert c }
  match declar with
  | .axiomInfo val => do
    dumpDeps val.type
    let ni ← dumpName val.name
    let lp ← dumpUparams val.levelParams
    let ti ← dumpExpr val.type
    emit ("{\"axiom\":{\"isUnsafe\":" ++ boolStr val.isUnsafe
      ++ ",\"levelParams\":" ++ natArrStr lp ++ ",\"name\":" ++ toString ni
      ++ ",\"type\":" ++ toString ti ++ "}}")
  | .defnInfo val => do
    dumpDeps val.type
    dumpDeps val.value
    let ni ← dumpName val.name
    let lp ← dumpUparams val.levelParams
    let ti ← dumpExpr val.type
    let vi ← dumpExpr val.value
    let all ← dumpNames val.all
    emit ("{\"def\":{\"all\":" ++ natArrStr all
      ++ ",\"hints\":" ++ hintsStr val.hints
      ++ ",\"levelParams\":" ++ natArrStr lp ++ ",\"name\":" ++ toString ni
      ++ ",\"safety\":" ++ safetyStr val.safety ++ ",\"type\":" ++ toString ti
      ++ ",\"value\":" ++ toString vi ++ "}}")
  | .opaqueInfo val => do
    dumpDeps val.type
    dumpDeps val.value
    let ni ← dumpName val.name
    let lp ← dumpUparams val.levelParams
    let ti ← dumpExpr val.type
    let vi ← dumpExpr val.value
    let all ← dumpNames val.all
    emit ("{\"opaque\":{\"all\":" ++ natArrStr all
      ++ ",\"isUnsafe\":" ++ boolStr val.isUnsafe
      ++ ",\"levelParams\":" ++ natArrStr lp ++ ",\"name\":" ++ toString ni
      ++ ",\"type\":" ++ toString ti ++ ",\"value\":" ++ toString vi ++ "}}")
  | .thmInfo val => do
    dumpDeps val.type
    dumpDeps val.value
    let ni ← dumpName val.name
    let lp ← dumpUparams val.levelParams
    let ti ← dumpExpr val.type
    let vi ← dumpExpr val.value
    let all ← dumpNames val.all
    emit ("{\"thm\":{\"all\":" ++ natArrStr all
      ++ ",\"levelParams\":" ++ natArrStr lp ++ ",\"name\":" ++ toString ni
      ++ ",\"type\":" ++ toString ti ++ ",\"value\":" ++ toString vi ++ "}}")
  | .quotInfo _ => do
    dumpConstant ``Eq
    for qc in [`Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind] do
      let some (.quotInfo val) := (← read).env.find? qc
        | if (← get).ignoreMissing then return else panic! s!"Constant {qc} not found in environment."
      modify fun st => { st with visitedConstants := st.visitedConstants.insert qc }
      let ni ← dumpName val.name
      let lp ← dumpUparams val.levelParams
      let ti ← dumpExpr val.type
      emit ("{\"quot\":{\"kind\":" ++ quotKindStr val.kind
        ++ ",\"levelParams\":" ++ natArrStr lp ++ ",\"name\":" ++ toString ni
        ++ ",\"type\":" ++ toString ti ++ "}}")
  | .inductInfo baseIndVal => do
    let mut indVals := #[]
    let mut ctorVals := #[]
    let mut recursorNames := NameSet.empty
    for indName in baseIndVal.all do
      let val := ((← read).env.find? indName |>.get!).inductiveVal!
      assert! ((!val.isUnsafe) || (← get).exportUnsafe)
      indVals := indVals.push val
      for ctor in val.ctors do
        match ((← read).env.find? ctor |>.get!) with
        | .ctorInfo ctorVal =>
          assert! ((!ctorVal.isUnsafe) || (← get).exportUnsafe)
          ctorVals := ctorVals.push ctorVal
        | _ => panic! "Expected a `ConstantInfo.ctorInfo`."
      modify fun st => { st with visitedConstants:= st.visitedConstants.insert indName }
      dumpDeps val.type
      if let .some names := (← get).recursorMap.get? baseIndVal.name
      then recursorNames := recursorNames.union names
      else assert! ctorVals.size == 0
    for ctorVal in ctorVals do
      modify fun st => { st with visitedConstants:= st.visitedConstants.insert ctorVal.name }
      dumpDeps ctorVal.type
    let mut recursorVals := #[]
    for recursorName in recursorNames do
      match ((← read).env.find? recursorName |>.get!) with
      | .recInfo recVal =>
        assert! ((!recVal.isUnsafe) || (← get).exportUnsafe)
        recursorVals := recursorVals.push recVal
      | _ => panic! "expected a `constantinfo.recinfo`."
    for recursorVal in recursorVals do
      modify fun st => { st with visitedConstants := st.visitedConstants.insert recursorVal.name }
      dumpDeps recursorVal.type
    for recursorVal in recursorVals do
      for rule in recursorVal.rules do
        dumpDeps rule.rhs
    let mut typesStr : Array String := #[]
    for indVal in indVals do
      let ni ← dumpName indVal.name
      let lp ← dumpUparams indVal.levelParams
      let ti ← dumpExpr indVal.type
      let all ← dumpNames indVal.all
      let ctors ← dumpNames indVal.ctors
      typesStr := typesStr.push
        ("{\"all\":" ++ natArrStr all ++ ",\"ctors\":" ++ natArrStr ctors
          ++ ",\"isRec\":" ++ boolStr indVal.isRec
          ++ ",\"isReflexive\":" ++ boolStr indVal.isReflexive
          ++ ",\"isUnsafe\":" ++ boolStr indVal.isUnsafe
          ++ ",\"levelParams\":" ++ natArrStr lp ++ ",\"name\":" ++ toString ni
          ++ ",\"numIndices\":" ++ toString indVal.numIndices
          ++ ",\"numNested\":" ++ toString indVal.numNested
          ++ ",\"numParams\":" ++ toString indVal.numParams
          ++ ",\"type\":" ++ toString ti ++ "}")
    let mut ctorsStr : Array String := #[]
    for ctorVal in ctorVals do
      let ni ← dumpName ctorVal.name
      let lp ← dumpUparams ctorVal.levelParams
      let ti ← dumpExpr ctorVal.type
      let ii ← dumpName ctorVal.induct
      ctorsStr := ctorsStr.push
        ("{\"cidx\":" ++ toString ctorVal.cidx ++ ",\"induct\":" ++ toString ii
          ++ ",\"isUnsafe\":" ++ boolStr ctorVal.isUnsafe
          ++ ",\"levelParams\":" ++ natArrStr lp ++ ",\"name\":" ++ toString ni
          ++ ",\"numFields\":" ++ toString ctorVal.numFields
          ++ ",\"numParams\":" ++ toString ctorVal.numParams
          ++ ",\"type\":" ++ toString ti ++ "}")
    let mut recsStr : Array String := #[]
    for recursorVal in recursorVals do
      let ni ← dumpName recursorVal.name
      let lp ← dumpUparams recursorVal.levelParams
      let ti ← dumpExpr recursorVal.type
      let all ← dumpNames recursorVal.all
      let mut rulesStr : Array String := #[]
      for rule in recursorVal.rules do
        let ci ← dumpName rule.ctor
        let ri ← dumpExpr rule.rhs
        rulesStr := rulesStr.push
          ("{\"ctor\":" ++ toString ci ++ ",\"nfields\":" ++ toString rule.nfields
            ++ ",\"rhs\":" ++ toString ri ++ "}")
      recsStr := recsStr.push
        ("{\"all\":" ++ natArrStr all ++ ",\"isUnsafe\":" ++ boolStr recursorVal.isUnsafe
          ++ ",\"k\":" ++ boolStr recursorVal.k
          ++ ",\"levelParams\":" ++ natArrStr lp ++ ",\"name\":" ++ toString ni
          ++ ",\"numIndices\":" ++ toString recursorVal.numIndices
          ++ ",\"numMinors\":" ++ toString recursorVal.numMinors
          ++ ",\"numMotives\":" ++ toString recursorVal.numMotives
          ++ ",\"numParams\":" ++ toString recursorVal.numParams
          ++ ",\"rules\":[" ++ String.intercalate "," rulesStr.toList ++ "]"
          ++ ",\"type\":" ++ toString ti ++ "}")
    emit ("{\"inductive\":{\"ctors\":[" ++ String.intercalate "," ctorsStr.toList
      ++ "],\"recs\":[" ++ String.intercalate "," recsStr.toList
      ++ "],\"types\":[" ++ String.intercalate "," typesStr.toList ++ "]}}")
  | .ctorInfo val => dumpConstant val.induct
  | .recInfo val =>
    for indName in val.all do
      dumpConstant indName
partial def dumpDeps (e : Expr) : M Unit := do
  let consts ←
    match (← get).usedConstsMemo[e]? with
    | some cs => pure cs
    | none =>
      let cs := e.getUsedConstants
      modify fun st => { st with usedConstsMemo := st.usedConstsMemo.insert e cs }
      pure cs
  for c in consts do
    dumpConstant c
end

def dumpMetadata : M Unit := do
  emit ("{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"}"
    ++ ",\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":" ++ jsonQuote githash
    ++ ",\"version\":" ++ jsonQuote versionString ++ "}}}")

end FastExport

open FastExport

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (opts, args) := args.partition (fun s => s.startsWith "--" && s.length ≥ 3)
  let (imports, constants) := args.span (· != "--")
  let imports := imports.toArray.map fun mod => { module := Syntax.decodeNameLit ("`" ++ mod) |>.get! }
  let env ← importModules imports {}
  let constants := match constants.tail? with
    | some cs => cs.map fun c => Syntax.decodeNameLit ("`" ++ c) |>.get!
    | none    => env.constants.toList.map Prod.fst |>.filter (!·.isInternal)
  M.run env do
    let _ ← initState env opts
    dumpMetadata
    for c in constants do
      dumpConstant c
    flushOut
