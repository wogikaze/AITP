/-
Batch elaborator: elaborate many .lean files in a single Lean process.

Lake elaborates one file per `lean` process, paying the full
`import Mathlib` cost (~7s warm, 1.7GB RSS) for every file, and running
K processes at once multiplies RSS (7GB+ each with OAI deps loaded),
which thrashes on memory-constrained machines. This tool imports the
base modules once, then elaborates each file with a manual command loop
(fresh parser state, fresh command state with macro scopes reset,
environment threaded through), in topological order of the given files'
imports. New constants per file are collected by environment diff, and
can be dumped directly with the embedded lean4export-fast exporter code
(the FastExport namespace below), skipping per-file oleans entirely.

Elaboration is forced synchronous (see the opts note in main): both
async variants tried lose auxiliary declarations generated inside async
tasks (match splitters / equation lemmas do not merge back into the
main environment line), yielding exports that reference undeclared
constants. Synchronous manual looping is slower per file than lake's
async per-file jobs but correct on all tested files, and imports the
base modules only once.

Usage (run under `lake env` of the target project so LEAN_PATH finds
the base oleans):
  batch-elab [--root DIR] [--import M1,M2] [--set k=v]...
             [--dump-consts FILE] [--export] [DEPFILE...] [-- ROOTFILE...]
Options:
  --root DIR     module names are paths relative to DIR (default ".")
  --import LIST  comma-separated base modules to import once (e.g. Mathlib)
  --set k=v      set a Bool/string option for elaboration (repeatable)
  --dump-consts  also write collected constant names (one per line) to FILE
  --export       dump collected constants as NDJSON to stdout (fast exporter)
Files after `--` are export roots; files before it are dependencies that
are elaborated (for environment) but not exported as roots. Without
`--`, all files are roots. Files are topologically sorted by their
imports among the given set. Imports outside the base+given set only
warn (they must be available via LEAN_PATH or elaboration will fail).
For parallel sharding across processes, see scripts/batch-elab.py and
scripts/merge-ndjson.
-/
import Lean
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


open Lean

namespace BatchElab

def moduleNameOfPath (root : String) (path : String) : Name := Id.run do
  let mut p := path
  if root != "." && root != "" then
    if p.startsWith (root ++ "/") then
      p := (p.drop (root.length + 1)).toString
    else if p == root then
      p := ""
  if p.startsWith "./" then
    p := (p.drop 2).toString
  if p.endsWith ".lean" then
    p := (p.dropEnd 5).toString
  let parts := p.splitOn "/"
  let mut n : Name := .anonymous
  for part in parts do
    if !part.isEmpty then
      n := .str n part
  return n

def parseBoolOpt (s : String) : Bool :=
  s == "true" || s == "1" || s == "yes"

partial def elabFile (traceCmds : Bool) (path : String) (modName : Name) (env : Environment)
    (opts : Options) : IO (Environment × Nat) := do
  let src ← IO.FS.readFile path
  let ictx := Parser.mkInputContext src path
  let (_header, pstate0, hmsgs) ← Parser.parseHeader ictx
  let mut cmdState := Elab.Command.mkState (env.setMainModule modName) hmsgs opts
  let mut mps := pstate0
  let mut ncmds : Nat := 0
  let mut done := false
  while !done do
    let scope := cmdState.scopes.head!
    let pmctx : Parser.ParserModuleContext :=
      { env := cmdState.env, options := scope.opts,
        currNamespace := scope.currNamespace, openDecls := scope.openDecls }
    let cmdPos := mps.pos
    let (stx, mps', msgs') := Parser.parseCommand ictx pmctx mps cmdState.messages
    mps := mps'
    cmdState := { cmdState with messages := msgs' }
    if traceCmds then
      let tnow ← IO.monoMsNow
      IO.eprintln s!"[trace] {path} cmd#{ncmds} t={tnow} pos={cmdPos} line={ictx.fileMap.toPosition cmdPos} term={Parser.isTerminalCommand stx}"
    if Parser.isTerminalCommand stx then
      done := true
    unless done do
      let ctx : Elab.Command.Context :=
        { cmdPos := cmdPos
          fileName := path
          fileMap := ictx.fileMap
          snap? := none
          cancelTk? := none }
      let res : Except Exception (Unit × Elab.Command.State) ←
        EIO.toIO' (((Elab.Command.elabCommandTopLevel stx #[]) ctx).run cmdState)
      match res with
      | .error e =>
        let emsg ← e.toMessageData.toString
        throw (IO.userError s!"{path}: internal elaboration error: {emsg}")
      | .ok (_, cmdState') =>
        cmdState := cmdState'
      -- Join async linter/tactic snapshot tasks from this command so they
      -- do not accumulate (and deadlock/quadratic-wait) across commands.
      for t in cmdState.snapshotTasks do
        let _ := t.task.get
      cmdState := { cmdState with snapshotTasks := #[] }
      ncmds := ncmds + 1
  if traceCmds then
    IO.eprintln s!"[trace] {path} loop done cmds={ncmds}"
  if cmdState.messages.hasErrors then
    let mut out : Array String := #[]
    for msg in cmdState.messages.toArray do
      if msg.severity == .error then
        out := out.push (← msg.toString)
    throw (IO.userError (s!"{path}: elaboration failed:\n" ++ "\n".intercalate out.toList))
  return (cmdState.env, ncmds)

def topoSort (files : Array String) (root : String)
    (deps : NameMap (Array Name)) : IO (Array (Name × String)) := do
  let modOf : NameMap String := Id.run do
    let mut m : NameMap String := {}
    for f in files do
      m := m.insert (moduleNameOfPath root f) f
    return m
  let mut indeg : NameMap Nat := {}
  let mut dependents : NameMap (Array Name) := {}
  for f in files do
    let mn := moduleNameOfPath root f
    let ds := (deps.get? mn).getD #[]
    let mut cnt := 0
    for d in ds do
      if modOf.contains d then
        cnt := cnt + 1
        dependents := dependents.insert d ((dependents.get? d).getD #[] |>.push mn)
    indeg := indeg.insert mn cnt
  let mut ready : Array Name := #[]
  for f in files do
    let mn := moduleNameOfPath root f
    if (indeg.get? mn).getD 0 == 0 then
      ready := ready.push mn
  let mut out : Array (Name × String) := #[]
  let mut remaining := files.size
  while remaining > 0 do
    if ready.isEmpty then
      throw (IO.userError "batch-elab: import cycle among given files")
    ready := ready.qsort (fun a b => a.toString < b.toString)
    let mn := (ready[0]?).get!
    ready := ready.extract 1 ready.size
    out := out.push (mn, (modOf.get? mn).get!)
    remaining := remaining - 1
    for dep in (dependents.get? mn).getD #[] do
      let c := (indeg.get? dep).getD 0 - 1
      indeg := indeg.insert dep c
      if c == 0 then
        ready := ready.push dep
  return out

def fileImports (path : String) : IO (Array Name) := do
  let src ← IO.FS.readFile path
  let ictx := Parser.mkInputContext src path
  let (header, _, _) ← Parser.parseHeader ictx
  return (Elab.headerToImports header).map (·.module)

def optsSetBool (opts : Options) (name : String) (val : String) : Options :=
  if val == "true" || val == "false" || val == "1" || val == "0" then
    opts.setBool (String.toName name) (parseBoolOpt val)
  else
    opts.set (String.toName name) val

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut root := "."
  let mut baseImports : Array Import := #[]
  let mut baseImportNames : Array Name := #[]
  let mut opts : Options := {}
  let mut dumpConstsPath : Option String := none
  let mut doExport := false
  let mut files : Array String := #[]
  let mut inRoots := false
  let mut rootFiles : Array String := #[]
  let mut i := 0
  let arr := args.toArray
  while i < arr.size do
    let a := arr[i]!
    match a with
    | "--root" =>
      root := arr[i+1]!
      i := i + 2
    | "--import" =>
      for m in arr[i+1]!.splitOn "," do
        if !m.isEmpty then
          let nm := Syntax.decodeNameLit ("`" ++ m) |>.get!
          baseImports := baseImports.push { module := nm }
          baseImportNames := baseImportNames.push nm
      i := i + 2
    | "--set" =>
      let kv := arr[i+1]!.splitOn "="
      match kv with
      | [k, v] => opts := optsSetBool opts k v
      | _ => throw (IO.userError s!"--set expects k=v, got {arr[i+1]!}")
      i := i + 2
    | "--dump-consts" =>
      dumpConstsPath := some arr[i+1]!
      i := i + 2
    | "--export" =>
      doExport := true
      i := i + 1
    | "--" =>
      inRoots := true
      i := i + 1
    | _ =>
      files := files.push a
      if inRoots then
        rootFiles := rootFiles.push a
      i := i + 1
  -- Force synchronous elaboration in the manual loop: with async enabled,
  -- auxiliary declarations added inside async tasks (match splitters,
  -- equation lemmas) do not merge back into the main command-state
  -- environment, producing exports that reference undeclared constants
  -- (susz rule-p violations). The drain below is then a no-op.
  opts := opts.setBool `Elab.async false
  -- topological order from given files' imports
  let mut deps : NameMap (Array Name) := {}
  for f in files do
    let mn := moduleNameOfPath root f
    deps := deps.insert mn (← fileImports f)
  let ordered ← topoSort files root deps
  let givenMods : NameSet := Id.run do
    let mut s : NameSet := {}
    for (mn, _) in ordered do
      s := s.insert mn
    return s
  for (mn, f) in ordered do
    for imp in (deps.get? mn).getD #[] do
      unless imp == `Init || givenMods.contains imp || baseImportNames.contains imp do
        IO.eprintln s!"warning: {f} imports {imp}, not in base/given set"
  let traceCmds ← (IO.getEnv "BATCH_TRACE").map (·.isSome)
  unsafe Lean.enableInitializersExecution
  let t0 ← IO.monoMsNow
  let env0 ← importModules (loadExts := true) (level := .private) baseImports opts
  let t1 ← IO.monoMsNow
  IO.eprintln s!"[batch] imported {baseImportNames.size} base module(s) in {t1 - t0}ms"
  let mut env := env0
  let mut known : NameSet := {}
  for (name, _) in env0.constants.toList do
    known := known.insert name
  let mut collected : Array Name := #[]
  let mut collectedRoots : Array Name := #[]
  let rootSet : Std.HashSet String := Id.run do
    let mut s : Std.HashSet String := {}
    for f in rootFiles do
      s := s.insert f
    return s
  for (mn, f) in ordered do
    let ft0 ← IO.monoMsNow
    let (env', ncmds) ← elabFile traceCmds f mn env opts
    env := env'
    let mut added := 0
    let isRootFile := rootFiles.isEmpty || rootSet.contains f
    for (name, _) in env.constants.toList do
      unless known.contains name do
        known := known.insert name
        collected := collected.push name
        if isRootFile then
          collectedRoots := collectedRoots.push name
        added := added + 1
    let ft1 ← IO.monoMsNow
    IO.eprintln s!"[batch] {f}: {ncmds} commands, +{added} consts, {ft1 - ft0}ms"
  let t2 ← IO.monoMsNow
  let exportConsts := if rootFiles.isEmpty then collected else collectedRoots
  IO.eprintln s!"[batch] elaborated {ordered.size} files, {collected.size} new constants ({exportConsts.size} export roots), total {t2 - t0}ms (import {t1 - t0}ms)"
  if let some p := dumpConstsPath then
    let mut content : String := ""
    for c in exportConsts do
      content := content ++ c.toString ++ "\n"
    IO.FS.writeFile p content
  if doExport then
    FastExport.M.run env do
      let _ ← FastExport.initState env []
      FastExport.dumpMetadata
      for c in exportConsts do
        FastExport.dumpConstant c
      FastExport.flushOut

end BatchElab

open BatchElab

def main (args : List String) : IO Unit := do
  try
    BatchElab.main args
  catch e =>
    IO.eprintln s!"batch-elab: {e}"
    IO.Process.exit 1
