/-
  SiliconIR.Pipeline.HammerShrink
  Layer 2 Automated Proof Compressor & Kernel-Verified 1-Line Hammer Cascade.
  Loads a compiled Lean 4.37 module + its `.lean` source file, tests a fast
  deterministic 1-line tactic cascade against each theorem's exact elaborated
  `ConstantInfo.type` with a tight heartbeat budget, verifies every winning proof
  term through the Lean 4 kernel AND `SiliconIR.Lower.PolicyGate` (zero `sorryAx`,
  zero `ofReduceBool`, zero `native_decide`, zero `trustCompiler`), and rewrites
  multi-line proof bodies to `:= by <winning_tactic>` when strictly shorter.
-/

import Lean.Environment
import Lean.Data.Json
import Lean.Parser.Module
import Lean.Elab.Term
import Lean.Elab.Tactic
import Lean.Elab.SyntheticMVars
import Lean.Meta.Check
import Lean.DeclarationRange
import SiliconIR.Lower.PolicyGate

namespace SiliconIR.Pipeline

open Lean Elab Term Meta

/-- Ordered 1-line hammer tactics (fastest & cleanest first). -/
def hammerCandidates : Array String := #[
  "rfl",
  "trivial",
  "omega",
  "simp",
  "grind",
  "simp_all",
  "intros; rfl",
  "intros; omega",
  "intros; simp",
  "intros; grind",
  "decide"
]

/-- Per-theorem compression result for JSON reporting. -/
structure TheoremShrinkReport where
  name : String
  startLine : Nat
  endLine : Nat
  originalLines : Nat
  shrunkLines : Nat
  linesSaved : Nat
  status : String          -- "shrunk" | "kept_original"
  winningTactic : Option String
  deriving Inhabited, Repr

def TheoremShrinkReport.toJson (r : TheoremShrinkReport) : Json :=
  Json.mkObj [
    ("name", Json.str r.name),
    ("start_line", Json.num r.startLine),
    ("end_line", Json.num r.endLine),
    ("original_lines", Json.num r.originalLines),
    ("shrunk_lines", Json.num r.shrunkLines),
    ("lines_saved", Json.num r.linesSaved),
    ("status", Json.str r.status),
    ("winning_tactic", match r.winningTactic with | some t => Json.str t | none => Json.null)
  ]

/-- Aggregate compression report written to `--report <report.json>`. -/
structure HammerShrinkReport where
  moduleName : String
  sourcePath : String
  outPath : String
  totalTheorems : Nat
  shrunkTheorems : Nat
  keptTheorems : Nat
  originalLines : Nat
  shrunkLines : Nat
  linesSaved : Nat
  pctSaved : String
  tacticWins : Array (String × Nat)
  theorems : Array TheoremShrinkReport
  deriving Inhabited, Repr

def HammerShrinkReport.toJson (r : HammerShrinkReport) : Json :=
  let winsObj := Json.mkObj (r.tacticWins.toList.map fun (k, v) => (k, Json.num v))
  Json.mkObj [
    ("module", Json.str r.moduleName),
    ("source_path", Json.str r.sourcePath),
    ("out_path", Json.str r.outPath),
    ("total_theorems", Json.num r.totalTheorems),
    ("shrunk_theorems", Json.num r.shrunkTheorems),
    ("kept_theorems", Json.num r.keptTheorems),
    ("original_lines", Json.num r.originalLines),
    ("shrunk_lines", Json.num r.shrunkLines),
    ("lines_saved", Json.num r.linesSaved),
    ("pct_saved", Json.str r.pctSaved),
    ("tactic_wins", winsObj),
    ("theorems", Json.arr (r.theorems.map TheoremShrinkReport.toJson))
  ]

/-- Parsed theorem span from `.lean` source syntax. -/
private structure ParsedTheoremSpan where
  shortName : Name
  declStartPos : String.Pos.Raw
  declEndPos : String.Pos.Raw
  valStartPos : String.Pos.Raw
  valEndPos : String.Pos.Raw
  deriving Inhabited

/-- Recursively extract `theorem` declaration spans from a parsed command `Syntax`. -/
private partial def collectTheoremSpans (stx : Syntax) (acc : Array ParsedTheoremSpan) :
    Array ParsedTheoremSpan := Id.run do
  if stx.getKind == ``Lean.Parser.Command.declaration then
    let decl := stx[1]
    if decl.getKind == ``Lean.Parser.Command.theorem then
      let declId := decl[1]
      let identStx := declId[0]
      let shortName := identStx.getId
      let declVal := decl[3]
      match stx.getPos?, stx.getTailPos?, declVal.getPos?, declVal.getTailPos? with
      | some ds, some de, some vs, some ve =>
        return acc.push {
          shortName := shortName
          declStartPos := ds
          declEndPos := de
          valStartPos := vs
          valEndPos := ve
        }
      | _, _, _, _ => return acc
    else
      return acc
  else
    let mut out := acc
    for arg in stx.getArgs do
      out := collectTheoremSpans arg out
    return out

/-- Parse all top-level commands in a `.lean` source string and collect theorem spans. -/
private def parseSourceTheorems (env : Environment) (src : String) (fileName : String) :
    IO (FileMap × Array ParsedTheoremSpan) := do
  let inputCtx := Parser.mkInputContext src fileName
  let (_, mps, msgs) ← Parser.parseHeader inputCtx
  let pmctx : Parser.ParserModuleContext := { env := env, options := {} }
  let mut state := mps
  let mut messages := msgs
  let mut spans : Array ParsedTheoremSpan := #[]
  while !inputCtx.atEnd state.pos do
    let prevPos := state.pos
    let (cmd, nextState, nextMsgs) := Parser.parseCommand inputCtx pmctx state messages
    state := nextState
    messages := nextMsgs
    if Parser.isTerminalCommand cmd then
      break
    spans := collectTheoremSpans cmd spans
    if state.pos == prevPos then
      break
  return (inputCtx.fileMap, spans)

private def isHelperInternalName (n : Name) : Bool :=
  let s := n.toString
  (s.splitOn "._proof_").length > 1 ||
  (s.splitOn "._simp_").length > 1 ||
  (s.splitOn "._unary").length > 1 ||
  (s.splitOn "._sunfold").length > 1 ||
  (s.splitOn "._match_").length > 1 ||
  (s.splitOn "._lambda_").length > 1

private def hasNameSuffix (fullName shortName : Name) : Bool :=
  let fullParts := fullName.components
  let shortParts := shortName.components
  if shortParts.isEmpty || shortParts.length > fullParts.length then
    false
  else
    fullParts.drop (fullParts.length - shortParts.length) == shortParts

/-- Match a parsed source theorem span to its elaborated `(Name, TheoremVal)` in `env`. -/
private def matchEnvTheorem
    (fileMap : FileMap)
    (span : ParsedTheoremSpan)
    (envThms : Array (Name × TheoremVal × Option DeclarationRanges)) :
    Option (Name × TheoremVal) := Id.run do
  let srcStartLine := (fileMap.toPosition span.declStartPos).line
  let srcEndLine := (fileMap.toPosition span.declEndPos).line
  -- 1. Prefer exact declaration-range + suffix match
  for (n, tv, rangesOpt) in envThms do
    if hasNameSuffix n span.shortName then
      if let some ranges := rangesOpt then
        let r := ranges.range
        if r.pos.line >= srcStartLine && r.pos.line <= srcEndLine &&
           r.endPos.line <= srcEndLine + 1 then
          return some (n, tv)
  -- 2. Fallback: unique suffix match
  let mut candidates : Array (Name × TheoremVal) := #[]
  for (n, tv, _) in envThms do
    if hasNameSuffix n span.shortName then
      candidates := candidates.push (n, tv)
  if candidates.size == 1 then
    return candidates[0]?
  return none

/-- Try a single 1-line tactic string against `tv.type` in a fresh `CoreM`/`TermElabM`
    sandbox with `maxHeartbeats := 50000`, verifying:
      1. Full elaboration with zero errors and zero remaining metavariables.
      2. Lean 4 kernel acceptance (`Lean.addDecl` on a scratch `Environment`).
      3. `SiliconIR.Lower.PolicyGate` (`collectClosureAndAudit`) passes with zero
         forbidden/non-standard axioms. -/
private def tryHammerTactic
    (env : Environment)
    (tv : TheoremVal)
    (tacStr : String)
    (heartbeatBudget : Nat := 50000) : IO Bool := do
  let stx ← match Parser.runParserCategory env `term ("by " ++ tacStr) "<hammer>" with
    | .ok s => pure s
    | .error _ => return false
  let opts := maxHeartbeats.set Options.empty heartbeatBudget
  let maxHb := Core.getMaxHeartbeats opts
  let initHb ← IO.getNumHeartbeats
  let ctx : Core.Context := {
    fileName := "<hammer>"
    fileMap := default
    options := opts
    maxHeartbeats := maxHb
    initHeartbeats := initHb
  }
  let st : Core.State := { env := env }
  let act : CoreM Bool := do
    let termAct : TermElabM (Option Expr) :=
      Term.withLevelNames tv.levelParams do
        Meta.forallTelescope tv.type fun fvars body => do
          let val ← Term.elabTerm stx (some body)
          Term.synthesizeSyntheticMVarsNoPostponing
          let val ← instantiateMVars val
          if (← MonadLog.hasErrors) then
            return none
          if val.hasExprMVar || val.hasLevelMVar then
            return none
          let proof ← Meta.mkLambdaFVars fvars val
          return some proof
    let (valOpt, _) ← (termAct.run { errToSorry := false }).run'
    let some val := valOpt
      | return false
    -- Kernel check via scratch declaration
    let checkName : Name := `_SiliconIR.HammerShrink.VerifyCheck
    let decl := Declaration.thmDecl {
      name := checkName
      levelParams := tv.levelParams
      type := tv.type
      value := val
    }
    Lean.addDecl decl
    let axioms ← Lean.collectAxioms checkName
    for ax in axioms do
      if SiliconIR.Lower.isForbiddenAxiomName ax then
        return false
      if !SiliconIR.Lower.standardAxioms.contains ax then
        return false
    return true
  try
    let (ok, _) ← act.toIO ctx st
    return ok
  catch _ =>
    return false

private def formatPctSaved (saved total : Nat) : String :=
  if total == 0 then "0.0%"
  else
    let tenths := (saved * 1000 + total / 2) / total
    s!"{tenths / 10}.{tenths % 10}%"

/-- Compress all eligible multi-line theorems in `sourcePath` using the 1-line
    hammer cascade, writing the shrunken `.lean` to `outPath` and returning the
    structured `HammerShrinkReport`. -/
def runHammerShrink
    (modName : Name)
    (sourcePath : String)
    (outPath : String)
    (heartbeatBudget : Nat := 50000) : IO HammerShrinkReport := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := modName }] {} (loadExts := true)
  let some modIdx := env.getModuleIdx? modName
    | throw <| IO.userError s!"module `{modName}` not found in loaded environment"

  -- Collect all user-written theorems in `modIdx` with their declaration ranges
  let mut envThms : Array (Name × TheoremVal × Option DeclarationRanges) := #[]
  let rangeCtx : Core.Context := { fileName := sourcePath, fileMap := default }
  let rangeSt : Core.State := { env := env }
  for (n, ci) in env.constants.toList do
    if env.getModuleIdxFor? n == some modIdx then
      match ci with
      | .thmInfo tv =>
        if !isHelperInternalName n then
          let (rangesOpt, _) ← Core.CoreM.toIO (Lean.findDeclarationRanges? n) rangeCtx rangeSt
          envThms := envThms.push (n, tv, rangesOpt)
      | _ => pure ()

  let src ← IO.FS.readFile sourcePath
  let (fileMap, spans) ← parseSourceTheorems env src sourcePath

  let mut replacements : Array (String.Pos.Raw × String.Pos.Raw × String) := #[]
  let mut thmReports : Array TheoremShrinkReport := #[]
  let mut tacticCounts : Std.HashMap String Nat := {}
  let mut shrunkCount : Nat := 0
  let mut keptCount : Nat := 0

  for span in spans do
    let startLine := (fileMap.toPosition span.declStartPos).line
    let endLine := (fileMap.toPosition span.declEndPos).line
    let valStartLine := (fileMap.toPosition span.valStartPos).line
    let valEndLine := (fileMap.toPosition span.valEndPos).line
    let origDeclLines := endLine - startLine + 1

    match matchEnvTheorem fileMap span envThms with
    | none =>
      keptCount := keptCount + 1
      thmReports := thmReports.push {
        name := span.shortName.toString
        startLine := startLine
        endLine := endLine
        originalLines := origDeclLines
        shrunkLines := origDeclLines
        linesSaved := 0
        status := "kept_original"
        winningTactic := none
      }
    | some (fullName, tv) =>
      -- Never expand a 1-line proof body into a longer or same-length proof
      if valEndLine <= valStartLine then
        keptCount := keptCount + 1
        thmReports := thmReports.push {
          name := fullName.toString
          startLine := startLine
          endLine := endLine
          originalLines := origDeclLines
          shrunkLines := origDeclLines
          linesSaved := 0
          status := "kept_original"
          winningTactic := none
        }
      else
        let mut winner : Option String := none
        for tac in hammerCandidates do
          if winner.isNone then
            let ok ← tryHammerTactic env tv tac heartbeatBudget
            if ok then
              winner := some tac
        match winner with
        | some tac =>
          let saved := valEndLine - valStartLine
          let newDeclLines := origDeclLines - saved
          shrunkCount := shrunkCount + 1
          let prev := tacticCounts.getD tac 0
          tacticCounts := tacticCounts.insert tac (prev + 1)
          replacements := replacements.push (span.valStartPos, span.valEndPos, s!":= by {tac}")
          thmReports := thmReports.push {
            name := fullName.toString
            startLine := startLine
            endLine := endLine
            originalLines := origDeclLines
            shrunkLines := newDeclLines
            linesSaved := saved
            status := "shrunk"
            winningTactic := some tac
          }
        | none =>
          keptCount := keptCount + 1
          thmReports := thmReports.push {
            name := fullName.toString
            startLine := startLine
            endLine := endLine
            originalLines := origDeclLines
            shrunkLines := origDeclLines
            linesSaved := 0
            status := "kept_original"
            winningTactic := none
          }

  -- Apply replacements from back to front so earlier byte offsets remain valid
  let sortedRepl := replacements.qsort fun a b => a.1.byteIdx > b.1.byteIdx
  let mut outSrc := src
  for (vs, ve, repl) in sortedRepl do
    let prefixStr := String.Pos.Raw.extract outSrc 0 vs
    let suffixStr := String.Pos.Raw.extract outSrc ve outSrc.rawEndPos
    outSrc := prefixStr ++ repl ++ suffixStr

  if let some parent := (System.FilePath.mk outPath).parent then
    if parent.toString != "" && parent.toString != "." then
      IO.FS.createDirAll parent
  IO.FS.writeFile outPath outSrc

  let origFileLines := (src.splitOn "\n").length
  let shrunkFileLines := (outSrc.splitOn "\n").length
  let totalSaved := if origFileLines >= shrunkFileLines then origFileLines - shrunkFileLines else 0
  let winsArr := (tacticCounts.toList.toArray).qsort fun a b => a.1 < b.1

  return {
    moduleName := modName.toString
    sourcePath := sourcePath
    outPath := outPath
    totalTheorems := thmReports.size
    shrunkTheorems := shrunkCount
    keptTheorems := keptCount
    originalLines := origFileLines
    shrunkLines := shrunkFileLines
    linesSaved := totalSaved
    pctSaved := formatPctSaved totalSaved origFileLines
    tacticWins := winsArr
    theorems := thmReports
  }

end SiliconIR.Pipeline
