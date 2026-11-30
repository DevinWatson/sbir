/-
  SiliconPipeline — Lean 4.37 Industrial Compiler Pipeline CLI (`silicon-pipeline`)
  Subcommands:
    symgraph <out.json>
    freeze-prof <out.sbprof.json>
    diff-prof <old.sbprof.json> <new.sbprof.json>
    emit-stubs <out_dir>
    self-test
-/

import Lean.Environment
import Lean.Util.Path
import Lean.Data.Json
import SiliconIR.Pipeline

open Lean SiliconIR.Pipeline

private def loadSiliconIREnv : IO Environment := do
  initSearchPath (← findSysroot)
  importModules #[{ module := `SiliconIR }] {}

private def ensureParentDir (path : System.FilePath) : IO Unit := do
  if let some parent := path.parent then
    if parent.toString != "" && parent.toString != "." then
      IO.FS.createDirAll parent

private def runSymGraph (outPath : String) : IO UInt32 := do
  let env ← loadSiliconIREnv
  let graph := extractSymGraph env `SiliconIR
  ensureParentDir outPath
  IO.FS.writeFile outPath graph.toJsonString
  IO.println s!"symgraph: wrote {graph.nodes.size} symbols under `SiliconIR` to {outPath}"
  return 0

private def runFreezeProf (outPath : String) : IO UInt32 := do
  let env ← loadSiliconIREnv
  let prof := extractElabProfile env `SiliconIR
  ensureParentDir outPath
  IO.FS.writeFile outPath prof.toJsonString
  IO.println s!"freeze-prof: wrote {prof.signatures.size} signatures, {prof.simpLemmas.size} @[simp] lemmas, {prof.instances.size} instances to {outPath}"
  return 0

private def loadProfile (path : String) : IO ElabProfile := do
  let raw ← IO.FS.readFile path
  let json ← IO.ofExcept (Json.parse raw)
  IO.ofExcept (ElabProfile.fromJson? json)

private def runDiffProf (oldPath newPath : String) : IO UInt32 := do
  let oldProf ← loadProfile oldPath
  let newProf ← loadProfile newPath
  let violations := diffProfiles oldProf newProf
  if violations.isEmpty then
    IO.println s!"diff-prof: OK ({oldProf.signatures.size} -> {newProf.signatures.size} signatures, {oldProf.simpLemmas.size} -> {newProf.simpLemmas.size} @[simp], {oldProf.instances.size} -> {newProf.instances.size} instances)"
    return 0
  else
    IO.eprintln s!"diff-prof: {violations.length} BREAKING contract violation(s):"
    for v in violations do
      IO.eprintln s!"  - {v}"
    return 1

private def runEmitStubs (outDir : String) : IO UInt32 := do
  let env ← loadSiliconIREnv
  let stubs ← generateHeaderStubs env `SiliconIR
  IO.FS.createDirAll outDir
  let outPath := System.FilePath.mk outDir / "SiliconIR_stubs.lean"
  let content := renderStubModule `SiliconIR stubs
  IO.FS.writeFile outPath content
  IO.println s!"emit-stubs: wrote {stubs.size} theorem stubs to {outPath}"
  return 0

private def runSelfTest : IO UInt32 := do
  let env ← loadSiliconIREnv

  -- 1. SymGraph check
  let graph := extractSymGraph env `SiliconIR
  if graph.nodes.isEmpty then
    IO.eprintln "SELF-TEST FAILED: SymGraph extracted 0 symbols under `SiliconIR`"
    return 1
  let graphJson := graph.toJsonString
  match Json.parse graphJson with
  | .error e =>
    IO.eprintln s!"SELF-TEST FAILED: SymGraph emitted invalid JSON: {e}"
    return 1
  | .ok _ => pure ()
  IO.println s!"[1/5] SymGraph OK: {graph.nodes.size} symbols indexed deterministically"

  -- 2. ElabProfile freeze + roundtrip JSON check
  let prof := extractElabProfile env `SiliconIR
  if prof.signatures.isEmpty then
    IO.eprintln "SELF-TEST FAILED: ElabProfile extracted 0 signatures"
    return 1
  let parsedProf ← IO.ofExcept <| (Json.parse prof.toJsonString >>= ElabProfile.fromJson?)
  let idDiff := diffProfiles prof parsedProf
  if !idDiff.isEmpty then
    IO.eprintln s!"SELF-TEST FAILED: identical profile diff reported violations: {idDiff}"
    return 1
  IO.println s!"[2/5] ElabProfile OK: {prof.signatures.size} signatures, {prof.simpLemmas.size} @[simp] lemmas, {prof.instances.size} instances (identical diff = 0 violations)"

  -- 3. Mutate profile: drop a @[simp] lemma (if present) or signature and verify diffProfiles catches it
  let mutBase : ElabProfile :=
    if prof.simpLemmas.isEmpty then
      { prof with simpLemmas := #["SiliconIR.Synthetic.simp_lemma_fixture"] }
    else
      prof
  let mutDropped : ElabProfile := {
    mutBase with
      simpLemmas := mutBase.simpLemmas.pop
      signatures := mutBase.signatures.pop
  }
  let mutViolations := diffProfiles mutBase mutDropped
  if mutViolations.isEmpty then
    IO.eprintln "SELF-TEST FAILED: diffProfiles failed to catch deleted @[simp]/signature!"
    return 1
  IO.println s!"[3/5] diff-prof mutation check OK: caught {mutViolations.length} breaking violation(s)"

  -- 4. HeaderStub generation check
  let stubs ← generateHeaderStubs env `SiliconIR
  if stubs.isEmpty then
    IO.eprintln "SELF-TEST FAILED: generateHeaderStubs produced 0 theorem stubs"
    return 1
  let stubMod := renderStubModule `SiliconIR stubs
  if (stubMod.splitOn "-- HEADER_STUB_DO_NOT_CERTIFY").length <= 1 then
    IO.eprintln "SELF-TEST FAILED: stub module missing HEADER_STUB_DO_NOT_CERTIFY banner"
    return 1
  IO.println s!"[4/5] HeaderStub OK: generated {stubs.size} theorem stubs with HEADER_STUB_DO_NOT_CERTIFY banner"

  -- 5. PolicyGate TCB non-leak check against sorryAx stub
  match verifyPolicyGateRejectsSorryStub env with
  | .error e =>
    IO.eprintln s!"SELF-TEST FAILED: {e}"
    return 1
  | .ok msg =>
    IO.println s!"[5/5] TCB Non-Leak OK: {msg}"

  IO.println "ALL 5 SILICON-PIPELINE SELF-TESTS PASSED"
  return 0

private def usage : String :=
  "Usage: silicon-pipeline <command> [args]\n" ++
  "Commands:\n" ++
  "  symgraph <out.json>\n" ++
  "  freeze-prof <out.sbprof.json>\n" ++
  "  diff-prof <old.sbprof.json> <new.sbprof.json>\n" ++
  "  emit-stubs <out_dir>\n" ++
  "  self-test\n"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["symgraph", outPath] => runSymGraph outPath
  | ["freeze-prof", outPath] => runFreezeProf outPath
  | ["diff-prof", oldPath, newPath] => runDiffProf oldPath newPath
  | ["emit-stubs", outDir] => runEmitStubs outDir
  | ["self-test"] => runSelfTest
  | _ =>
    IO.eprintln usage
    return 1
