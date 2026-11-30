/-
  SiliconHammerShrink — Layer 2 Automated Proof Compressor CLI (`silicon-hammer-shrink`)
  Usage:
    silicon-hammer-shrink <ModuleName> <SourceLeanPath> --out-lean <OutLeanPath> --report <ReportJsonPath>
-/

import SiliconIR.Pipeline.HammerShrink

open Lean SiliconIR.Pipeline

private def usage : String :=
  "Usage: silicon-hammer-shrink <ModuleName> <SourceLeanPath> --out-lean <OutLeanPath> --report <ReportJsonPath>"

private def ensureParentDir (path : System.FilePath) : IO Unit := do
  if let some parent := path.parent then
    if parent.toString != "" && parent.toString != "." then
      IO.FS.createDirAll parent

private def parseModuleName (s : String) : Name :=
  s.splitOn "." |>.foldl (fun acc part => Name.str acc part) Name.anonymous

unsafe def main (args : List String) : IO UInt32 := do
  enableInitializersExecution
  match args with
  | [modStr, srcPath, "--out-lean", outPath, "--report", reportPath] =>
    let modName := parseModuleName modStr
    let report ← runHammerShrink modName srcPath outPath
    ensureParentDir reportPath
    IO.FS.writeFile reportPath report.toJson.pretty
    IO.println s!"silicon-hammer-shrink: {report.moduleName}"
    IO.println s!"  theorems: {report.shrunkTheorems}/{report.totalTheorems} shrunk ({report.keptTheorems} kept)"
    IO.println s!"  lines:    {report.originalLines} -> {report.shrunkLines} (saved {report.linesSaved}, {report.pctSaved})"
    IO.println s!"  out-lean: {outPath}"
    IO.println s!"  report:   {reportPath}"
    return 0
  | _ =>
    IO.eprintln usage
    return 1
