/-
  SiliconInitBench — Lean 4.37 CLI that loads Lean's real `Init` environment,
  runs `SiliconIR.Lower.InitCorpus.runInitCorpus`, emits `<name>.sbir` + `manifest.json`,
  and prints exact summary counts.
-/

import Lean.Environment
import Lean.Util.Path
import SiliconIR.Lower.InitCorpus

open Lean SiliconIR.Lower.InitCorpus

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let outDir := args.headD "init_corpus_out"
  let maxLowered := match args.drop 1 |>.head? with
    | some s => s.toNat?.getD 150
    | none => 150

  let env ← importModules #[{ module := `Init }] {}
  let res ← runInitCorpus env outDir maxLowered

  let mut numThm := 0
  let mut numDef := 0
  let mut numInd := 0
  let mut totalBytes := 0
  for e in res.lowered do
    totalBytes := totalBytes + e.bytes
    if e.kind == "theorem" then numThm := numThm + 1
    else if e.kind == "definition" then numDef := numDef + 1
    else if e.kind == "inductive" then numInd := numInd + 1

  IO.println s!"InitCorpus complete: scanned={res.totalScanned}, lowered={res.lowered.size} (inductive={numInd}, theorem={numThm}, definition={numDef}), total_bytes={totalBytes}"
  for (r, c) in res.skipReasons do
    IO.println s!"  skipped[{r}]: {c}"
