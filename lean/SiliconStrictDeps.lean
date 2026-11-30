/-
  SiliconStrictDeps (`silicon-strict-deps`)
  Consumer-hardware Lean 4.37 Strict-Deps Import Pruner & Ambient Blast-Radius Analyzer.
  Pure Init-only Lean 4.37 (zero Mathlib, 0 TCB LoC).

  Usage:
    silicon-strict-deps <ModuleName> [--out <out.json>]
-/

import Lean

open Lean

private def parseDottedName (s : String) : Name :=
  if s.isEmpty then .anonymous
  else (s.splitOn ".").foldl (init := .anonymous) fun acc part =>
    if part.isEmpty then acc else Name.str acc part

private def parseArgs (args : List String) : Except String (Name × Option System.FilePath) := do
  let mut pos : Array String := #[]
  let mut outOpt : Option System.FilePath := none
  let mut i := 0
  let arr := args.toArray
  while i < arr.size do
    let arg := arr[i]!
    if arg == "--out" then
      if i + 1 >= arr.size then
        throw "missing argument after --out"
      outOpt := some arr[i + 1]!
      i := i + 2
    else
      pos := pos.push arg
      i := i + 1
  if pos.size != 1 then
    throw "usage: silicon-strict-deps <ModuleName> [--out <out.json>]"
  return (parseDottedName pos[0]!, outOpt)

private def sortNames (names : Array Name) : Array String :=
  let strs := names.map (·.toString)
  strs.qsort (· < ·)

private def findModuleIdx? (env : Environment) (modName : Name) : Option ModuleIdx := Id.run do
  let modNames := env.header.moduleNames
  for i in [:modNames.size] do
    if modNames[i]! == modName then
      return some i
  return none

private def analyzeModule (modName : Name) : IO Json := do
  initSearchPath (← findSysroot)
  let oleanPath ← findOLean modName
  let (modData, _region) ← readModuleData oleanPath
  let mut seenDeclared : NameSet := {}
  let mut declaredImports : Array Name := #[]
  for imp in modData.imports do
    if !seenDeclared.contains imp.module then
      seenDeclared := seenDeclared.insert imp.module
      declaredImports := declaredImports.push imp.module

  let env ← importModules #[{ module := modName }] {} (loadExts := true)
  let targetModIdx? := findModuleIdx? env modName

  let simpState : Meta.SimpTheorems := Meta.simpExtension.getState env
  let instState : Meta.Instances := Meta.instanceExtension.getState env

  let mut totalLoadedConsts : Nat := 0
  let mut ownConsts : Array Name := #[]
  let mut loadedSimp : Nat := 0
  let mut ownSimp : Nat := 0
  let mut loadedInst : Nat := 0
  let mut ownInst : Nat := 0
  let mut loadedSimpOrInst : Nat := 0
  let mut ownSimpOrInst : Nat := 0

  let mut refConstSet : NameSet := {}

  for (name, cinfo) in env.constants do
    totalLoadedConsts := totalLoadedConsts + 1
    let isSimp := simpState.isLemma (.decl name)
    let isInst := instState.instanceNames.contains name
    if isSimp then loadedSimp := loadedSimp + 1
    if isInst then loadedInst := loadedInst + 1
    if isSimp || isInst then loadedSimpOrInst := loadedSimpOrInst + 1

    let isOwn := match targetModIdx?, env.getModuleIdxFor? name with
      | some tidx, some cidx => tidx == cidx
      | _, _ => false

    if isOwn then
      ownConsts := ownConsts.push name
      if isSimp then ownSimp := ownSimp + 1
      if isInst then ownInst := ownInst + 1
      if isSimp || isInst then ownSimpOrInst := ownSimpOrInst + 1

      for dep in cinfo.type.getUsedConstants do
        refConstSet := refConstSet.insert dep
      if let some val := cinfo.value? then
        for dep in val.getUsedConstants do
          refConstSet := refConstSet.insert dep

  let mut usedModSet : NameSet := {}
  let mut refExternalCount : Nat := 0
  for refName in refConstSet do
    match env.getModuleIdxFor? refName with
    | some idx =>
      let defMod := env.header.moduleNames[idx]!
      if defMod != modName then
        refExternalCount := refExternalCount + 1
        usedModSet := usedModSet.insert defMod
    | none => pure ()

  let mut usedDirectImports : Array Name := #[]
  let mut prunableUnusedImports : Array Name := #[]
  let usesInit := usedModSet.any (fun m => (`Init).isPrefixOf m)
  for imp in declaredImports do
    if usedModSet.contains imp || (imp == `Init && usesInit) then
      usedDirectImports := usedDirectImports.push imp
    else
      prunableUnusedImports := prunableUnusedImports.push imp

  let usedDefiningModules := usedModSet.toArray

  let blastRatio : Float :=
    if refConstSet.size == 0 then totalLoadedConsts.toFloat
    else totalLoadedConsts.toFloat / refConstSet.size.toFloat

  return Json.mkObj [
    ("module", Json.str modName.toString),
    ("lean_version", Json.str Lean.versionString),
    ("declared_direct_imports", toJson (declaredImports.map (·.toString))),
    ("actually_used_direct_imports", toJson (sortNames usedDirectImports)),
    ("prunable_unused_imports", toJson (sortNames prunableUnusedImports)),
    ("actually_used_defining_modules", toJson (sortNames usedDefiningModules)),
    ("total_loaded_modules", toJson env.header.moduleNames.size),
    ("total_loaded_env_constants", toJson totalLoadedConsts),
    ("module_own_constants", toJson ownConsts.size),
    ("actually_referenced_constants", toJson refConstSet.size),
    ("actually_referenced_external_constants", toJson refExternalCount),
    ("ambient_blast_radius_ratio", toJson blastRatio),
    ("loaded_simp_decls", toJson loadedSimp),
    ("module_own_simp_decls", toJson ownSimp),
    ("loaded_instance_decls", toJson loadedInst),
    ("module_own_instance_decls", toJson ownInst),
    ("loaded_simp_or_instance_decls", toJson loadedSimpOrInst),
    ("module_own_simp_or_instance_decls", toJson ownSimpOrInst)
  ]

unsafe def main (args : List String) : IO Unit := do
  enableInitializersExecution
  let (modName, outOpt) ← IO.ofExcept (parseArgs args)
  let report ← analyzeModule modName
  let pretty := report.pretty
  if let some outPath := outOpt then
    if let some parent := outPath.parent then
      if !parent.toString.isEmpty then
        IO.FS.createDirAll parent
    IO.FS.writeFile outPath (pretty ++ "\n")
  IO.println pretty
