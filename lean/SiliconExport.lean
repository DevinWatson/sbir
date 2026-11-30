/-
  SiliconExport (`silicon-export`)
  Lean 4.37 CLI that loads a compiled module into an `Environment` and exports
  the transitive closure of root declarations (and/or all declarations under
  `--all-in-prefix <Prefix>`) to `lean4export` v3.1.0 NDJSON.

  Usage:
    silicon-export <ModuleName> <RootName1[,RootName2,...]> <out.ndjson> [--all-in-prefix <Prefix>]
-/

import Lean.Environment
import Lean.Util.Path
import SiliconIR.Spine.ExportNdjson

open Lean SiliconIR.Spine

private def parseDottedName (s : String) : Name :=
  if s.isEmpty then .anonymous
  else (s.splitOn ".").foldl (init := .anonymous) fun acc part =>
    if part.isEmpty then acc else Name.str acc part

private def parseArgs (args : List String) : Except String (Name × Array Name × System.FilePath × Option Name) := do
  let mut pos : Array String := #[]
  let mut prefixOpt : Option Name := none
  let mut i := 0
  let arr := args.toArray
  while i < arr.size do
    let arg := arr[i]!
    if arg == "--all-in-prefix" then
      if i + 1 >= arr.size then
        throw "missing argument after --all-in-prefix"
      prefixOpt := some (parseDottedName arr[i + 1]!)
      i := i + 2
    else
      pos := pos.push arg
      i := i + 1
  if pos.size != 3 then
    throw "usage: silicon-export <ModuleName> <RootName1[,RootName2,...]> <out.ndjson> [--all-in-prefix <Prefix>]"
  let modName := parseDottedName pos[0]!
  let rootsStr := pos[1]!
  let roots :=
    if rootsStr == "-" || rootsStr.isEmpty then #[]
    else (rootsStr.splitOn ",").toArray.filterMap fun s =>
      if s.isEmpty then none else some (parseDottedName s)
  let outPath : System.FilePath := pos[2]!
  return (modName, roots, outPath, prefixOpt)

def main (args : List String) : IO Unit := do
  let (modName, baseRoots, outPath, prefixOpt) ← IO.ofExcept (parseArgs args)
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := modName }] {}

  let mut roots := baseRoots
  if let some pref := prefixOpt then
    let extra := env.constants.fold (init := #[]) fun acc n _ =>
      if pref.isPrefixOf n && !n.isInternal then acc.push n else acc
    roots := roots ++ extra

  if roots.isEmpty then
    throw <| IO.userError "no root declarations specified or matched"

  let lines ← IO.ofExcept (exportNdjsonLines env roots)
  if let some parent := outPath.parent then
    if !parent.toString.isEmpty then
      IO.FS.createDirAll parent
  IO.FS.writeFile outPath (String.intercalate "\n" lines.toList ++ "\n")
  IO.println s!"Exported {roots.size} root(s) -> {lines.size} NDJSON lines to {outPath}"
