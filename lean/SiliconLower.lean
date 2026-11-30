/-
  SiliconLower — Lean 4.37 CLI that loads elaborated `.olean` environments,
  runs `PolicyGate`, strips `EnvExtension`/presentation into `.sbview`, lowers
  declarations into Core `.sbir` binary certificates, and proves alpha-invariance.
-/

import Lean.Environment
import Lean.Util.Path
import SiliconIR.Lower.StripEnv
import SiliconIR.Examples.LowerTargets

open Lean SiliconIR.Lower

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let outDir := args.headD "lean_lower_out"
  IO.FS.createDirAll outDir

  let env ← importModules #[{ module := `SiliconIR.Examples.LowerTargets }] {}

  -- 1. Lower `propIdA`/`propIdB` AND `impTransA`/`impTransB` (exercises `T_APP` + `S_INST`!)
  --    and verify BIT-IDENTICAL `.sbir` core bytes for both alpha-equivalent pairs!
  let (sbirA, viewA) ← IO.ofExcept <| lowerDeclToSbir env ``SiliconIR.Examples.LowerTargets.propIdA
  let (sbirB, viewB) ← IO.ofExcept <| lowerDeclToSbir env ``SiliconIR.Examples.LowerTargets.propIdB
  if sbirA != sbirB then
    throw <| IO.userError "ALPHA-INVARIANCE FAILED: propIdA and propIdB produced different .sbir bytes!"
  if viewA == viewB then
    throw <| IO.userError "SIDECAR CHECK FAILED: propIdA and propIdB should have different .sbview metadata!"

  let (impA, impViewA) ← IO.ofExcept <| lowerDeclToSbir env ``SiliconIR.Examples.LowerTargets.impTransA
  let (impB, impViewB) ← IO.ofExcept <| lowerDeclToSbir env ``SiliconIR.Examples.LowerTargets.impTransB
  if impA != impB then
    throw <| IO.userError "ALPHA-INVARIANCE FAILED: impTransA and impTransB produced different .sbir bytes!"
  if impViewA == impViewB then
    throw <| IO.userError "SIDECAR CHECK FAILED: impTransA and impTransB should have different .sbview!"

  -- 2. Lower universe-polymorphic `polyId` and inductive declarations `MyBool`, `MyAnd`!
  let (polyBytes, polyView) ← IO.ofExcept <| lowerDeclToSbir env ``SiliconIR.Examples.LowerTargets.polyId
  let (boolBytes, boolView) ← IO.ofExcept <| lowerDeclToSbir env ``SiliconIR.Examples.LowerTargets.MyBool
  let (andBytes, andView) ← IO.ofExcept <| lowerDeclToSbir env ``SiliconIR.Examples.LowerTargets.MyAnd

  IO.FS.writeBinFile s!"{outDir}/propIdA.sbir" sbirA
  IO.FS.writeFile s!"{outDir}/propIdA.sbview" viewA
  IO.FS.writeBinFile s!"{outDir}/propIdB.sbir" sbirB
  IO.FS.writeFile s!"{outDir}/propIdB.sbview" viewB
  IO.FS.writeBinFile s!"{outDir}/impTransA.sbir" impA
  IO.FS.writeFile s!"{outDir}/impTransA.sbview" impViewA
  IO.FS.writeBinFile s!"{outDir}/impTransB.sbir" impB
  IO.FS.writeFile s!"{outDir}/impTransB.sbview" impViewB
  IO.FS.writeBinFile s!"{outDir}/polyId.sbir" polyBytes
  IO.FS.writeFile s!"{outDir}/polyId.sbview" polyView
  IO.FS.writeBinFile s!"{outDir}/MyBool.sbir" boolBytes
  IO.FS.writeFile s!"{outDir}/MyBool.sbview" boolView
  IO.FS.writeBinFile s!"{outDir}/MyAnd.sbir" andBytes
  IO.FS.writeFile s!"{outDir}/MyAnd.sbview" andView

  -- 3. Verify `PolicyGate` rejects `badNativeDecide` specifically for its forbidden native_decide axiom!
  match lowerDeclToSbir env ``SiliconIR.Examples.LowerTargets.badNativeDecide with
  | .ok _ =>
    throw <| IO.userError "POLICY GATE FAILED: badNativeDecide (native_decide) was NOT rejected!"
  | .error msg =>
    if (msg.splitOn "forbidden axiom").length <= 1 then
      throw <| IO.userError s!"POLICY GATE FAILED: expected forbidden axiom error, got: {msg}"
    IO.println s!"PolicyGate correctly refused badNativeDecide: {msg}"

  IO.println s!"Alpha-invariance PASSED: propId ({sbirA.size} B), impTrans ({impA.size} B); lowered polyId ({polyBytes.size} B), MyBool ({boolBytes.size} B), MyAnd ({andBytes.size} B)."
