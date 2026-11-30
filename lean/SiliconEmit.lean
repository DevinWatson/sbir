/-
  SiliconEmit — Lean 4.37 executable demonstrating the full Layer 1 -> Layer 2 -> Layer 3 flow:
  1. Uses untrusted `Float.sqrt 2.0` (Layer 1) to propose an exact `DyadicBall` hint,
     then discards the `Float` completely.
  2. Emits `.sbir` v1 binary certificates directly from Lean 4.37 for:
     - 256-bit `BitString` carry-less multiplication (`lean_bitvec256.sbir`)
     - Float-guided `sqrt(2)` exact `DyadicBall` enclosure (`lean_float_guided_sqrt2.sbir`)
     - Exact 2×2 PD-shift `DyadicBall` positivity (`lean_pd2x2.sbir`)
-/

import SiliconIR

open SiliconIR SiliconIR.EvalVM SiliconIR.Lower SiliconIR.Tactic SiliconIR.Examples

def main (args : List String) : IO Unit := do
  let outDir := args.headD "lean_out"
  IO.FS.createDirAll outDir

  -- 1. Emit 256-bit BitString CLMUL certificate directly from Lean
  let bvBytes := emitExactEvalSbir bitvec256VmEnv bitvec256VmProg 64
  IO.FS.writeBinFile s!"{outDir}/lean_bitvec256.sbir" bvBytes

  -- 2. Layer 1 UNTRUSTED Float.sqrt(2.0) hint -> quantized exact DyadicBall (Float discarded!)
  let hintBall := untrustedFloatSqrtHint 2 32
  let loBound : DyadicBall := ⟨(2 * (1 <<< 28)) - 1, -28, 0, 0⟩
  let hiBound : DyadicBall := ⟨(2 * (1 <<< 28)) + 1, -28, 0, 0⟩
  let sqrtEnv : VmEnv := { dyadics := #[hintBall, loBound, hiBound] }
  let sqrtProg : List VmOp :=
    [ .loadDyadic 0
    , .dySqr 0
    , .loadDyadic 1
    , .loadDyadic 2
    , .dyLt 2 1   -- loBound < hintBall^2
    , .dyLt 1 3   -- hintBall^2 < hiBound
    , .boolAnd 4 5 ]
  let sqrtBytes := emitExactEvalSbir sqrtEnv sqrtProg 64
  IO.FS.writeBinFile s!"{outDir}/lean_float_guided_sqrt2.sbir" sqrtBytes

  -- 3. Exact 2×2 PD-shift DyadicBall positivity certificate ([[4,1],[1,3]] ± 2^-20)
  let pdEnv : VmEnv :=
    { dyadics := #[⟨4, 0, 1, -20⟩, ⟨1, 0, 1, -20⟩, ⟨3, 0, 1, -20⟩] }
  let pdProg : List VmOp :=
    [ .loadDyadic 0
    , .loadDyadic 1
    , .loadDyadic 2
    , .dyStrictPos 0
    , .dyMul 0 2
    , .dySqr 1
    , .dySub 4 5
    , .dyStrictPos 6
    , .boolAnd 3 7 ]
  let pdBytes := emitExactEvalSbir pdEnv pdProg 64
  IO.FS.writeBinFile s!"{outDir}/lean_pd2x2.sbir" pdBytes

  IO.println s!"Emitted 3 Lean-authored .sbir certificates to {outDir}/"
