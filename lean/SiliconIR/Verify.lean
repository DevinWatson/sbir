/-
  SiliconIR.Verify
  Top-level entry point for Tier 2 (Mechanized Metatheory & Arithmetic Soundness):
  - `SiliconIR.Verify.LevelSoundness`
  - `SiliconIR.Verify.BigNatSoundness`
  - `SiliconIR.Verify.SbirSoundness`
-/

import SiliconIR.Verify.LevelSoundness
import SiliconIR.Verify.BigNatSoundness
import SiliconIR.Verify.SbirSoundness

#print axioms SiliconIR.Verify.Level.levelEq_sound
#print axioms SiliconIR.Verify.Level.imax_zero_right
#print axioms SiliconIR.Verify.Level.imax_one_left
#print axioms SiliconIR.Verify.Level.imax_succ_succ
#print axioms SiliconIR.Verify.Level.imax_imax_zero
#print axioms SiliconIR.Verify.Level.implies_congr
#print axioms SiliconIR.Verify.BigNat.toNat_normalize
#print axioms SiliconIR.Verify.BigNat.canonical_normalize
#print axioms SiliconIR.Verify.BigNat.toNat_addLimbs
#print axioms SiliconIR.Verify.BigNat.toNat_mulLimbs
#print axioms SiliconIR.Verify.BigNat.verifyDivMod_sound
#print axioms SiliconIR.Verify.BigNat.clmul_zero_left
#print axioms SiliconIR.Verify.BigNat.clmul_zero_right
#print axioms SiliconIR.Verify.checkTrace_sound
#print axioms SiliconIR.Verify.validTrace_sound
#print axioms SiliconIR.Verify.consistency
#print axioms SiliconIR.Verify.checkTrace_consistent
#print axioms SiliconIR.Verify.sbirCtxOk_nonempty
