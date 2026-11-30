/-
  SiliconIR.Pipeline.ElabProfile
  Guardrail #2 — Frozen `.sbprof` Ambient Proof-Search Contract.
  Extracts every declaration under a namespace prefix that affects ambient proof search
  across module boundaries:
    - All `@[simp]` lemmas (`Meta.simpExtension` / `SimpTheorems.isLemma`)
    - All global typeclass instances (`Meta.instanceExtension`)
    - Exact public declaration signature SHA-256 digests (`SiliconIR.Lower.sha256`)
  Implements `diffProfiles` to catch any deleted `@[simp]` lemma, removed `instance`,
  or changed/removed exported signature hash in milliseconds.
-/

import Lean.Environment
import Lean.Data.Json
import Lean.Meta.Tactic.Simp.Attr
import Lean.Meta.Instances
import SiliconIR.Lower.SbirEmit

namespace SiliconIR.Pipeline

open Lean

private def hexDigit (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat)
  else Char.ofNat (87 + n.toNat)

/-- Lowercase hex encoding of a `ByteArray`. -/
def bytesToHex (ba : ByteArray) : String := Id.run do
  let mut s := ""
  for i in [:ba.size] do
    let b := ba.get! i
    s := s.push (hexDigit (b >>> 4))
    s := s.push (hexDigit (b &&& 0x0F))
  return s

/-- Canonical SHA-256 signature digest over `levelParams` and `ConstantInfo.type`. -/
def computeSigDigest (ci : ConstantInfo) : String :=
  let uparams := String.intercalate "," (ci.levelParams.map (·.toString))
  let payload := s!"[{uparams}]::{toString ci.type}"
  bytesToHex (SiliconIR.Lower.sha256 payload.toUTF8)

/-- Signature entry in a frozen `.sbprof` contract. -/
structure SigEntry where
  name : String
  kind : String
  sigSha256 : String
  deriving Inhabited, Repr, BEq

def SigEntry.toJson (s : SigEntry) : Json :=
  Json.mkObj [
    ("name", Json.str s.name),
    ("kind", Json.str s.kind),
    ("sigSha256", Json.str s.sigSha256)
  ]

def SigEntry.fromJson? (j : Json) : Except String SigEntry := do
  let name ← j.getObjValAs? String "name"
  let kind ← j.getObjValAs? String "kind"
  let sigSha256 ← j.getObjValAs? String "sigSha256"
  return { name, kind, sigSha256 }

/-- Frozen ambient proof-search contract (`.sbprof`) for a namespace prefix. -/
structure ElabProfile where
  nsPrefix : String
  simpLemmas : Array String
  instances : Array String
  signatures : Array SigEntry
  deriving Inhabited, Repr

private def declKindTag : ConstantInfo → String
  | .thmInfo _    => "thm"
  | .defnInfo _   => "def"
  | .inductInfo _ => "induct"
  | .ctorInfo _   => "ctor"
  | .recInfo _    => "rec"
  | .axiomInfo _  => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _   => "quot"

/-- Extract `ElabProfile` from a live `Lean.Environment` for all declarations
    under `nsPrefix`. -/
def extractElabProfile (env : Environment) (nsPrefix : Name := `SiliconIR) : ElabProfile := Id.run do
  let simpState := Meta.simpExtension.getState env
  let instState := Meta.instanceExtension.getState env
  let mut simps : Array String := #[]
  let mut insts : Array String := #[]
  let mut sigs : Array SigEntry := #[]

  for (n, ci) in env.constants.toList do
    if nsPrefix.isPrefixOf n then
      let nameStr := n.toString
      let isSimp :=
        simpState.isLemma (.decl n true false) ||
        simpState.isLemma (.decl n false false)
      if isSimp then
        simps := simps.push nameStr
      if instState.instanceNames.contains n && !instState.erased.contains n then
        insts := insts.push nameStr
      sigs := sigs.push {
        name := nameStr
        kind := declKindTag ci
        sigSha256 := computeSigDigest ci
      }

  return {
    nsPrefix := nsPrefix.toString
    simpLemmas := simps.qsort (· < ·)
    instances := insts.qsort (· < ·)
    signatures := sigs.qsort fun a b => a.name < b.name
  }

def ElabProfile.toJson (p : ElabProfile) : Json :=
  Json.mkObj [
    ("format", Json.str "sbprof-v1"),
    ("namespace", Json.str p.nsPrefix),
    ("simpCount", Json.num p.simpLemmas.size),
    ("instanceCount", Json.num p.instances.size),
    ("signatureCount", Json.num p.signatures.size),
    ("simpLemmas", Json.arr (p.simpLemmas.map Json.str)),
    ("instances", Json.arr (p.instances.map Json.str)),
    ("signatures", Json.arr (p.signatures.map SigEntry.toJson))
  ]

def ElabProfile.toJsonString (p : ElabProfile) : String :=
  p.toJson.pretty

def ElabProfile.fromJson? (j : Json) : Except String ElabProfile := do
  let fmt ← j.getObjValAs? String "format"
  if fmt != "sbprof-v1" then
    throw s!"unsupported sbprof format: {fmt}"
  let nsPrefix ← j.getObjValAs? String "namespace"
  let simpLemmas ← j.getObjValAs? (Array String) "simpLemmas"
  let instances ← j.getObjValAs? (Array String) "instances"
  let sigsJson ← j.getObjValAs? (Array Json) "signatures"
  let signatures ← sigsJson.mapM SigEntry.fromJson?
  return { nsPrefix, simpLemmas, instances, signatures }

/-- Diff two `ElabProfile`s and return a list of breaking ambient-search or
    signature-contract violations:
      1. Any exported `@[simp]` lemma in `old` deleted from `new`.
      2. Any exported typeclass `instance` in `old` removed from `new`.
      3. Any exported declaration in `old` whose signature SHA-256 changed or was removed in `new`. -/
def diffProfiles (oldProf newProf : ElabProfile) : List String := Id.run do
  let mut violations : List String := []

  let mut newSimps : Std.HashSet String := {}
  for s in newProf.simpLemmas do
    newSimps := newSimps.insert s
  for s in oldProf.simpLemmas do
    if !newSimps.contains s then
      violations := violations.concat s!"BREAKING[simp-deleted]: exported @[simp] lemma `{s}` was removed"

  let mut newInsts : Std.HashSet String := {}
  for i in newProf.instances do
    newInsts := newInsts.insert i
  for i in oldProf.instances do
    if !newInsts.contains i then
      violations := violations.concat s!"BREAKING[instance-removed]: exported typeclass instance `{i}` was removed"

  let mut newSigs : Std.HashMap String String := {}
  for sig in newProf.signatures do
    newSigs := newSigs.insert sig.name sig.sigSha256
  for sig in oldProf.signatures do
    match newSigs[sig.name]? with
    | none =>
      violations := violations.concat s!"BREAKING[sig-removed]: exported declaration `{sig.name}` was removed"
    | some newHash =>
      if newHash != sig.sigSha256 then
        violations := violations.concat
          s!"BREAKING[sig-changed]: `{sig.name}` signature digest changed ({sig.sigSha256} -> {newHash})"

  return violations

end SiliconIR.Pipeline
