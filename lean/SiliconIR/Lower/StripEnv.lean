/-
  SiliconIR.Lower.StripEnv
  Compiler lowering pass from Lean 4.37 `Environment` + `ConstantInfo` across the
  hard trust boundary into:
    1. Core `.sbir` (zero strings, zero macro scopes, zero binder names, zero EnvExtensions,
       content-addressed `DEPS` + flat typing/substitution/declaration steps)
    2. Untrusted `.sbview` JSON sidecar (stripped names, binder hints, step provenance)

  Key invariant: Two alpha-identical declarations with different binder names, docstrings,
  or notation produce BIT-IDENTICAL `.sbir` bytes and `core_merkle_root`.
-/

import Lean.Environment
import SiliconIR.Lower.PolicyGate
import SiliconIR.Lower.SbirEmit

namespace SiliconIR.Lower

open Lean

private structure LevelEntry where
  tag : UInt8
  a : UInt32
  b : UInt32
  depth : UInt32
  deriving Inhabited

private structure NodeEntry where
  tag : UInt8
  flags : UInt8
  a : UInt32
  b : UInt32
  c : UInt32
  lbv : UInt32
  hlo : UInt32
  hhi : UInt32
  deriving Inhabited

private structure DepEntry where
  kind : UInt8
  flags : UInt8
  numUparams : UInt16
  tyNode : UInt32
  valNode : UInt32
  specOff : UInt32
  specLen : UInt32
  aux0 : UInt32
  aux1 : UInt32
  aux2 : UInt32
  stmtDigest : ByteArray
  deriving Inhabited

private structure CtxEntry where
  parent : UInt32
  tyNode : UInt32
  valNode : UInt32
  depth : UInt32
  deriving Inhabited

private structure StepEntry where
  kind : UInt8
  rule : UInt8
  level : UInt32
  ctxId : UInt32
  r : Array UInt32 -- length 8
  deriving Inhabited

/-- Untrusted presentation sidecar record (never hashed into Core `.sbir`). -/
structure ViewRecord where
  depNames : Array (UInt32 × String) := #[]
  stepHints : Array (UInt32 × String) := #[]
  binderNames : Array (UInt32 × String) := #[]

def ViewRecord.toJsonString (v : ViewRecord) : String :=
  let esc (s : String) : String :=
    s.replace "\\" "\\\\" |>.replace "\"" "\\\"" |>.replace "\n" "\\n"
  let depsJson := String.intercalate "," <| v.depNames.toList.map fun (id, nm) =>
    s!"\"{id}\":\"{esc nm}\""
  let stepsJson := String.intercalate "," <| v.stepHints.toList.map fun (id, desc) =>
    s!"\"{id}\":\"{esc desc}\""
  let bindersJson := String.intercalate "," <| v.binderNames.toList.map fun (id, nm) =>
    s!"\"{id}\":\"{esc nm}\""
  "{" ++ s!"\"format\":\"sbview-v1\",\"deps\":\{{depsJson}},\"steps\":\{{stepsJson}},\"binders\":\{{bindersJson}}" ++ "}"

private structure LowerState where
  levels : Array LevelEntry := #[]
  lists : Array UInt32 := #[]
  limbs : Array UInt32 := #[]
  nodes : Array NodeEntry := #[]
  deps : Array DepEntry := #[]
  contexts : Array CtxEntry := #[]
  steps : Array StepEntry := #[]
  depMap : Std.HashMap Name UInt32 := {}
  view : ViewRecord := {}

private abbrev LowerM := StateT LowerState (Except String)

private def noneU32 : UInt32 := 0xFFFFFFFF

private def pushU16LE (ba : ByteArray) (v : UInt16) : ByteArray :=
  ba.push v.toUInt8 |>.push (v >>> 8).toUInt8

private def pushU32LE (ba : ByteArray) (v : UInt32) : ByteArray :=
  ba.push v.toUInt8
    |>.push (v >>> 8).toUInt8
    |>.push (v >>> 16).toUInt8
    |>.push (v >>> 24).toUInt8

private def pushU64LE (ba : ByteArray) (v : UInt64) : ByteArray :=
  pushU32LE (pushU32LE ba v.toUInt32) (v >>> 32).toUInt32

private def pushZeros (ba : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut out := ba
  for _ in [:n] do out := out.push 0
  return out

private def readU32LE (ba : ByteArray) (off : Nat) : UInt32 :=
  (ba.get! off).toUInt32
    ||| ((ba.get! (off + 1)).toUInt32 <<< 8)
    ||| ((ba.get! (off + 2)).toUInt32 <<< 16)
    ||| ((ba.get! (off + 3)).toUInt32 <<< 24)

private def merkleInternal (l r : ByteArray) : ByteArray :=
  sha256 ((ByteArray.emptyWithCapacity 65 |>.push 0x01) ++ l ++ r)

private def merkleRoot12 (leaves : Array ByteArray) : ByteArray :=
  let l1 := Array.ofFn (n := 6) fun i => merkleInternal leaves[2 * i.val]! leaves[2 * i.val + 1]!
  let l2 := Array.ofFn (n := 3) fun i => merkleInternal l1[2 * i.val]! l1[2 * i.val + 1]!
  let l3_0 := merkleInternal l2[0]! l2[1]!
  let l3_1 := merkleInternal l2[2]! l2[2]!
  merkleInternal l3_0 l3_1

private def addLevel (tag : UInt8) (a b depth : UInt32) : LowerM UInt32 := do
  let st ← get
  let id := st.levels.size.toUInt32
  set { st with levels := st.levels.push ⟨tag, a, b, depth⟩ }
  return id

private def lowerLevel (uparams : List Name) : Level → LowerM UInt32
  | .zero => addLevel 0 0 0 0
  | .succ l => do
    let a ← lowerLevel uparams l
    let d := (← get).levels[a.toNat]!.depth + 1
    addLevel 1 a 0 d
  | .max l1 l2 => do
    let a ← lowerLevel uparams l1
    let b ← lowerLevel uparams l2
    let st ← get
    let d := Nat.max st.levels[a.toNat]!.depth.toNat st.levels[b.toNat]!.depth.toNat + 1
    addLevel 2 a b d.toUInt32
  | .imax l1 l2 => do
    let a ← lowerLevel uparams l1
    let b ← lowerLevel uparams l2
    let st ← get
    let d := Nat.max st.levels[a.toNat]!.depth.toNat st.levels[b.toNat]!.depth.toNat + 1
    addLevel 3 a b d.toUInt32
  | .param n => do
    match uparams.findIdx? (· == n) with
    | some idx => addLevel 4 idx.toUInt32 0 0
    | none => throw s!"unbound universe parameter `{n}`"
  | .mvar _ => throw "cannot lower level metavariable into SBIR"

private def addList (items : Array UInt32) : LowerM (UInt32 × UInt32) := do
  let st ← get
  let off := st.lists.size.toUInt32
  set { st with lists := st.lists ++ items }
  return (off, items.size.toUInt32)

private def addNatLimbs (n : Nat) : LowerM (UInt32 × UInt32) := do
  let st ← get
  let off := st.limbs.size.toUInt32
  if n == 0 then return (off, 0)
  let mut words : Array UInt32 := #[]
  let mut cur := n
  while cur > 0 do
    words := words.push (UInt32.ofNat (cur % (1 <<< 32)))
    cur := cur >>> 32
  set { st with limbs := st.limbs ++ words }
  return (off, words.size.toUInt32)

private def computeNodeHash (st : LowerState) (tag : UInt8) (a b c : UInt32) : UInt32 × UInt32 := Id.run do
  let mut h := ByteArray.empty.push 0x03 |>.push tag
  match tag.toNat with
  | 0 => -- SORT
    let lv := st.levels[a.toNat]!
    h := h.push lv.tag
    h := pushU32LE h lv.a
    h := pushU32LE h lv.b
  | 1 => -- BVAR
    h := pushU32LE h a
  | 2 => -- CONST
    h := pushU32LE h a
    h := pushU32LE h c
    for k in [:c.toNat] do
      let lv := st.levels[st.lists[b.toNat + k]!.toNat]!
      h := h.push lv.tag
      h := pushU32LE h lv.a
      h := pushU32LE h lv.b
  | 3 | 4 | 5 => -- APP, LAM, PI
    let na := st.nodes[a.toNat]!
    let nb := st.nodes[b.toNat]!
    h := h.push na.tag
    h := pushU32LE h na.hlo
    h := pushU32LE h na.hhi
    h := h.push nb.tag
    h := pushU32LE h nb.hlo
    h := pushU32LE h nb.hhi
  | 6 => -- LET
    for id in #[a, b, c] do
      let nn := st.nodes[id.toNat]!
      h := h.push nn.tag
      h := pushU32LE h nn.hlo
      h := pushU32LE h nn.hhi
  | 7 => -- PROJ
    h := pushU32LE h a
    h := pushU32LE h b
    let nc := st.nodes[c.toNat]!
    h := h.push nc.tag
    h := pushU32LE h nc.hlo
    h := pushU32LE h nc.hhi
  | 8 => -- LIT_NAT
    h := pushU32LE h b
    for k in [:b.toNat] do
      h := pushU32LE h st.limbs[a.toNat + k]!
  | _ => pure ()
  let dig := sha256 h
  return (readU32LE dig 0, readU32LE dig 4)

private def pushNode (tag : UInt8) (a b c lbv : UInt32) : LowerM UInt32 := do
  let st ← get
  let (hlo, hhi) := computeNodeHash st tag a b c
  let id := st.nodes.size.toUInt32
  set { st with nodes := st.nodes.push ⟨tag, 0, a, b, c, lbv, hlo, hhi⟩ }
  return id

/-- Lower a Lean kernel `Expr` into Core `.sbir` `NODES`, stripping binder names & metadata
    into the untrusted `.sbview` sidecar (never into Core `.sbir`). -/
private partial def lowerExpr (uparams : List Name) : Expr → LowerM UInt32
  | .sort lv => do
    let l ← lowerLevel uparams lv
    pushNode 0 l 0 0 0
  | .bvar idx => pushNode 1 idx.toUInt32 0 0 (idx + 1).toUInt32
  | .const n us => do
    let st ← get
    let some depId := st.depMap[n]?
      | throw s!"dependency `{n}` not lowered before use"
    let mut lvIds : Array UInt32 := #[]
    for u in us do
      lvIds := lvIds.push (← lowerLevel uparams u)
    let (off, len) ← addList lvIds
    pushNode 2 depId off len 0
  | .app f a => do
    let nf ← lowerExpr uparams f
    let na ← lowerExpr uparams a
    let st ← get
    let lbv := Nat.max st.nodes[nf.toNat]!.lbv.toNat st.nodes[na.toNat]!.lbv.toNat
    pushNode 3 nf na 0 lbv.toUInt32
  | .lam binderName dom body _ => do
    -- Binder name and BinderInfo are stripped from Core IR!
    let nd ← lowerExpr uparams dom
    let nb ← lowerExpr uparams body
    let st ← get
    let lbv := Nat.max st.nodes[nd.toNat]!.lbv.toNat (st.nodes[nb.toNat]!.lbv.toNat - 1)
    let id ← pushNode 4 nd nb 0 lbv.toUInt32
    modify fun s => { s with view := { s.view with binderNames := s.view.binderNames.push (id, binderName.toString) } }
    return id
  | .forallE binderName dom body _ => do
    let nd ← lowerExpr uparams dom
    let nb ← lowerExpr uparams body
    let st ← get
    let lbv := Nat.max st.nodes[nd.toNat]!.lbv.toNat (st.nodes[nb.toNat]!.lbv.toNat - 1)
    let id ← pushNode 5 nd nb 0 lbv.toUInt32
    modify fun s => { s with view := { s.view with binderNames := s.view.binderNames.push (id, binderName.toString) } }
    return id
  | .letE binderName ty val body _ => do
    let nt ← lowerExpr uparams ty
    let nv ← lowerExpr uparams val
    let nb ← lowerExpr uparams body
    let st ← get
    let lbv := Nat.max (Nat.max st.nodes[nt.toNat]!.lbv.toNat st.nodes[nv.toNat]!.lbv.toNat)
      (st.nodes[nb.toNat]!.lbv.toNat - 1)
    let id ← pushNode 6 nt nv nb lbv.toUInt32
    modify fun s => { s with view := { s.view with binderNames := s.view.binderNames.push (id, binderName.toString) } }
    return id
  | .proj indName idx s => do
    let st ← get
    let some indId := st.depMap[indName]?
      | throw s!"projection inductive `{indName}` not lowered"
    let ns ← lowerExpr uparams s
    let lbv := (← get).nodes[ns.toNat]!.lbv
    pushNode 7 indId idx.toUInt32 ns lbv
  | .lit (.natVal v) => do
    let (off, len) ← addNatLimbs v
    pushNode 8 off len 0 0
  | .lit (.strVal _) => throw "string literals are excluded from Core SBIR v1"
  | .mdata _ inner => lowerExpr uparams inner -- strip presentation mdata completely!
  | .fvar _ => throw "cannot lower free variable into closed SBIR declaration"
  | .mvar _ => throw "cannot lower metavariable into SBIR"

private def addDep (name : Name) (kind flags : UInt8) (numUparams : UInt16)
    (tyNode valNode : UInt32) (spec : Array UInt32) (aux0 aux1 aux2 : UInt32) : LowerM UInt32 := do
  let (specOff, specLen) ← addList spec
  let st ← get
  let mut h := ByteArray.empty.push 0x02 |>.push kind |>.push (flags &&& 0xFB)
  h := pushU16LE h numUparams
  let ty := st.nodes[tyNode.toNat]!
  h := h.push ty.tag
  h := pushU32LE h ty.hlo
  h := pushU32LE h ty.hhi
  if valNode != noneU32 then
    let vn := st.nodes[valNode.toNat]!
    h := h.push 1 |>.push vn.tag
    h := pushU32LE h vn.hlo
    h := pushU32LE h vn.hhi
  else
    h := h.push 0
  h := pushU32LE h aux0
  h := pushU32LE h aux1
  h := pushU32LE h aux2
  h := pushU32LE h specLen
  for w in spec do
    h := pushU32LE h w
  let digest := sha256 h
  let id := st.deps.size.toUInt32
  set { st with
    deps := st.deps.push ⟨kind, flags, numUparams, tyNode, valNode, specOff, specLen, aux0, aux1, aux2, digest⟩
    depMap := st.depMap.insert name id
    view := { st.view with depNames := st.view.depNames.push (id, name.toString) }
  }
  return id

private def addCtx (parent tyNode valNode : UInt32) : LowerM UInt32 := do
  let st ← get
  let depth := if parent == noneU32 then 1 else st.contexts[parent.toNat]!.depth + 1
  let id := st.contexts.size.toUInt32
  set { st with contexts := st.contexts.push ⟨parent, tyNode, valNode, depth⟩ }
  return id

private def addStep (kind rule : UInt8) (level ctxId : UInt32) (r : Array UInt32) (hint : String) : LowerM UInt32 := do
  let st ← get
  let id := st.steps.size.toUInt32
  set { st with
    steps := st.steps.push ⟨kind, rule, level, ctxId, r⟩
    view := { st.view with stepHints := st.view.stepHints.push (id, hint) }
  }
  return id

/-- Emit a self-contained typing proof in `STEPS` for the closed core fragment
    (`Sort`, `BVar`, `Const` (mono & poly via `S_LEVEL_INST`), `App` (via `S_INST`),
    `Lam`, `Pi`) returning `(stepId, stratumLevel, typeNode)`. -/
private partial def emitTyping (ctxId : UInt32) (ctxTypes : Array UInt32) (nodeId : UInt32)
    (declLabel : String) : LowerM (UInt32 × UInt32 × UInt32) := do
  let st ← get
  let n := st.nodes[nodeId.toNat]!
  match n.tag.toNat with
  | 0 => -- NODE_SORT(u) : Sort(Succ(u))
    let u := n.a
    let su ← addLevel 1 u 0 (st.levels[u.toNat]!.depth + 1)
    let ty ← pushNode 0 su 0 0 0
    let sid ← addStep 1 1 0 ctxId #[nodeId, ty, noneU32, noneU32, noneU32, noneU32, noneU32, noneU32]
      s!"T_SORT in {declLabel}"
    return (sid, 0, ty)
  | 1 => -- NODE_BVAR(k)
    let k := n.a.toNat
    if k >= ctxTypes.size then throw s!"BVar {k} out of context bounds"
    let baseTy := ctxTypes[ctxTypes.size - 1 - k]!
    let shiftedTy ← shiftNode baseTy (k + 1).toUInt32 0
    let sid ← addStep 1 2 0 ctxId #[nodeId, shiftedTy, noneU32, noneU32, noneU32, noneU32, noneU32, noneU32]
      s!"T_BVAR({k}) in {declLabel}"
    return (sid, 0, shiftedTy)
  | 2 => -- NODE_CONST(d, us)
    let dep := st.deps[n.a.toNat]!
    if dep.numUparams == 0 then
      let sid ← addStep 1 3 0 ctxId #[nodeId, dep.tyNode, noneU32, noneU32, noneU32, noneU32, noneU32, noneU32]
        s!"T_CONST(dep={n.a}) in {declLabel}"
      return (sid, 0, dep.tyNode)
    else
      let instTy ← instLevelNode dep.tyNode n.b n.c
      let sInst ← addStep 4 2 0 noneU32 #[dep.tyNode, n.b, n.c, instTy, noneU32, noneU32, noneU32, noneU32]
        s!"S_LEVEL_INST(dep={n.a}) in {declLabel}"
      let sid ← addStep 1 3 1 ctxId #[nodeId, instTy, sInst, noneU32, noneU32, noneU32, noneU32, noneU32]
        s!"T_CONST_POLY(dep={n.a}) in {declLabel}"
      return (sid, 1, instTy)
  | 3 => -- NODE_APP(f, a)
    let (sF, lF, fTy) ← emitTyping ctxId ctxTypes n.a declLabel
    let (sA, lA, _aTy) ← emitTyping ctxId ctxTypes n.b declLabel
    let st' ← get
    let piNode := st'.nodes[fTy.toNat]!
    if piNode.tag != 5 then throw s!"T_APP expected Pi type for function in {declLabel}"
    let resTy ← substNode piNode.b n.b 0
    let sSub ← addStep 4 1 0 noneU32 #[piNode.b, n.b, resTy, noneU32, noneU32, noneU32, noneU32, noneU32]
      s!"S_INST in {declLabel}"
    let lvl := (Nat.max lF.toNat lA.toNat + 1).toUInt32
    let sid ← addStep 1 4 lvl ctxId #[nodeId, resTy, sF, sA, sSub, noneU32, noneU32, noneU32]
      s!"T_APP in {declLabel}"
    return (sid, lvl, resTy)
  | 4 => -- NODE_LAM(dom, body)
    let (sDom, lDom, _tyDom) ← emitTyping ctxId ctxTypes n.a declLabel
    let childCtx ← addCtx ctxId n.a noneU32
    let (sBody, lBody, codTy) ← emitTyping childCtx (ctxTypes.push n.a) n.b declLabel
    let st' ← get
    let lbv := Nat.max st'.nodes[n.a.toNat]!.lbv.toNat (st'.nodes[codTy.toNat]!.lbv.toNat - 1)
    let piTy ← pushNode 5 n.a codTy 0 lbv.toUInt32
    let lvl := (Nat.max lDom.toNat lBody.toNat + 1).toUInt32
    let sid ← addStep 1 5 lvl ctxId #[nodeId, piTy, sDom, sBody, noneU32, noneU32, noneU32, noneU32]
      s!"T_LAM in {declLabel}"
    return (sid, lvl, piTy)
  | 5 => -- NODE_PI(dom, cod)
    let (sDom, lDom, domSort) ← emitTyping ctxId ctxTypes n.a declLabel
    let childCtx ← addCtx ctxId n.a noneU32
    let (sCod, lCod, codSort) ← emitTyping childCtx (ctxTypes.push n.a) n.b declLabel
    let st' ← get
    let u := st'.nodes[domSort.toNat]!.a
    let v := st'.nodes[codSort.toNat]!.a
    let imDepth := (Nat.max st'.levels[u.toNat]!.depth.toNat st'.levels[v.toNat]!.depth.toNat + 1).toUInt32
    let imLv ← addLevel 3 u v imDepth
    let resSort ← pushNode 0 imLv 0 0 0
    let lvl := (Nat.max lDom.toNat lCod.toNat + 1).toUInt32
    let sid ← addStep 1 6 lvl ctxId #[nodeId, resSort, sDom, sCod, noneU32, noneU32, noneU32, noneU32]
      s!"T_PI in {declLabel}"
    return (sid, lvl, resSort)
  | _ => throw s!"emitTyping: node tag {n.tag} not yet covered by direct proof emitter"
where
  shiftNode (id delta cutoff : UInt32) : LowerM UInt32 := do
    let st ← get
    let n := st.nodes[id.toNat]!
    if delta == 0 || n.lbv <= cutoff then return id
    match n.tag.toNat with
    | 1 => -- BVAR
      if n.a >= cutoff then
        let na := n.a + delta
        pushNode 1 na 0 0 (na + 1)
      else return id
    | 3 => -- APP
      let a' ← shiftNode n.a delta cutoff
      let b' ← shiftNode n.b delta cutoff
      let st' ← get
      let lbv := Nat.max st'.nodes[a'.toNat]!.lbv.toNat st'.nodes[b'.toNat]!.lbv.toNat
      pushNode 3 a' b' 0 lbv.toUInt32
    | 4 | 5 => -- LAM, PI
      let a' ← shiftNode n.a delta cutoff
      let b' ← shiftNode n.b delta (cutoff + 1)
      let st' ← get
      let lbv := Nat.max st'.nodes[a'.toNat]!.lbv.toNat (st'.nodes[b'.toNat]!.lbv.toNat - 1)
      pushNode n.tag a' b' 0 lbv.toUInt32
    | _ => return id

  substNode (body arg underBinders : UInt32) : LowerM UInt32 := do
    let st ← get
    let nb := st.nodes[body.toNat]!
    if nb.lbv <= underBinders then return body
    match nb.tag.toNat with
    | 1 => -- BVAR
      if nb.a == underBinders then
        shiftNode arg underBinders 0
      else if nb.a > underBinders then
        let na := nb.a - 1
        pushNode 1 na 0 0 (na + 1)
      else return body
    | 3 => -- APP
      let a' ← substNode nb.a arg underBinders
      let b' ← substNode nb.b arg underBinders
      let st' ← get
      let lbv := Nat.max st'.nodes[a'.toNat]!.lbv.toNat st'.nodes[b'.toNat]!.lbv.toNat
      pushNode 3 a' b' 0 lbv.toUInt32
    | 4 | 5 => -- LAM, PI
      let a' ← substNode nb.a arg underBinders
      let b' ← substNode nb.b arg (underBinders + 1)
      let st' ← get
      let lbv := Nat.max st'.nodes[a'.toNat]!.lbv.toNat (st'.nodes[b'.toNat]!.lbv.toNat - 1)
      pushNode nb.tag a' b' 0 lbv.toUInt32
    | _ => return body

  instLevel (lvId listOff listLen : UInt32) : LowerM UInt32 := do
    let st ← get
    let lv := st.levels[lvId.toNat]!
    match lv.tag.toNat with
    | 0 => return lvId
    | 4 => -- PARAM
      if lv.a < listLen then return st.lists[(listOff + lv.a).toNat]!
      else return lvId
    | 1 => -- SUCC
      let a' ← instLevel lv.a listOff listLen
      let d := (← get).levels[a'.toNat]!.depth + 1
      addLevel 1 a' 0 d
    | 2 | 3 => -- MAX, IMAX
      let a' ← instLevel lv.a listOff listLen
      let b' ← instLevel lv.b listOff listLen
      let st' ← get
      let d := Nat.max st'.levels[a'.toNat]!.depth.toNat st'.levels[b'.toNat]!.depth.toNat + 1
      addLevel lv.tag a' b' d.toUInt32
    | _ => return lvId

  instLevelNode (id listOff listLen : UInt32) : LowerM UInt32 := do
    let st ← get
    let n := st.nodes[id.toNat]!
    match n.tag.toNat with
    | 0 => -- SORT
      let lv' ← instLevel n.a listOff listLen
      pushNode 0 lv' 0 0 0
    | 2 => -- CONST
      let mut lvs : Array UInt32 := #[]
      for k in [:n.c.toNat] do
        let oldLv := st.lists[(n.b + k.toUInt32).toNat]!
        lvs := lvs.push (← instLevel oldLv listOff listLen)
      let (off, len) ← addList lvs
      pushNode 2 n.a off len 0
    | 3 => -- APP
      let a' ← instLevelNode n.a listOff listLen
      let b' ← instLevelNode n.b listOff listLen
      let st' ← get
      let lbv := Nat.max st'.nodes[a'.toNat]!.lbv.toNat st'.nodes[b'.toNat]!.lbv.toNat
      pushNode 3 a' b' 0 lbv.toUInt32
    | 4 | 5 => -- LAM, PI
      let a' ← instLevelNode n.a listOff listLen
      let b' ← instLevelNode n.b listOff listLen
      let st' ← get
      let lbv := Nat.max st'.nodes[a'.toNat]!.lbv.toNat (st'.nodes[b'.toNat]!.lbv.toNat - 1)
      pushNode n.tag a' b' 0 lbv.toUInt32
    | _ => return id

private def serializeState (st : LowerState) (declDigest : ByteArray) : ByteArray := Id.run do
  let mut blobs : Array ByteArray := Array.replicate 11 ByteArray.empty

  -- 0: LEVELS
  let mut lvSec := ByteArray.empty
  for lv in st.levels do
    lvSec := lvSec.push lv.tag |>.push 0 |>.push 0 |>.push 0
    lvSec := pushU32LE lvSec lv.a
    lvSec := pushU32LE lvSec lv.b
    lvSec := pushU32LE lvSec lv.depth
  blobs := blobs.set! 0 lvSec

  -- 1: LISTS
  let mut lsSec := ByteArray.empty
  for w in st.lists do lsSec := pushU32LE lsSec w
  blobs := blobs.set! 1 lsSec

  -- 2: LIMBS
  let mut lmSec := ByteArray.empty
  for w in st.limbs do lmSec := pushU32LE lmSec w
  blobs := blobs.set! 2 lmSec

  -- 5: NODES
  let mut ndSec := ByteArray.empty
  for n in st.nodes do
    ndSec := ndSec.push n.tag |>.push n.flags |>.push 0 |>.push 0
    ndSec := pushU32LE ndSec n.a
    ndSec := pushU32LE ndSec n.b
    ndSec := pushU32LE ndSec n.c
    ndSec := pushU32LE ndSec n.lbv
    ndSec := pushU32LE ndSec n.hlo
    ndSec := pushU32LE ndSec n.hhi
    ndSec := pushU32LE ndSec 0
  blobs := blobs.set! 5 ndSec

  -- 6: DEPS
  let mut dpSec := ByteArray.empty
  for d in st.deps do
    dpSec := dpSec.push d.kind |>.push d.flags
    dpSec := pushU16LE dpSec d.numUparams
    dpSec := pushU32LE dpSec d.tyNode
    dpSec := pushU32LE dpSec d.valNode
    dpSec := pushU32LE dpSec d.specOff
    dpSec := pushU32LE dpSec d.specLen
    dpSec := pushU32LE dpSec d.aux0
    dpSec := pushU32LE dpSec d.aux1
    dpSec := pushU32LE dpSec d.aux2
    dpSec := dpSec ++ d.stmtDigest
  blobs := blobs.set! 6 dpSec

  -- 9: CONTEXTS
  let mut cxSec := ByteArray.empty
  for c in st.contexts do
    cxSec := pushU32LE cxSec c.parent
    cxSec := pushU32LE cxSec c.tyNode
    cxSec := pushU32LE cxSec c.valNode
    cxSec := pushU32LE cxSec c.depth
  blobs := blobs.set! 9 cxSec

  -- 10: STEPS
  let mut stSec := ByteArray.empty
  for s in st.steps do
    stSec := stSec.push s.kind |>.push s.rule |>.push 0 |>.push 0
    stSec := pushU32LE stSec s.level
    stSec := pushU32LE stSec s.ctxId
    for x in s.r do stSec := pushU32LE stSec x
    stSec := pushU32LE stSec 0
  blobs := blobs.set! 10 stSec

  let recSizes : Array UInt32 := #[16, 4, 4, 16, 32, 32, 64, 16, 16, 16, 48]
  let counts : Array UInt32 := #[
    st.levels.size.toUInt32, st.lists.size.toUInt32, st.limbs.size.toUInt32,
    0, 0, st.nodes.size.toUInt32, st.deps.size.toUInt32, 0, 0,
    st.contexts.size.toUInt32, st.steps.size.toUInt32
  ]
  let flags : UInt32 := 0
  let stepBudget : UInt32 := 1_000_000
  let maxLimbs : UInt32 := 4096
  let levelBudget : UInt32 := 4096
  let maxCtxDepth : UInt32 := 1024

  let mut leaf0 := ByteArray.empty.push 0x00
  leaf0 := pushU32LE leaf0 1
  leaf0 := pushU32LE leaf0 flags
  leaf0 := pushU32LE leaf0 stepBudget
  leaf0 := pushU32LE leaf0 maxLimbs
  leaf0 := pushU32LE leaf0 levelBudget
  leaf0 := pushU32LE leaf0 maxCtxDepth
  leaf0 := leaf0 ++ declDigest
  let mut leaves : Array ByteArray := #[sha256 leaf0]

  let mut dirSec := ByteArray.empty
  let mut curOff : UInt64 := 832
  for i in [:11] do
    let blob := blobs[i]!
    let secSha := sha256 blob
    let blen := blob.size.toUInt64
    let mut lb := ByteArray.empty.push 0x00
    lb := pushU32LE lb i.toUInt32
    lb := pushU32LE lb recSizes[i]!
    lb := pushU32LE lb counts[i]!
    lb := pushU64LE lb blen
    lb := lb ++ secSha
    leaves := leaves.push (sha256 lb)

    dirSec := pushU32LE dirSec i.toUInt32
    dirSec := pushU32LE dirSec recSizes[i]!
    dirSec := pushU32LE dirSec counts[i]!
    dirSec := pushU32LE dirSec 0
    dirSec := pushU64LE dirSec curOff
    dirSec := pushU64LE dirSec blen
    dirSec := dirSec ++ secSha
    curOff := ((curOff + blen + 15) / 16) * 16

  let merkle := merkleRoot12 leaves
  let mut out := ByteArray.empty
  out := (out ++ "SBIR".toUTF8 |>.push 0 |>.push 0) ++ "v1".toUTF8
  out := pushU32LE out 1
  out := pushU32LE out flags
  out := pushU32LE out 11
  out := pushU32LE out stepBudget
  out := pushU32LE out maxLimbs
  out := pushU32LE out levelBudget
  out := pushU32LE out maxCtxDepth
  out := pushU32LE out 0
  out := out ++ merkle
  out := out ++ declDigest
  out := pushZeros out 24
  out := out ++ dirSec
  for i in [:11] do
    let blob := blobs[i]!
    out := out ++ blob
    let rem := out.size % 16
    if rem != 0 then out := pushZeros out (16 - rem)
  return out

/-- Check whether an inductive's return sort is `Sort 0` (`Prop`). -/
private def isPropInductiveType (ty : Expr) (totalBinders : Nat) : Bool :=
  let rec go (e : Expr) : Nat → Bool
    | 0 => match e with | .sort .zero => true | _ => false
    | k + 1 => match e with | .forallE _ _ b _ => go b k | _ => false
  go ty totalBinders

/-- Lower a policy-clean Lean declaration (including `def`, `thm`, `axiom`, and
    `inductive`/`ctor`/`rec` families) from `env` into `(coreSbirBytes, untrustedSbviewJson)`. -/
def lowerDeclToSbir (env : Environment) (declName : Name) :
    Except String (ByteArray × String) := do
  let closure ← match collectClosureAndAudit env declName with
    | .ok c => pure c
    | .error v => throw s!"PolicyGate rejected `{declName}`: {v.toString}"

  let runM : LowerM ByteArray := do
    let mut primaryDigest := pushZeros ByteArray.empty 32
    let mut handled : NameSet := {}
    for n in closure do
      if handled.contains n then continue
      let some ci := env.find? n | throw s!"missing `{n}`"
      match ci with
      | .inductInfo iv =>
        if iv.all.length != 1 then
          throw s!"mutual inductive `{n}` deferred to multi-inductive lowering"
        let uparams := iv.levelParams
        let tyNode ← lowerExpr uparams iv.type
        let isProp := isPropInductiveType iv.type (iv.numParams + iv.numIndices)
        let indDepId := (← get).deps.size.toUInt32
        let numCtors := iv.ctors.length
        let ctorIds : Array UInt32 := Array.ofFn (n := numCtors) fun i => indDepId + 1 + i.val.toUInt32
        let allowsLarge : Bool :=
          match env.find? (mkRecName n) with
          | some (.recInfo rv) => rv.levelParams.length == uparams.length + 1
          | _ => !isProp
        let mut indFlags : UInt8 := 0
        if isProp then indFlags := indFlags ||| 1
        if allowsLarge then indFlags := indFlags ||| 8
        let _ ← addDep n 3 indFlags uparams.length.toUInt16 tyNode noneU32 ctorIds
          iv.numParams.toUInt32 iv.numIndices.toUInt32 numCtors.toUInt32
        handled := handled.insert n
        for (cName, cIdx) in iv.ctors.zipIdx do
          let some (.ctorInfo cv) := env.find? cName | throw s!"missing ctor `{cName}`"
          let cTyNode ← lowerExpr cv.levelParams cv.type
          let cFlags : UInt8 := if isProp then 1 else 0
          let _ ← addDep cName 4 cFlags cv.levelParams.length.toUInt16 cTyNode noneU32 #[]
            indDepId cIdx.toUInt32 cv.numFields.toUInt32
          handled := handled.insert cName
        if let some (.recInfo rv) := env.find? (mkRecName n) then
          let rTyNode ← lowerExpr rv.levelParams rv.type
          let _ ← addDep (mkRecName n) 5 0 rv.levelParams.length.toUInt16 rTyNode noneU32
            #[numCtors.toUInt32, 1] indDepId iv.numParams.toUInt32 iv.numIndices.toUInt32
          handled := handled.insert (mkRecName n)
        if n == declName then
          primaryDigest := (← get).deps[indDepId.toNat]!.stmtDigest
          let (sTy, lTy, _) ← emitTyping noneU32 #[] tyNode n.toString
          let _ ← addStep 6 1 (lTy + 1) noneU32 #[indDepId, sTy, noneU32, noneU32, noneU32, noneU32, noneU32, noneU32]
            s!"D_DECL_IND({n})"
      | .ctorInfo _ | .recInfo _ =>
        -- Handled atomically alongside its parent `.inductInfo`
        pure ()
      | _ =>
        let uparams := ci.levelParams
        let tyNode ← lowerExpr uparams ci.type
        let (kind, flags, valNode) ← match ci with
          | .axiomInfo _ => pure (0, (2 : UInt8), noneU32)
          | .defnInfo dv => pure (1, (0 : UInt8), ← lowerExpr uparams dv.value)
          | .thmInfo tv => pure (2, (0 : UInt8), ← lowerExpr uparams tv.value)
          | _ => throw s!"unsupported declaration kind for `{n}`"
        let depId ← addDep n kind flags uparams.length.toUInt16 tyNode valNode #[] 0 0 0
        handled := handled.insert n
        if n == declName then
          let st ← get
          primaryDigest := st.deps[depId.toNat]!.stmtDigest
          let (sTy, lTy, _) ← emitTyping noneU32 #[] tyNode n.toString
          if valNode != noneU32 then
            let (sVal, lVal, _) ← emitTyping noneU32 #[] valNode n.toString
            let dLvl := (Nat.max lTy.toNat lVal.toNat + 1).toUInt32
            let _ ← addStep 6 1 dLvl noneU32 #[depId, sTy, sVal, noneU32, noneU32, noneU32, noneU32, noneU32]
              s!"D_DECL({n})"
          else
            let _ ← addStep 6 1 (lTy + 1) noneU32 #[depId, sTy, noneU32, noneU32, noneU32, noneU32, noneU32, noneU32]
              s!"D_DECL({n})"
    return primaryDigest

  match runM.run {} with
  | .error e => throw e
  | .ok (primaryDigest, finalState) =>
    return (serializeState finalState primaryDigest, finalState.view.toJsonString)

end SiliconIR.Lower
