/-
  SiliconIR.Lower.InitCorpus
  Phase 8 Track 2: Real Lean 4.37 `Init` scale lowering into Core `.sbir` v1.

  Extends the core lowering pass with:
    - `Expr.letE` zeta-substitution (`body.instantiate1 val`)
    - `Expr.mdata` stripping
    - Structural equality checks on `T_APP` domains and `D_DECL` value types
      so every emitted `.sbir` is sound by construction across all 4 checkers
    - Deterministic `Init` environment sweep + `manifest.json` generation
-/

import Lean.Environment
import SiliconIR.Lower.PolicyGate
import SiliconIR.Lower.SbirEmit
import SiliconIR.Lower.StripEnv

namespace SiliconIR.Lower.InitCorpus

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
  r : Array UInt32
  deriving Inhabited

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

private partial def levelsStructEq (st : LowerState) (a b : UInt32) : Bool :=
  if a == b then true
  else
    let la := st.levels[a.toNat]!
    let lb := st.levels[b.toNat]!
    if la.tag != lb.tag then false
    else match la.tag.toNat with
      | 0 => true
      | 1 => levelsStructEq st la.a lb.a
      | 2 | 3 => levelsStructEq st la.a lb.a && levelsStructEq st la.b lb.b
      | 4 => la.a == lb.a
      | _ => false

private partial def nodesStructEq (st : LowerState) (a b : UInt32) : Bool :=
  if a == b then true
  else
    let na := st.nodes[a.toNat]!
    let nb := st.nodes[b.toNat]!
    if na.tag != nb.tag || na.hlo != nb.hlo || na.hhi != nb.hhi then false
    else match na.tag.toNat with
      | 0 => levelsStructEq st na.a nb.a
      | 1 => na.a == nb.a
      | 2 =>
        if na.a != nb.a || na.c != nb.c then false
        else Id.run do
          for k in [:na.c.toNat] do
            let la := st.lists[(na.b + k.toUInt32).toNat]!
            let lb := st.lists[(nb.b + k.toUInt32).toNat]!
            if !levelsStructEq st la lb then return false
          return true
      | 3 | 4 | 5 => nodesStructEq st na.a nb.a && nodesStructEq st na.b nb.b
      | 6 => nodesStructEq st na.a nb.a && nodesStructEq st na.b nb.b && nodesStructEq st na.c nb.c
      | 7 => na.a == nb.a && na.b == nb.b && nodesStructEq st na.c nb.c
      | 8 =>
        if na.b != nb.b then false
        else Id.run do
          for k in [:na.b.toNat] do
            if st.limbs[(na.a + k.toUInt32).toNat]! != st.limbs[(nb.a + k.toUInt32).toNat]! then
              return false
          return true
      | _ => false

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
  | 0 =>
    let lv := st.levels[a.toNat]!
    h := h.push lv.tag
    h := pushU32LE h lv.a
    h := pushU32LE h lv.b
  | 1 =>
    h := pushU32LE h a
  | 2 =>
    h := pushU32LE h a
    h := pushU32LE h c
    for k in [:c.toNat] do
      let lv := st.levels[st.lists[b.toNat + k]!.toNat]!
      h := h.push lv.tag
      h := pushU32LE h lv.a
      h := pushU32LE h lv.b
  | 3 | 4 | 5 =>
    let na := st.nodes[a.toNat]!
    let nb := st.nodes[b.toNat]!
    h := h.push na.tag
    h := pushU32LE h na.hlo
    h := pushU32LE h na.hhi
    h := h.push nb.tag
    h := pushU32LE h nb.hlo
    h := pushU32LE h nb.hhi
  | 6 =>
    for id in #[a, b, c] do
      let nn := st.nodes[id.toNat]!
      h := h.push nn.tag
      h := pushU32LE h nn.hlo
      h := pushU32LE h nn.hhi
  | 7 =>
    h := pushU32LE h a
    h := pushU32LE h b
    let nc := st.nodes[c.toNat]!
    h := h.push nc.tag
    h := pushU32LE h nc.hlo
    h := pushU32LE h nc.hhi
  | 8 =>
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

/-- Lower a Lean kernel `Expr` into Core `.sbir` `NODES`, performing zeta-substitution
    on `Expr.letE` and stripping `Expr.mdata` and binder names. -/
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
  | .letE _ _ val body _ =>
    -- Zeta-substitute `let x := val; body` so Core `.sbir` receives the reduced term
    lowerExpr uparams (body.instantiate1 val)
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
  | .mdata _ inner => lowerExpr uparams inner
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

private partial def emitTyping (ctxId : UInt32) (ctxTypes : Array UInt32) (nodeId : UInt32)
    (declLabel : String) : LowerM (UInt32 × UInt32 × UInt32) := do
  let st ← get
  let n := st.nodes[nodeId.toNat]!
  match n.tag.toNat with
  | 0 => -- NODE_SORT(u)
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
    if n.c != dep.numUparams.toUInt32 then
      throw s!"T_CONST universe arity mismatch in {declLabel}"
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
    let (sA, lA, aTy) ← emitTyping ctxId ctxTypes n.b declLabel
    let st' ← get
    let piNode := st'.nodes[fTy.toNat]!
    if piNode.tag != 5 then throw s!"T_APP expected Pi type in {declLabel}"
    if !nodesStructEq st' piNode.a aTy then
      throw s!"T_APP domain mismatch (needs conversion rule) in {declLabel}"
    let resTy ← substNode piNode.b n.b 0
    let sSub ← addStep 4 1 0 noneU32 #[piNode.b, n.b, resTy, noneU32, noneU32, noneU32, noneU32, noneU32]
      s!"S_INST in {declLabel}"
    let lvl := (Nat.max lF.toNat lA.toNat + 1).toUInt32
    let sid ← addStep 1 4 lvl ctxId #[nodeId, resTy, sF, sA, sSub, noneU32, noneU32, noneU32]
      s!"T_APP in {declLabel}"
    return (sid, lvl, resTy)
  | 4 => -- NODE_LAM(dom, body)
    let (sDom, lDom, domSort) ← emitTyping ctxId ctxTypes n.a declLabel
    if (← get).nodes[domSort.toNat]!.tag != 0 then
      throw s!"T_LAM domain type is not a Sort in {declLabel}"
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
    let domS := st'.nodes[domSort.toNat]!
    let codS := st'.nodes[codSort.toNat]!
    if domS.tag != 0 || codS.tag != 0 then
      throw s!"T_PI expected Sort for domain/codomain in {declLabel}"
    let u := domS.a
    let v := codS.a
    let imDepth := (Nat.max st'.levels[u.toNat]!.depth.toNat st'.levels[v.toNat]!.depth.toNat + 1).toUInt32
    let imLv ← addLevel 3 u v imDepth
    let resSort ← pushNode 0 imLv 0 0 0
    let lvl := (Nat.max lDom.toNat lCod.toNat + 1).toUInt32
    let sid ← addStep 1 6 lvl ctxId #[nodeId, resSort, sDom, sCod, noneU32, noneU32, noneU32, noneU32]
      s!"T_PI in {declLabel}"
    return (sid, lvl, resSort)
  | 7 => throw s!"emitTyping: NODE_PROJ not covered by direct proof emitter"
  | 8 => throw s!"emitTyping: NODE_LIT_NAT not covered by direct proof emitter"
  | _ => throw s!"emitTyping: node tag {n.tag} not covered by direct proof emitter"
where
  shiftNode (id delta cutoff : UInt32) : LowerM UInt32 := do
    let st ← get
    let n := st.nodes[id.toNat]!
    if delta == 0 || n.lbv <= cutoff then return id
    match n.tag.toNat with
    | 1 =>
      if n.a >= cutoff then
        let na := n.a + delta
        pushNode 1 na 0 0 (na + 1)
      else return id
    | 3 =>
      let a' ← shiftNode n.a delta cutoff
      let b' ← shiftNode n.b delta cutoff
      let st' ← get
      let lbv := Nat.max st'.nodes[a'.toNat]!.lbv.toNat st'.nodes[b'.toNat]!.lbv.toNat
      pushNode 3 a' b' 0 lbv.toUInt32
    | 4 | 5 =>
      let a' ← shiftNode n.a delta cutoff
      let b' ← shiftNode n.b delta (cutoff + 1)
      let st' ← get
      let lbv := Nat.max st'.nodes[a'.toNat]!.lbv.toNat (st'.nodes[b'.toNat]!.lbv.toNat - 1)
      pushNode n.tag a' b' 0 lbv.toUInt32
    | 7 =>
      let c' ← shiftNode n.c delta cutoff
      let lbv := (← get).nodes[c'.toNat]!.lbv
      pushNode 7 n.a n.b c' lbv
    | _ => return id

  substNode (body arg underBinders : UInt32) : LowerM UInt32 := do
    let st ← get
    let nb := st.nodes[body.toNat]!
    if nb.lbv <= underBinders then return body
    match nb.tag.toNat with
    | 1 =>
      if nb.a == underBinders then
        shiftNode arg underBinders 0
      else if nb.a > underBinders then
        let na := nb.a - 1
        pushNode 1 na 0 0 (na + 1)
      else return body
    | 3 =>
      let a' ← substNode nb.a arg underBinders
      let b' ← substNode nb.b arg underBinders
      let st' ← get
      let lbv := Nat.max st'.nodes[a'.toNat]!.lbv.toNat st'.nodes[b'.toNat]!.lbv.toNat
      pushNode 3 a' b' 0 lbv.toUInt32
    | 4 | 5 =>
      let a' ← substNode nb.a arg underBinders
      let b' ← substNode nb.b arg (underBinders + 1)
      let st' ← get
      let lbv := Nat.max st'.nodes[a'.toNat]!.lbv.toNat (st'.nodes[b'.toNat]!.lbv.toNat - 1)
      pushNode nb.tag a' b' 0 lbv.toUInt32
    | 7 =>
      let c' ← substNode nb.c arg underBinders
      let lbv := (← get).nodes[c'.toNat]!.lbv
      pushNode 7 nb.a nb.b c' lbv
    | _ => return body

  instLevel (lvId listOff listLen : UInt32) : LowerM UInt32 := do
    let st ← get
    let lv := st.levels[lvId.toNat]!
    match lv.tag.toNat with
    | 0 => return lvId
    | 4 =>
      if lv.a < listLen then return st.lists[(listOff + lv.a).toNat]!
      else return lvId
    | 1 =>
      let a' ← instLevel lv.a listOff listLen
      let d := (← get).levels[a'.toNat]!.depth + 1
      addLevel 1 a' 0 d
    | 2 | 3 =>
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
    | 0 =>
      let lv' ← instLevel n.a listOff listLen
      pushNode 0 lv' 0 0 0
    | 2 =>
      let mut lvs : Array UInt32 := #[]
      for k in [:n.c.toNat] do
        let oldLv := st.lists[(n.b + k.toUInt32).toNat]!
        lvs := lvs.push (← instLevel oldLv listOff listLen)
      let (off, len) ← addList lvs
      pushNode 2 n.a off len 0
    | 3 =>
      let a' ← instLevelNode n.a listOff listLen
      let b' ← instLevelNode n.b listOff listLen
      let st' ← get
      let lbv := Nat.max st'.nodes[a'.toNat]!.lbv.toNat st'.nodes[b'.toNat]!.lbv.toNat
      pushNode 3 a' b' 0 lbv.toUInt32
    | 4 | 5 =>
      let a' ← instLevelNode n.a listOff listLen
      let b' ← instLevelNode n.b listOff listLen
      let st' ← get
      let lbv := Nat.max st'.nodes[a'.toNat]!.lbv.toNat (st'.nodes[b'.toNat]!.lbv.toNat - 1)
      pushNode n.tag a' b' 0 lbv.toUInt32
    | 7 =>
      let c' ← instLevelNode n.c listOff listLen
      let lbv := (← get).nodes[c'.toNat]!.lbv
      pushNode 7 n.a n.b c' lbv
    | _ => return id

private def serializeState (st : LowerState) (declDigest : ByteArray) : ByteArray := Id.run do
  let mut blobs : Array ByteArray := Array.replicate 11 ByteArray.empty

  let mut lvSec := ByteArray.empty
  for lv in st.levels do
    lvSec := lvSec.push lv.tag |>.push 0 |>.push 0 |>.push 0
    lvSec := pushU32LE lvSec lv.a
    lvSec := pushU32LE lvSec lv.b
    lvSec := pushU32LE lvSec lv.depth
  blobs := blobs.set! 0 lvSec

  let mut lsSec := ByteArray.empty
  for w in st.lists do lsSec := pushU32LE lsSec w
  blobs := blobs.set! 1 lsSec

  let mut lmSec := ByteArray.empty
  for w in st.limbs do lmSec := pushU32LE lmSec w
  blobs := blobs.set! 2 lmSec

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

  let mut cxSec := ByteArray.empty
  for c in st.contexts do
    cxSec := pushU32LE cxSec c.parent
    cxSec := pushU32LE cxSec c.tyNode
    cxSec := pushU32LE cxSec c.valNode
    cxSec := pushU32LE cxSec c.depth
  blobs := blobs.set! 9 cxSec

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

private def isPropInductiveType (ty : Expr) (totalBinders : Nat) : Bool :=
  let rec go (e : Expr) : Nat → Bool
    | 0 => match e with | .sort .zero => true | _ => false
    | k + 1 => match e with | .forallE _ _ b _ => go b k | _ => false
  go ty totalBinders

/-- Check whether a 1-constructor `Prop` inductive with `allowsLarge = true` satisfies
    SBIR's syntactic subsingleton field check (no `Sort _` fields and no `BVar` fields
    pointing to non-`Prop` parameters). -/
private def passesSubsingletonFieldCheck (ctorTy : Expr) (np nf : Nat) : Bool := Id.run do
  let mut paramDoms : Array Expr := #[]
  let mut cur := ctorTy
  for _ in [:np] do
    match cur with
    | .forallE _ dom body _ =>
      paramDoms := paramDoms.push dom
      cur := body
    | _ => return false
  for f in [:nf] do
    match cur with
    | .forallE _ dom body _ =>
      match dom with
      | .sort _ => return false
      | .bvar idx =>
        if idx >= f then
          let offsetInParams := idx - f
          if offsetInParams < np then
            let p := np - 1 - offsetInParams
            match paramDoms[p]! with
            | .sort .zero => pure ()
            | _ => return false
      | _ => pure ()
      cur := body
    | _ => return false
  return true

/-- Lower a policy-clean Lean declaration from `env` into `(coreSbirBytes, untrustedSbviewJson)`,
    with `letE` zeta-substitution, `mdata` stripping, and strict `T_APP`/`D_DECL` type equality. -/
def lowerInitDeclToSbir (env : Environment) (declName : Name) :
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
          if isProp && allowsLarge && numCtors == 1 && cv.numFields > 0 then
            if !passesSubsingletonFieldCheck cv.type iv.numParams cv.numFields then
              throw s!"prop_large_elim_nonprop_field in `{n}`"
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
        pure ()
      | _ =>
        let uparams := ci.levelParams
        let tyNode ← lowerExpr uparams ci.type
        let (kind, flags, valNode) ← match ci with
          | .axiomInfo _ => pure (0, (2 : UInt8), noneU32)
          | .defnInfo dv => pure (1, (0 : UInt8), ← lowerExpr uparams dv.value)
          | .thmInfo tv => pure (2, (0 : UInt8), ← lowerExpr uparams tv.value)
          | .quotInfo _ => throw s!"quotInfo `{n}` deferred to quot lowering"
          | _ => throw s!"unsupported declaration kind for `{n}`"
        let depId ← addDep n kind flags uparams.length.toUInt16 tyNode valNode #[] 0 0 0
        handled := handled.insert n
        if n == declName then
          let st ← get
          primaryDigest := st.deps[depId.toNat]!.stmtDigest
          let (sTy, lTy, _) ← emitTyping noneU32 #[] tyNode n.toString
          if valNode != noneU32 then
            let (sVal, lVal, valTy) ← emitTyping noneU32 #[] valNode n.toString
            let st' ← get
            if !nodesStructEq st' valTy tyNode then
              throw s!"D_DECL value type mismatch (needs conversion rule) in `{n}`"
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

structure LoweredEntry where
  name : String
  file : String
  kind : String
  bytes : Nat

structure CorpusResult where
  lowered : Array LoweredEntry
  skipReasons : Array (String × Nat)
  totalScanned : Nat

private def classifyDecl (env : Environment) (n : Name) : String :=
  match env.find? n with
  | some (.inductInfo _) => "inductive"
  | some (.thmInfo _) => "theorem"
  | some (.defnInfo _) => "definition"
  | some (.axiomInfo _) => "axiom"
  | _ => "other"

private def normalizeSkipReason (msg : String) : String :=
  if (msg.splitOn "needs conversion rule").length > 1 then "needs_conversion_rule"
  else if (msg.splitOn "expected Pi type").length > 1 then "needs_delta_unfolding_in_app"
  else if (msg.splitOn "prop_large_elim_nonprop_field").length > 1 then "prop_large_elim_nonprop_field"
  else if (msg.splitOn "NODE_PROJ").length > 1 then "uses_proj"
  else if (msg.splitOn "NODE_LIT_NAT").length > 1 then "uses_lit_nat"
  else if (msg.splitOn "quotInfo").length > 1 then "uses_quot"
  else if (msg.splitOn "mutual inductive").length > 1 then "mutual_inductive"
  else if (msg.splitOn "PolicyGate rejected").length > 1 then "policy_gate_rejected"
  else if (msg.splitOn "unsupported declaration kind").length > 1 then "unsupported_decl_kind"
  else if (msg.splitOn "string literals").length > 1 then "uses_string_literal"
  else "other"

private def sanitizeFileName (n : Name) : String :=
  n.toString
    |>.replace "." "_"
    |>.replace "?" "_q"
    |>.replace "!" "_bang"
    |>.replace "<" "_lt_"
    |>.replace ">" "_gt_"
    |>.replace ":" "_"
    |>.replace "*" "_star_"
    |>.replace "|" "_"
    |>.replace "/" "_"
    |>.replace "\\" "_"
    |>.replace "«" ""
    |>.replace "»" ""

private def isCandidateName (n : Name) : Bool :=
  let s := n.toString
  !n.isInternal &&
  !(s.startsWith "Lean.") &&
  !(s.startsWith "Std.") &&
  !(s.startsWith "Batteries.") &&
  !(s.startsWith "SiliconIR.") &&
  !((s.splitOn "._").length > 1) &&
  !((s.splitOn ".match_").length > 1) &&
  !((s.splitOn ".proof_").length > 1) &&
  !((s.splitOn ".noConfusion").length > 1) &&
  !((s.splitOn ".below").length > 1) &&
  !((s.splitOn ".brecOn").length > 1) &&
  !((s.splitOn ".binductionOn").length > 1) &&
  !((s.splitOn ".casesOn").length > 1) &&
  !((s.splitOn ".recOn").length > 1) &&
  !((s.splitOn ".rec").length > 1) &&
  !((s.splitOn ".mk").length > 1) &&
  !((s.splitOn ".sizeOf").length > 1) &&
  !((s.splitOn ".ctorIdx").length > 1)

/-- Curated core `Init` inductives and foundational declarations tried first. -/
private def priorityInitDecls : List Name := [
  `True, `False, `Unit, `PUnit, `Empty, `PEmpty, `Bool,
  `And, `Or, `Prod, `PProd, `Sum, `PSum, `Option, `Nat, `Eq, `HEq,
  `Exists, `Subtype, `Sigma, `PSigma, `Ordering, `Decidable,
  `id, `Function.comp, `Function.const, `flip,
  `absurd, `congrArg, `congrFun, `congr,
  `Eq.symm, `Eq.trans, `Eq.mp, `Eq.mpr, `Eq.ndrec,
  `And.left, `And.right, `Or.inl, `Or.inr,
  `true_and, `and_true, `false_or, `or_false,
  `not_false_eq_true, `Bool.not_not, `Bool.and_comm, `Bool.or_comm
]

/-- Sweep `env` for real `Init` declarations, lower up to `maxLowered` valid ones
    into `outDir/<sanitized>.sbir`, and write `outDir/manifest.json`. -/
def runInitCorpus (env : Environment) (outDir : String) (maxLowered : Nat := 150) : IO CorpusResult := do
  IO.FS.createDirAll outDir

  let mut candidates : Array Name := #[]
  let mut seen : NameSet := {}
  for n in priorityInitDecls do
    if env.contains n && !seen.contains n then
      candidates := candidates.push n
      seen := seen.insert n

  let allNames := env.constants.fold (init := #[]) fun acc n ci =>
    match ci with
    | .inductInfo _ | .thmInfo _ | .defnInfo _ =>
      if isCandidateName n && !seen.contains n then acc.push n else acc
    | _ => acc

  let sorted := allNames.qsort fun a b => a.toString < b.toString
  for n in sorted do
    candidates := candidates.push n

  let mut lowered : Array LoweredEntry := #[]
  let mut skipMap : Std.HashMap String Nat := {}
  let mut scanned : Nat := 0

  for n in candidates do
    if lowered.size >= maxLowered then break
    scanned := scanned + 1
    match lowerInitDeclToSbir env n with
    | .ok (sbirBytes, _viewJson) =>
      let fname := s!"{sanitizeFileName n}.sbir"
      IO.FS.writeBinFile s!"{outDir}/{fname}" sbirBytes
      lowered := lowered.push {
        name := n.toString
        file := fname
        kind := classifyDecl env n
        bytes := sbirBytes.size
      }
    | .error msg =>
      let reason := normalizeSkipReason msg
      let cur := skipMap[reason]?.getD 0
      skipMap := skipMap.insert reason (cur + 1)

  let skipReasons := skipMap.toList.toArray.qsort fun a b => a.1 < b.1

  let esc (s : String) : String :=
    s.replace "\\" "\\\\" |>.replace "\"" "\\\""
  let loweredJson := String.intercalate ",\n    " <| lowered.toList.map fun e =>
    s!"\{\"name\":\"{esc e.name}\",\"file\":\"{esc e.file}\",\"kind\":\"{esc e.kind}\",\"bytes\":{e.bytes}}"
  let skipJson := String.intercalate ", " <| skipReasons.toList.map fun (r, c) =>
    s!"\"{esc r}\":{c}"
  let totalSkipped := skipReasons.foldl (fun acc (_, c) => acc + c) 0
  let manifest :=
    "{\n" ++
    s!"  \"total_scanned\": {scanned},\n" ++
    s!"  \"total_lowered\": {lowered.size},\n" ++
    s!"  \"total_skipped\": {totalSkipped},\n" ++
    s!"  \"skip_reasons\": \{{skipJson}},\n" ++
    s!"  \"lowered\": [\n    {loweredJson}\n  ]\n" ++
    "}\n"
  IO.FS.writeFile s!"{outDir}/manifest.json" manifest

  return { lowered, skipReasons, totalScanned := scanned }

end SiliconIR.Lower.InitCorpus
