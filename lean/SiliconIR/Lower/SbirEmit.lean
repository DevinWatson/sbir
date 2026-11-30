/-
  SiliconIR.Lower.SbirEmit
  Pure-Lean FIPS 180-4 SHA-256 and SBIR v1 flat binary serializer.
  Emits 16-byte-aligned `.sbir` files directly from Lean 4.37 (`VmEnv` + `List VmOp`)
  with zero external dependencies, ready for offline verification by `sbir-cli` and `sbir_ref.py`.
-/

import SiliconIR.EvalVM.Spec

namespace SiliconIR.Lower

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

@[inline] private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

/-- Pure-Lean FIPS 180-4 SHA-256 returning a 32-byte `ByteArray`. -/
def sha256 (input : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := input.size.toUInt64 * 8
  let mut msg := input
  msg := msg.push 0x80
  while msg.size % 64 != 56 do
    msg := msg.push 0x00
  for i in [:8] do
    let shift : UInt64 := ((7 - i) * 8).toUInt64
    msg := msg.push ((bitLen >>> shift).toUInt8)

  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19

  let numBlocks := msg.size / 64
  for blk in [:numBlocks] do
    let base := blk * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [:16] do
      let o := base + i * 4
      let b0 := msg.get! o |>.toUInt32
      let b1 := msg.get! (o + 1) |>.toUInt32
      let b2 := msg.get! (o + 2) |>.toUInt32
      let b3 := msg.get! (o + 3) |>.toUInt32
      w := w.set! i ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
      let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)

    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut hh := h7
    for i in [:64] do
      let s1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let t1 := hh + s1 + ch + sha256K[i]! + w[i]!
      let s0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2 := s0 + maj
      hh := g
      g := f
      f := e
      e := d + t1
      d := c
      c := b
      b := a
      a := t1 + t2

    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + hh

  let mut out := ByteArray.emptyWithCapacity 32
  for word in #[h0, h1, h2, h3, h4, h5, h6, h7] do
    out := out.push ((word >>> 24).toUInt8)
    out := out.push ((word >>> 16).toUInt8)
    out := out.push ((word >>> 8).toUInt8)
    out := out.push (word.toUInt8)
  return out

private def pushU16LE (ba : ByteArray) (v : UInt16) : ByteArray :=
  ba.push v.toUInt8 |>.push (v >>> 8).toUInt8

private def pushU32LE (ba : ByteArray) (v : UInt32) : ByteArray :=
  ba.push v.toUInt8
    |>.push (v >>> 8).toUInt8
    |>.push (v >>> 16).toUInt8
    |>.push (v >>> 24).toUInt8

private def pushI32LE (ba : ByteArray) (v : Int) : ByteArray :=
  let u : UInt32 :=
    if v >= 0 then UInt32.ofNat v.toNat
    else (0 : UInt32) - UInt32.ofNat (-v).toNat
  pushU32LE ba u

private def pushU64LE (ba : ByteArray) (v : UInt64) : ByteArray :=
  let lo : UInt32 := v.toUInt32
  let hi : UInt32 := (v >>> 32).toUInt32
  pushU32LE (pushU32LE ba lo) hi

private def pushZeros (ba : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut out := ba
  for _ in [:n] do
    out := out.push 0
  return out

private def natToCanonicalLimbs (n : Nat) : Array UInt32 := Id.run do
  if n == 0 then return #[]
  let mut out : Array UInt32 := #[]
  let mut cur := n
  while cur > 0 do
    out := out.push (UInt32.ofNat (cur % (1 <<< 32)))
    cur := cur >>> 32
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

/-- Emit a complete, Merkle-signed, 16-byte-aligned `.sbir` v1 binary certificate for an
    `SBIR_EXACT_VM_V1` program asserting that the program evaluates to `Bool.true` (`1`). -/
def emitExactEvalSbir (env : EvalVM.VmEnv) (prog : List EvalVM.VmOp)
    (stepLimit : Nat := 1024) : ByteArray := Id.run do
  let mut limbs : Array UInt32 := #[]
  let mut intSlices : Array (UInt32 × UInt32 × Bool) := #[]
  for z in env.ints do
    let neg := z < 0
    let mag := natToCanonicalLimbs z.natAbs
    let off := limbs.size.toUInt32
    limbs := limbs ++ mag
    intSlices := intSlices.push (off, mag.size.toUInt32, neg)

  let mut bsSec := ByteArray.empty
  for bs in env.bits do
    let words := bs.toU32Words
    let off := limbs.size.toUInt32
    limbs := limbs ++ words
    bsSec := pushU32LE bsSec bs.bitLen.toUInt32
    bsSec := pushU32LE bsSec off
    bsSec := pushU32LE bsSec 0
    bsSec := pushU32LE bsSec 0

  let mut dySec := ByteArray.empty
  for dy in env.dyadics do
    let mLimbs := natToCanonicalLimbs dy.m.natAbs
    let mOff := limbs.size.toUInt32
    limbs := limbs ++ mLimbs
    let eLimbs := natToCanonicalLimbs dy.err
    let eOff := limbs.size.toUInt32
    limbs := limbs ++ eLimbs
    let signByte : UInt8 := if mLimbs.size == 0 || dy.m >= 0 then 0 else 1
    dySec := dySec.push signByte |>.push 0 |>.push 0 |>.push 0
    dySec := pushU32LE dySec mOff
    dySec := pushU32LE dySec mLimbs.size.toUInt32
    dySec := pushI32LE dySec dy.mExp
    dySec := pushU32LE dySec eOff
    dySec := pushU32LE dySec eLimbs.size.toUInt32
    dySec := pushI32LE dySec dy.errExp
    dySec := pushU32LE dySec 0

  -- Add canonical Nat literal `1` (true) to limbs & nodes (node 0 = lhs placeholder `1`, node 1 = rhs `1`)
  let oneOff := limbs.size.toUInt32
  limbs := limbs.push 1

  let mut limbsSec := ByteArray.empty
  for w in limbs do
    limbsSec := pushU32LE limbsSec w

  -- Node hash helper for NODE_LIT_NAT(oneOff, 1)
  let mut nh := ByteArray.empty.push 0x03 |>.push 8
  nh := pushU32LE nh 1
  nh := pushU32LE nh 1
  let ndig := sha256 nh
  let hlo := readU32LE ndig 0
  let hhi := readU32LE ndig 4

  let mut nodesSec := ByteArray.empty
  -- Node 0: LitNat(1) (closed lhs carrier), Node 1: LitNat(1) (expected true)
  for _ in [:2] do
    nodesSec := nodesSec.push 8 |>.push 0 |>.push 0 |>.push 0
    nodesSec := pushU32LE nodesSec oneOff
    nodesSec := pushU32LE nodesSec 1
    nodesSec := pushU32LE nodesSec 0
    nodesSec := pushU32LE nodesSec 0 -- lbv = 0 (closed)
    nodesSec := pushU32LE nodesSec hlo
    nodesSec := pushU32LE nodesSec hhi
    nodesSec := pushU32LE nodesSec 0

  -- Engine table: engine_id = 1, exact_integer = 1, max_opcodes = max(prog.length, 64), flags = 0
  let mut engSec := ByteArray.empty
  engSec := pushU32LE engSec 1
  engSec := pushU32LE engSec 1
  engSec := pushU32LE engSec (Nat.max prog.length 64).toUInt32
  engSec := pushU32LE engSec 0

  -- VM_CODE
  let mut vmSec := ByteArray.empty
  let mut pc : UInt32 := 0
  for op in prog do
    let (code, s0, s1) : (UInt16 × UInt32 × UInt32) := match op with
      | .loadInt i =>
        let (off, len, neg) := intSlices[i]!
        (if neg then 2 else 1, off, len)
      | .loadBits i => (3, i.toUInt32, 0)
      | .loadDyadic i => (4, i.toUInt32, 0)
      | .intAdd a b => (10, a.toUInt32, b.toUInt32)
      | .intSub a b => (11, a.toUInt32, b.toUInt32)
      | .intMul a b => (12, a.toUInt32, b.toUInt32)
      | .intEq a b => (17, a.toUInt32, b.toUInt32)
      | .intLt a b => (18, a.toUInt32, b.toUInt32)
      | .intLe a b => (19, a.toUInt32, b.toUInt32)
      | .bvAnd a b => (20, a.toUInt32, b.toUInt32)
      | .bvOr a b => (21, a.toUInt32, b.toUInt32)
      | .bvXor a b => (22, a.toUInt32, b.toUInt32)
      | .bvNot a => (23, a.toUInt32, 0)
      | .bvShl a sh => (24, a.toUInt32, sh.toUInt32)
      | .bvShr a sh => (25, a.toUInt32, sh.toUInt32)
      | .bvAdd a b => (26, a.toUInt32, b.toUInt32)
      | .bvMul a b => (27, a.toUInt32, b.toUInt32)
      | .bvClmul a b => (28, a.toUInt32, b.toUInt32)
      | .bvEq a b => (29, a.toUInt32, b.toUInt32)
      | .dyAdd a b => (30, a.toUInt32, b.toUInt32)
      | .dySub a b => (31, a.toUInt32, b.toUInt32)
      | .dyMul a b => (32, a.toUInt32, b.toUInt32)
      | .dySqr a => (33, a.toUInt32, 0)
      | .dyNeg a => (34, a.toUInt32, 0)
      | .dyLt a b => (35, a.toUInt32, b.toUInt32)
      | .dyLe a b => (36, a.toUInt32, b.toUInt32)
      | .dyStrictPos a => (37, a.toUInt32, 0)
      | .dyContainsZero a => (38, a.toUInt32, 0)
      | .boolNot a => (40, a.toUInt32, 0)
      | .boolAnd a b => (41, a.toUInt32, b.toUInt32)
      | .boolOr a b => (42, a.toUInt32, b.toUInt32)
    vmSec := pushU16LE vmSec code
    vmSec := pushU16LE vmSec 0
    vmSec := pushU32LE vmSec pc
    vmSec := pushU32LE vmSec s0
    vmSec := pushU32LE vmSec s1
    pc := pc + 1

  -- STEPS: Step 0 = E_EVAL(node0, node1, engine=1, pc_start=0, pc_len=pc, step_limit)
  --        Step 1 = C_EVAL(node0, node1, step0) at stratum level 1
  let noneU32 : UInt32 := 0xFFFFFFFF
  let mut stepsSec := ByteArray.empty
  -- Step 0 (E_EVAL, kind=5, rule=1, level=0, ctx=NONE)
  stepsSec := stepsSec.push 5 |>.push 1 |>.push 0 |>.push 0
  stepsSec := pushU32LE stepsSec 0
  stepsSec := pushU32LE stepsSec noneU32
  for x in #[0, 1, 1, 0, pc, stepLimit.toUInt32, noneU32, noneU32] do
    stepsSec := pushU32LE stepsSec x
  stepsSec := pushU32LE stepsSec 0
  -- Step 1 (C_EVAL, kind=3, rule=11, level=1, ctx=NONE)
  stepsSec := stepsSec.push 3 |>.push 11 |>.push 0 |>.push 0
  stepsSec := pushU32LE stepsSec 1
  stepsSec := pushU32LE stepsSec noneU32
  for x in #[0, 1, 0, noneU32, noneU32, noneU32, noneU32, noneU32] do
    stepsSec := pushU32LE stepsSec x
  stepsSec := pushU32LE stepsSec 0

  let recSizes : Array UInt32 := #[16, 4, 4, 16, 32, 32, 64, 16, 16, 16, 48]
  let blobs : Array ByteArray := #[
    ByteArray.empty, -- 0 LEVELS
    ByteArray.empty, -- 1 LISTS
    limbsSec,        -- 2 LIMBS
    bsSec,           -- 3 BITSTRINGS
    dySec,           -- 4 DYADICS
    nodesSec,        -- 5 NODES
    ByteArray.empty, -- 6 DEPS
    engSec,          -- 7 ENGINE_TABLE
    vmSec,           -- 8 VM_CODE
    ByteArray.empty, -- 9 CONTEXTS
    stepsSec         -- 10 STEPS
  ]
  let counts : Array UInt32 := #[
    0, 0, limbs.size.toUInt32, env.bits.size.toUInt32, env.dyadics.size.toUInt32,
    2, 0, 1, pc, 0, 2
  ]

  let flags : UInt32 := 1 -- HEADER_FLAG_HAS_E_EVAL
  let stepBudget : UInt32 := 1_000_000
  let maxLimbs : UInt32 := 4096
  let levelBudget : UInt32 := 4096
  let maxCtxDepth : UInt32 := 1024

  let mut leaf0Buf := ByteArray.empty.push 0x00
  leaf0Buf := pushU32LE leaf0Buf 1
  leaf0Buf := pushU32LE leaf0Buf flags
  leaf0Buf := pushU32LE leaf0Buf stepBudget
  leaf0Buf := pushU32LE leaf0Buf maxLimbs
  leaf0Buf := pushU32LE leaf0Buf levelBudget
  leaf0Buf := pushU32LE leaf0Buf maxCtxDepth
  leaf0Buf := pushZeros leaf0Buf 32 -- decl_digest
  let mut leaves : Array ByteArray := #[sha256 leaf0Buf]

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
    let padded := ((curOff + blen + 15) / 16) * 16
    curOff := padded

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
  out := pushZeros out 32 -- decl_digest
  out := pushZeros out 24 -- reserved1
  out := out ++ dirSec
  for i in [:11] do
    let blob := blobs[i]!
    out := out ++ blob
    let rem := out.size % 16
    if rem != 0 then
      out := pushZeros out (16 - rem)
  return out

end SiliconIR.Lower
