#!/usr/bin/env python3
"""Clean-room minimal independent reference verifier for SBIR v1 (.sbir).

Written directly from spec/SBIR_v1.md and spec/RULE_TABLE_v1.md without sharing code
with the Rust checker. Zero floating-point operations: exact Python `int` only.

PARTIAL by design: it implements the header/section/Merkle checks, the E_EVAL,
C_EVAL and C_REFL step rules and a subset of VM opcodes (see IMPLEMENTED_RULES
and run_vm). A certificate that uses any other rule or opcode gets
INCONCLUSIVE (2), never ACCEPT, so a quorum "unanimous ACCEPT" that includes
this checker is only reached by certificates inside that subset.

Exit codes (matching leanprover/lean-kernel-arena):
  0 = ACCEPT
  1 = REJECT
  2 = INCONCLUSIVE / DECLINED
"""

import hashlib
import json
import struct
import sys
from pathlib import Path

MAGIC = b"SBIR\x00\x00v1"
SECTION_COUNT = 11
HEADER_SIZE = 128
SECTION_ENTRY_SIZE = 64
DIR_END = HEADER_SIZE + SECTION_COUNT * SECTION_ENTRY_SIZE
NONE = 0xFFFFFFFF

SECTION_RECORD_SIZES = [16, 4, 4, 16, 32, 32, 64, 16, 16, 16, 48]


class Reject(Exception):
    def __init__(self, reason: str, loc: int = 0):
        super().__init__(reason)
        self.reason = reason
        self.loc = loc


class Inconclusive(Exception):
    def __init__(self, reason: str, loc: int = 0):
        super().__init__(reason)
        self.reason = reason
        self.loc = loc


def merkle_internal(left: bytes, right: bytes) -> bytes:
    return hashlib.sha256(b"\x01" + left + right).digest()


def merkle_root_12(leaves: list[bytes]) -> bytes:
    l1 = [merkle_internal(leaves[2 * i], leaves[2 * i + 1]) for i in range(6)]
    l2 = [merkle_internal(l1[2 * i], l1[2 * i + 1]) for i in range(3)]
    l3_0 = merkle_internal(l2[0], l2[1])
    l3_1 = merkle_internal(l2[2], l2[2])
    return merkle_internal(l3_0, l3_1)


def limbs_to_int(limbs: list[int], off: int, length: int, max_limbs: int) -> int:
    if length > max_limbs:
        raise Inconclusive("LimbOverflow")
    if off + length > len(limbs):
        raise Reject("LimbOutOfBounds")
    if length > 0 and limbs[off + length - 1] == 0:
        raise Reject("NonCanonicalLimbs")
    val = 0
    for i in range(length - 1, -1, -1):
        val = (val << 32) | limbs[off + i]
    return val


def int_check_cap(v: int, max_limbs: int) -> int:
    if abs(v).bit_length() > max_limbs * 32:
        raise Inconclusive("LimbOverflow")
    return v


def clmul_mod(a: int, b: int, bit_len: int) -> int:
    mask = (1 << bit_len) - 1
    out = 0
    x = a & mask
    y = b & mask
    shift = 0
    while x:
        if x & 1:
            out ^= (y << shift) & mask
        x >>= 1
        shift += 1
    return out


class Dyadic:
    """Exact closed interval [m * 2^me - err * 2^ee, m * 2^me + err * 2^ee]."""

    def __init__(self, m: int, me: int, err: int, ee: int):
        assert err >= 0
        self.m = m
        self.me = me
        self.err = err
        self.ee = ee

    def _shift(self, hi: int, lo: int, max_limbs: int) -> int:
        d = hi - lo
        if d < 0 or d > max_limbs * 32:
            raise Inconclusive("LimbOverflow")
        return d

    def neg(self) -> "Dyadic":
        return Dyadic(-self.m, self.me, self.err, self.ee)

    def add(self, other: "Dyadic", max_limbs: int) -> "Dyadic":
        me = min(self.me, other.me)
        m = int_check_cap(
            (self.m << self._shift(self.me, me, max_limbs))
            + (other.m << self._shift(other.me, me, max_limbs)),
            max_limbs,
        )
        ee = min(self.ee, other.ee)
        err = int_check_cap(
            (self.err << self._shift(self.ee, ee, max_limbs))
            + (other.err << self._shift(other.ee, ee, max_limbs)),
            max_limbs,
        )
        return Dyadic(m, me, err, ee)

    def sub(self, other: "Dyadic", max_limbs: int) -> "Dyadic":
        return self.add(other.neg(), max_limbs)

    def mul(self, other: "Dyadic", max_limbs: int) -> "Dyadic":
        m = int_check_cap(self.m * other.m, max_limbs)
        me = self.me + other.me
        e1 = self.me + other.ee
        e2 = other.me + self.ee
        e3 = self.ee + other.ee
        ee = min(e1, e2, e3)
        t1 = int_check_cap(abs(self.m) * other.err, max_limbs) << self._shift(e1, ee, max_limbs)
        t2 = int_check_cap(abs(other.m) * self.err, max_limbs) << self._shift(e2, ee, max_limbs)
        t3 = int_check_cap(self.err * other.err, max_limbs) << self._shift(e3, ee, max_limbs)
        err = int_check_cap(t1 + t2 + t3, max_limbs)
        return Dyadic(m, me, err, ee)

    def endpoints(self, base: int, max_limbs: int) -> tuple[int, int]:
        ms = int_check_cap(self.m << self._shift(self.me, base, max_limbs), max_limbs)
        es = int_check_cap(self.err << self._shift(self.ee, base, max_limbs), max_limbs)
        return (int_check_cap(ms - es, max_limbs), int_check_cap(ms + es, max_limbs))

    def strictly_lt(self, other: "Dyadic", max_limbs: int) -> bool:
        base = min(self.me, self.ee, other.me, other.ee)
        _, a_hi = self.endpoints(base, max_limbs)
        b_lo, _ = other.endpoints(base, max_limbs)
        return a_hi < b_lo

    def certified_le(self, other: "Dyadic", max_limbs: int) -> bool:
        base = min(self.me, self.ee, other.me, other.ee)
        _, a_hi = self.endpoints(base, max_limbs)
        b_lo, _ = other.endpoints(base, max_limbs)
        return a_hi <= b_lo

    def strictly_pos(self, max_limbs: int) -> bool:
        base = min(self.me, self.ee)
        lo, _ = self.endpoints(base, max_limbs)
        return lo > 0

    def contains_zero(self, max_limbs: int) -> bool:
        base = min(self.me, self.ee)
        lo, hi = self.endpoints(base, max_limbs)
        return lo <= 0 <= hi



# --- Record-level validation (spec/SBIR_v1.md sections 3-5) --------------------
# The canonical-form and bounds checks every other checker applies before any
# step is read. Without them this reference accepted certificates with
# malformed nodes, bit strings, dyadics or reserved bytes.

def _u32(b: bytes, o: int) -> int:
    return struct.unpack_from("<I", b, o)[0]


def _u16(b: bytes, o: int) -> int:
    return struct.unpack_from("<H", b, o)[0]


def validate_records(sec, max_limbs: int, level_budget: int, max_ctx_depth: int) -> None:
    (n_lv, lv), (n_li, li), (n_lb, lb), (n_bs, bs), (n_dy, dy), (n_nd, nd), (n_dp, dp), \
        (_n_en, _en), (n_vm, vm), (n_cx, cx), (n_st, st) = sec

    def limb(i):
        return _u32(lb, 4 * i)

    def list_elem(i):
        return _u32(li, 4 * i)

    def limb_slice_ok(off, ln):
        if ln > max_limbs or off + ln > n_lb or off + ln > 0xFFFFFFFF:
            return False
        return ln == 0 or limb(off + ln - 1) != 0

    def list_slice_ok(off, ln):
        return off + ln <= n_li and off + ln <= 0xFFFFFFFF

    # 1. Levels: DAG over earlier ids, recorded depth matches, within budget.
    depths = []
    for i in range(n_lv):
        o = 16 * i
        if lv[o + 1 : o + 4] != bytes(3):
            raise Reject("NonZeroReserved", i)
        tag, a, b2, depth = lv[o], _u32(lv, o + 4), _u32(lv, o + 8), _u32(lv, o + 12)
        if tag == 0:
            if a != 0 or b2 != 0:
                raise Reject(f"BadLevel({i})")
            exp = 0
        elif tag == 4:
            if b2 != 0:
                raise Reject(f"BadLevel({i})")
            exp = 0
        elif tag == 1:
            if a >= i or b2 != 0:
                raise Reject(f"BadLevel({i})")
            exp = depths[a] + 1
        elif tag in (2, 3):
            if a >= i or b2 >= i:
                raise Reject(f"BadLevel({i})")
            exp = max(depths[a], depths[b2]) + 1
        else:
            raise Reject(f"BadLevel({i})")
        if depth != exp or exp > level_budget:
            raise Reject(f"BadLevel({i})")
        depths.append(depth)

    # 2. Bit strings: in bounds, no bits above bit_len.
    for i in range(n_bs):
        bit_len, woff, bflags, rsv = struct.unpack_from("<IIII", bs, 16 * i)
        if rsv != 0:
            raise Reject("NonZeroReserved", i)
        words = (bit_len + 31) // 32
        if bflags != 0 or words > max_limbs or woff + words > n_lb:
            raise Reject(f"BadBitString({i})")
        rem = bit_len % 32
        if rem and words and (limb(woff + words - 1) >> rem) != 0:
            raise Reject(f"BadBitString({i})")

    # 3. Dyadics: canonical limbs, sign 0/1, no negative zero.
    for i in range(n_dy):
        o = 32 * i
        if dy[o + 1] != 0 or _u16(dy, o + 2) != 0 or _u32(dy, o + 28) != 0:
            raise Reject("NonZeroReserved", i)
        msign, moff, mlen = dy[o], _u32(dy, o + 4), _u32(dy, o + 8)
        eoff, elen = _u32(dy, o + 16), _u32(dy, o + 20)
        if msign > 1 or (mlen == 0 and msign != 0):
            raise Reject(f"BadDyadic({i})")
        if not limb_slice_ok(moff, mlen) or not limb_slice_ok(eoff, elen):
            raise Reject(f"BadDyadic({i})")

    def lv_bytes(lid):
        o = 16 * lid
        return bytes([lv[o]]) + lv[o + 4 : o + 12]

    def node_ref(i):
        o = 32 * i
        return bytes([nd[o]]) + nd[o + 20 : o + 28]

    # 4. Nodes: DAG over earlier ids, loose-bvar count, structural hash.
    lbvs = []
    for i in range(n_nd):
        o = 32 * i
        if _u16(nd, o + 2) != 0 or _u32(nd, o + 28) != 0:
            raise Reject("NonZeroReserved", i)
        tag = nd[o]
        a, b2, c, lbv = _u32(nd, o + 4), _u32(nd, o + 8), _u32(nd, o + 12), _u32(nd, o + 16)
        h64 = nd[o + 20 : o + 28]
        h = hashlib.sha256()
        h.update(b"\x03" + bytes([tag]))
        if tag == 0:  # SORT
            if a >= n_lv or b2 != 0 or c != 0:
                raise Reject(f"BadNode({i})")
            exp = 0
            h.update(lv_bytes(a))
        elif tag == 1:  # BVAR
            if b2 != 0 or c != 0 or a == 0xFFFFFFFF:
                raise Reject(f"BadNode({i})")
            exp = a + 1
            h.update(struct.pack("<I", a))
        elif tag == 2:  # CONST
            if a >= n_dp or not list_slice_ok(b2, c):
                raise Reject(f"BadNode({i})")
            h.update(struct.pack("<II", a, c))
            for k in range(c):
                lid = list_elem(b2 + k)
                if lid >= n_lv:
                    raise Reject(f"BadNode({i})")
                h.update(lv_bytes(lid))
            exp = 0
        elif tag in (3, 4, 5):  # APP, LAM, PI
            if a >= i or b2 >= i or c != 0:
                raise Reject(f"BadNode({i})")
            if tag == 3:
                exp = max(lbvs[a], lbvs[b2])
            else:
                exp = max(lbvs[a], max(lbvs[b2] - 1, 0))
            h.update(node_ref(a) + node_ref(b2))
        elif tag == 6:  # LET
            if a >= i or b2 >= i or c >= i:
                raise Reject(f"BadNode({i})")
            exp = max(lbvs[a], lbvs[b2], max(lbvs[c] - 1, 0))
            h.update(node_ref(a) + node_ref(b2) + node_ref(c))
        elif tag == 7:  # PROJ
            if a >= n_dp or c >= i:
                raise Reject(f"BadNode({i})")
            exp = lbvs[c]
            h.update(struct.pack("<II", a, b2) + node_ref(c))
        elif tag == 8:  # LIT_NAT
            if c != 0 or not limb_slice_ok(a, b2):
                raise Reject(f"BadNode({i})")
            exp = 0
            h.update(struct.pack("<I", b2) + lb[4 * a : 4 * (a + b2)])
        elif tag == 9:  # LIT_BITSTRING
            if a >= n_bs or b2 != 0 or c != 0:
                raise Reject(f"BadNode({i})")
            exp = 0
            bit_len, woff = _u32(bs, 16 * a), _u32(bs, 16 * a + 4)
            words = (bit_len + 31) // 32
            h.update(struct.pack("<I", bit_len) + lb[4 * woff : 4 * (woff + words)])
        elif tag == 10:  # LIT_DYADIC
            if a >= n_dy or b2 != 0 or c != 0:
                raise Reject(f"BadNode({i})")
            exp = 0
            q = 32 * a
            msign, moff, mlen, mexp = dy[q], _u32(dy, q + 4), _u32(dy, q + 8), _u32(dy, q + 12)
            eoff, elen, eexp = _u32(dy, q + 16), _u32(dy, q + 20), _u32(dy, q + 24)
            h.update(bytes([msign]) + struct.pack("<I", mlen) + lb[4 * moff : 4 * (moff + mlen)])
            h.update(struct.pack("<II", mexp, elen) + lb[4 * eoff : 4 * (eoff + elen)])
            h.update(struct.pack("<I", eexp))
        else:
            raise Reject(f"BadNode({i})")
        if lbv != exp:
            raise Reject(f"BadLbv({i})")
        if h.digest()[:8] != h64:
            raise Reject(f"BadNode({i})")
        lbvs.append(lbv)

    # 5. Dependencies: kind, flags, closed nodes, statement digest.
    for i in range(n_dp):
        o = 64 * i
        kind, dflags, nup = dp[o], dp[o + 1], _u16(dp, o + 2)
        ty, val, soff, slen, x0, x1, x2 = struct.unpack_from("<IIIIIII", dp, o + 4)
        if kind > 7 or (dflags & ~0x3F) != 0 or ty >= n_nd or lbvs[ty] != 0:
            raise Reject(f"BadDep({i})")
        if (dflags & 0x10) != 0:
            raise Reject(f"ForbiddenAxiom({i})")
        if val != NONE and (val >= n_nd or lbvs[val] != 0):
            raise Reject(f"BadDep({i})")
        if not list_slice_ok(soff, slen):
            raise Reject(f"BadDep({i})")
        h = hashlib.sha256()
        h.update(b"\x02" + bytes([kind, dflags & ~0x04]) + struct.pack("<H", nup) + node_ref(ty))
        h.update(b"\x01" + node_ref(val) if val != NONE else b"\x00")
        h.update(struct.pack("<IIII", x0, x1, x2, slen) + li[4 * soff : 4 * (soff + slen)])
        if h.digest() != dp[o + 32 : o + 64]:
            raise Reject(f"DepDigestMismatch({i})")

    # 6. Builtin designations (errata 1, spec/RULE_TABLE_v1.md section 2a).
    BUILTIN = 0x20
    seen = set()
    nat = None
    for i in range(n_dp):
        o = 64 * i
        dflags = dp[o + 1]
        if not dflags & BUILTIN:
            continue
        kind, nup = dp[o], _u16(dp, o + 2)
        val, slen, x0, x1, x2 = _u32(dp, o + 8), _u32(dp, o + 16), _u32(dp, o + 20), _u32(dp, o + 24), _u32(dp, o + 28)
        valid_id = x0 in (1, 2, 3) or 17 <= x0 <= 31
        if (dflags != BUILTIN or kind != 0 or val != NONE or nup != 0 or slen != 0
                or x1 != 0 or x2 != 0 or not valid_id or x0 in seen):
            raise Reject("BadBuiltin", i)
        seen.add(x0)
        if x0 == 1:
            nat = i

    def is_type1(n):
        if n >= n_nd or nd[32 * n] != 0:
            return False
        lid = _u32(nd, 32 * n + 4)
        if lid >= n_lv or lv[16 * lid] != 1:
            return False
        z = _u32(lv, 16 * lid + 4)
        return z < n_lv and lv[16 * z] == 0

    def is_nat(n):
        return (nat is not None and n < n_nd and nd[32 * n] == 2
                and _u32(nd, 32 * n + 4) == nat and _u32(nd, 32 * n + 12) == 0)

    def pi(n):
        if n >= n_nd or nd[32 * n] != 5:
            return None
        return _u32(nd, 32 * n + 4), _u32(nd, 32 * n + 8)

    for i in range(n_dp):
        o = 64 * i
        if not dp[o + 1] & BUILTIN:
            continue
        bid, ty = _u32(dp, o + 20), _u32(dp, o + 4)
        if bid in (1, 3):
            ok = is_type1(ty)
        elif bid == 2:
            p1 = pi(ty)
            ok = p1 is not None and is_nat(p1[0]) and is_type1(p1[1])
        elif bid == 26:  # LOG2
            p1 = pi(ty)
            ok = p1 is not None and is_nat(p1[0]) and is_nat(p1[1])
        else:
            p1 = pi(ty)
            p2 = pi(p1[1]) if p1 is not None else None
            ok = p1 is not None and is_nat(p1[0]) and p2 is not None and is_nat(p2[0]) and is_nat(p2[1])
        if not ok:
            raise Reject("BadBuiltin", i)

    # 7. VM code: flags zero.
    for i in range(n_vm):
        if _u16(vm, 16 * i + 2) != 0:
            raise Reject(f"BadVmInstr({i})")

    # 8. Contexts: parent chain over earlier ids, depth within budget.
    cdepths = []
    for i in range(n_cx):
        parent, cty, cval, cdepth = struct.unpack_from("<IIII", cx, 16 * i)
        if cty >= n_nd or (cval != NONE and cval >= n_nd):
            raise Reject(f"BadContext({i})")
        if parent == NONE:
            exp = 1
        else:
            if parent >= i:
                raise Reject(f"BadContext({i})")
            exp = cdepths[parent] + 1
        if cdepth != exp or exp > max_ctx_depth:
            raise Reject(f"BadContext({i})")
        cdepths.append(cdepth)

    # 9. Steps: reserved word zero, context id in range.
    for i in range(n_st):
        o = 48 * i
        if _u32(st, o + 44) != 0:
            raise Reject("NonZeroReserved", i)
        ctx_id = _u32(st, o + 8)
        if ctx_id != NONE and ctx_id >= n_cx:
            raise Reject(f"BadStepOrder({i})")


def verify_sbir_bytes(data: bytes) -> tuple[int, dict]:
    try:
        return 0, _verify_inner(data)
    except Reject as e:
        return 1, {"status": "REJECT", "arena_exit_code": 1, "reason": e.reason, "loc": e.loc}
    except Inconclusive as e:
        return 2, {"status": "INCONCLUSIVE", "arena_exit_code": 2, "reason": e.reason, "loc": e.loc}
    except (IndexError, struct.error, KeyError) as e:
        # An out-of-range index anywhere in the certificate is malformed input.
        return 1, {
            "status": "REJECT",
            "arena_exit_code": 1,
            "reason": f"BadReference({type(e).__name__})",
            "loc": 0,
        }


# The only step rules this reference implements, as (kind, rule) pairs.
# Every other rule of spec/RULE_TABLE_v1.md is NOT checked here, so a
# certificate that uses one gets INCONCLUSIVE: this checker cannot vouch for it.
IMPLEMENTED_RULES = {(5, 1): "E_EVAL", (3, 11): "C_EVAL", (3, 1): "C_REFL"}


def _verify_inner(data: bytes) -> dict:
    if len(data) < DIR_END:
        raise Reject("Truncated")
    if data[:8] != MAGIC:
        raise Reject("BadMagic")
    (
        version,
        flags,
        section_count,
        step_budget,
        max_limbs,
        level_budget,
        max_ctx_depth,
        reserved0,
    ) = struct.unpack_from("<IIIIIIII", data, 8)
    if version != 1 or section_count != SECTION_COUNT or reserved0 != 0:
        raise Reject("BadHeader")
    if (flags & ~0x3) != 0 or data[104:128] != b"\x00" * 24:
        raise Reject("NonZeroReserved")
    if not (
        1 <= step_budget <= 16_777_216
        and 1 <= max_limbs <= 4096
        and 1 <= level_budget <= 65_536
        and 1 <= max_ctx_depth <= 4096
    ):
        raise Reject("BudgetOutOfRange")

    core_merkle = data[40:72]
    decl_digest = data[72:104]

    leaves = [
        hashlib.sha256(
            b"\x00"
            + struct.pack(
                "<IIIIII", version, flags, step_budget, max_limbs, level_budget, max_ctx_depth
            )
            + decl_digest
        ).digest()
    ]

    sec_slices = []
    expected_off = DIR_END
    for i in range(SECTION_COUNT):
        base = HEADER_SIZE + i * SECTION_ENTRY_SIZE
        kind, rsize, rcount, sflags, off, blen = struct.unpack_from("<IIIIQQ", data, base)
        sec_sha = data[base + 32 : base + 64]
        if kind != i or rsize != SECTION_RECORD_SIZES[i] or sflags != 0:
            raise Reject(f"BadSectionHeader({i})")
        if off != expected_off or off % 16 != 0 or blen != rcount * rsize:
            raise Reject(f"BadSectionBounds({i})")
        end = off + blen
        padded = (end + 15) & ~15
        if padded > len(data):
            raise Reject("Truncated")
        if data[end:padded] != b"\x00" * (padded - end):
            raise Reject("NonZeroPadding")
        blob = data[off:end]
        if hashlib.sha256(blob).digest() != sec_sha:
            raise Reject(f"SectionHashMismatch({i})")
        leaves.append(
            hashlib.sha256(
                b"\x00" + struct.pack("<IIIQ", kind, rsize, rcount, blen) + sec_sha
            ).digest()
        )
        sec_slices.append((rcount, blob))
        expected_off = padded

    if expected_off != len(data):
        raise Reject("TrailingBytes")
    if merkle_root_12(leaves) != core_merkle:
        raise Reject("MerkleRootMismatch")

    validate_records(sec_slices, max_limbs, level_budget, max_ctx_depth)

    limbs = list(struct.unpack_from(f"<{sec_slices[2][0]}I", sec_slices[2][1]))
    bitstrings = [
        struct.unpack_from("<IIII", sec_slices[3][1], i * 16) for i in range(sec_slices[3][0])
    ]
    dyadics = [
        struct.unpack_from("<BBHIIiIIiI", sec_slices[4][1], i * 32)
        for i in range(sec_slices[4][0])
    ]
    nodes = [
        struct.unpack_from("<BBHIIIIIII", sec_slices[5][1], i * 32)
        for i in range(sec_slices[5][0])
    ]
    engines = [
        struct.unpack_from("<IIII", sec_slices[7][1], i * 16) for i in range(sec_slices[7][0])
    ]
    for idx, (eid, exact_int, _max_op, eflags) in enumerate(engines):
        if eid == 0 or exact_int != 1 or eflags != 0:
            raise Reject("ForbiddenEngine", idx)

    vm_code = [
        struct.unpack_from("<HHIII", sec_slices[8][1], i * 16) for i in range(sec_slices[8][0])
    ]
    steps = [
        struct.unpack_from("<BBHIIIIIIIIII", sec_slices[10][1], i * 48)
        for i in range(sec_slices[10][0])
    ]

    eval_count = 0
    unimplemented = None
    for idx, st in enumerate(steps):
        kind, rule, _sflags, level, _ctx = st[0], st[1], st[2], st[3], st[4]
        r = st[5:13]
        if (kind, rule) not in IMPLEMENTED_RULES:
            # Keep scanning: a definite error in a later implemented step is
            # still a REJECT. INCONCLUSIVE is reported at the end.
            if unimplemented is None:
                unimplemented = (idx, kind, rule)
            continue
        if kind == 5 and rule == 1:  # E_EVAL
            eval_count += 1
            lhs_id, rhs_id, engine_id, pc_start, pc_len, step_limit = r[0:6]
            if lhs_id >= len(nodes) or rhs_id >= len(nodes):
                raise Reject("BadReference", idx)
            if nodes[lhs_id][6] != 0:  # lbv != 0 (tuple index 6; index 5 is field c)
                raise Reject("NonClosedEval", idx)
            # Errata 2 (spec section 3.5): lhs must be the same literal as rhs.
            if not same_literal(lhs_id, rhs_id, nodes, limbs, bitstrings, dyadics):
                raise Reject("EvalLhsNotRhs", idx)
            if step_limit == 0 or step_limit > step_budget:
                raise Reject("BadStepLimit", idx)
            if not any(
                e[0] == engine_id and e[0] == 1 and e[1] == 1 and pc_len <= e[2] for e in engines
            ):
                raise Reject("UnknownEngine", idx)
            val = run_vm(vm_code, pc_start, pc_len, step_limit, max_limbs, limbs, bitstrings, dyadics)
            if not val_matches_node(val, nodes[rhs_id], limbs, bitstrings, dyadics, max_limbs):
                raise Reject("VmValueMismatch", idx)
        elif kind == 3 and rule == 11:  # C_EVAL
            if r[0] >= len(nodes) or r[1] >= len(nodes):
                raise Reject("BadRef", idx)
            prem = r[2]
            if prem >= idx or steps[prem][3] >= level or steps[prem][0] != 5:
                raise Reject("BadStratumOrPremise", idx)
            if steps[prem][5] != r[0] or steps[prem][6] != r[1]:
                raise Reject("PremiseMismatch", idx)
        elif kind == 3 and rule == 1:  # C_REFL
            if r[0] >= len(nodes) or r[1] >= len(nodes):
                raise Reject("BadRef", idx)
            if r[0] != r[1]:
                raise Reject("PremiseMismatch", idx)

    if unimplemented is not None:
        idx, kind, rule = unimplemented
        raise Inconclusive(f"RuleNotImplementedInReference(kind={kind},rule={rule})", idx)

    return {
        "status": "ACCEPT",
        "arena_exit_code": 0,
        "core_merkle_root": core_merkle.hex(),
        "decl_digest": decl_digest.hex(),
        "steps_checked": len(steps),
        "eval_steps_checked": eval_count,
    }



def same_literal(x, y, nodes, limbs, bitstrings, dyadics) -> bool:
    """Same literal tag and identical content (errata 2)."""
    nx, ny = nodes[x], nodes[y]
    if nx[0] != ny[0]:
        return False
    tag, ax, ay = nx[0], nx[3], ny[3]
    if tag == 8:  # LIT_NAT: (limb_off, len)
        return nx[4] == ny[4] and limbs[ax : ax + nx[4]] == limbs[ay : ay + ny[4]]
    if tag == 9:  # LIT_BITSTRING
        (bl1, w1, _, _), (bl2, w2, _, _) = bitstrings[ax], bitstrings[ay]
        n = (bl1 + 31) // 32
        return bl1 == bl2 and limbs[w1 : w1 + n] == limbs[w2 : w2 + n]
    if tag == 10:  # LIT_DYADIC
        d1, d2 = dyadics[ax], dyadics[ay]
        s1, _, _, mo1, ml1, me1, eo1, el1, ee1, _ = d1
        s2, _, _, mo2, ml2, me2, eo2, el2, ee2, _ = d2
        return (s1, ml1, me1, el1, ee1) == (s2, ml2, me2, el2, ee2)             and limbs[mo1 : mo1 + ml1] == limbs[mo2 : mo2 + ml2]             and limbs[eo1 : eo1 + el1] == limbs[eo2 : eo2 + el2]
    return False

def run_vm(vm_code, pc_start, pc_len, step_limit, max_limbs, limbs, bitstrings, dyadics):
    if pc_len == 0 or pc_start + pc_len > len(vm_code):
        raise Reject("VmBadProgram")
    regs = []

    def reg(i, want):
        # Operands must be earlier registers of the expected kind.
        if i >= len(regs):
            raise Reject("VmBadProgram")
        k, v = regs[i]
        if k != want:
            raise Reject("VmTypeMismatch")
        return v

    for local_pc in range(pc_len):
        if local_pc + 1 > step_limit:
            raise Inconclusive("StepBudgetExceeded")
        op, flags, dst, s0, s1 = vm_code[pc_start + local_pc]
        if flags != 0 or dst != local_pc:
            raise Reject("VmBadProgram")
        if op == 1:  # LOAD_NAT
            regs.append(("int", limbs_to_int(limbs, s0, s1, max_limbs)))
        elif op == 2:  # LOAD_NEG_INT
            v = limbs_to_int(limbs, s0, s1, max_limbs)
            if v == 0:
                raise Reject("VmBadProgram")
            regs.append(("int", -v))
        elif op == 3:  # LOAD_BS
            if s0 >= len(bitstrings):
                raise Reject("BadReference")
            blen, woff, _bf, _br = bitstrings[s0]
            words = (blen + 31) // 32
            if woff + words > len(limbs):
                raise Reject("BadReference")
            val = 0
            for i in range(words - 1, -1, -1):
                val = (val << 32) | limbs[woff + i]
            regs.append(("bs", (blen, val)))
        elif op == 4:  # LOAD_DYADIC
            if s0 >= len(dyadics):
                raise Reject("BadReference")
            msign, _f, _p, moff, mlen, mexp, eoff, elen, eexp, _r = dyadics[s0]
            m = limbs_to_int(limbs, moff, mlen, max_limbs)
            if msign == 1:
                m = -m
            err = limbs_to_int(limbs, eoff, elen, max_limbs)
            regs.append(("dy", Dyadic(m, mexp, err, eexp)))
        elif op == 10:  # INT_ADD
            regs.append(("int", int_check_cap(reg(s0, "int") + reg(s1, "int"), max_limbs)))
        elif op == 15:  # INT_POW
            a, b = reg(s0, "int"), reg(s1, "int")
            if b < 0:
                raise Reject("VmNegativeExponent")
            if b > (1 << 24):
                raise Inconclusive("LimbOverflow")
            if abs(a) > 1 and b * abs(a).bit_length() > max_limbs * 32 + 32:
                raise Inconclusive("LimbOverflow")
            regs.append(("int", int_check_cap(pow(a, b), max_limbs)))
        elif op == 28:  # BV_CLMUL
            (la, va), (lb, vb) = reg(s0, "bs"), reg(s1, "bs")
            if la != lb:
                raise Reject("VmTypeMismatch")
            regs.append(("bs", (la, clmul_mod(va, vb, la))))
        elif op == 29:  # BV_EQ
            (la, va), (lb, vb) = reg(s0, "bs"), reg(s1, "bs")
            if la != lb:
                raise Reject("VmTypeMismatch")
            regs.append(("bool", va == vb))
        elif op == 30:  # DY_ADD
            regs.append(("dy", reg(s0, "dy").add(reg(s1, "dy"), max_limbs)))
        elif op == 31:  # DY_SUB
            regs.append(("dy", reg(s0, "dy").sub(reg(s1, "dy"), max_limbs)))
        elif op == 32:  # DY_MUL
            regs.append(("dy", reg(s0, "dy").mul(reg(s1, "dy"), max_limbs)))
        elif op == 33:  # DY_SQR
            x = reg(s0, "dy")
            regs.append(("dy", x.mul(x, max_limbs)))
        elif op == 35:  # DY_LT
            regs.append(("bool", reg(s0, "dy").strictly_lt(reg(s1, "dy"), max_limbs)))
        elif op == 36:  # DY_LE
            regs.append(("bool", reg(s0, "dy").certified_le(reg(s1, "dy"), max_limbs)))
        elif op == 37:  # DY_STRICT_POS
            regs.append(("bool", reg(s0, "dy").strictly_pos(max_limbs)))
        elif op == 41:  # BOOL_AND
            regs.append(("bool", bool(reg(s0, "bool") and reg(s1, "bool"))))
        else:
            # Opcodes outside this subset are not checked here.
            raise Inconclusive(f"OpcodeNotImplementedInReference({op})")
    return regs[-1]


def val_matches_node(val, node, limbs, bitstrings, dyadics, max_limbs) -> bool:
    tag, _f, _p, a, b, _c, _lbv, _hlo, _hhi, _r = node
    kind, v = val
    if kind == "int" and tag == 8:
        return v >= 0 and v == limbs_to_int(limbs, a, b, max_limbs)
    if kind == "bool" and tag == 8:
        return (1 if v else 0) == limbs_to_int(limbs, a, b, max_limbs)
    if kind == "bs" and tag == 9:
        blen, woff, _bf, _br = bitstrings[a]
        words = (blen + 31) // 32
        rhs = 0
        for i in range(words - 1, -1, -1):
            rhs = (rhs << 32) | limbs[woff + i]
        return v == (blen, rhs)
    return False


def main() -> int:
    if len(sys.argv) < 2:
        print("Usage: sbir_ref.py <file.sbir>", file=sys.stderr)
        return 2
    path = Path(sys.argv[1])
    code, receipt = verify_sbir_bytes(path.read_bytes())
    print(json.dumps(receipt))
    return code


if __name__ == "__main__":
    raise SystemExit(main())
