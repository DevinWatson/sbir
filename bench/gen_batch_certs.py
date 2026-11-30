#!/usr/bin/env python3
"""Deterministic 10,000+ SBIR v1 certificate batch generator.

Generates a packed binary file (`bench/batch_10k.sbirpack`) containing `N >= 10,000`
distinct valid and adversarial `.sbir` v1 certificates, each with a freshly computed
12-leaf SHA-256 Merkle root and 16-byte-aligned sections.

Distribution (deterministic by cert index):
  - 40% DyadicBall enclosure + DY_STRICT_POS (ACCEPT)
  - 35% BitVec256 / CLMUL / BV_EQ (ACCEPT)
  - 10% BigInt INT_ADD / INT_MUL (ACCEPT)
  -  5% VM value mismatch with valid Merkle root (REJECT)
  -  5% Stratum / C_SYM structural violation with valid Merkle root (REJECT)
  -  5% Step-budget exhaustion E_EVAL with valid Merkle root (INCONCLUSIVE)

Optionally writes a spot-check sample of `.sbir` files to `--spot-dir` for
multi-checker parity verification against `sbir-cli.exe` and `sbir_micro_gcc.exe`.
"""

import argparse
import hashlib
import os
from pathlib import Path
import random
import struct
import time

MAGIC = b"SBIR\x00\x00v1"
PACK_MAGIC = b"SBIRPACK"
VERSION = 1
SECTION_COUNT = 11
HEADER_SIZE = 128
SECTION_ENTRY_SIZE = 64
DIR_END = HEADER_SIZE + SECTION_COUNT * SECTION_ENTRY_SIZE  # 832
NONE = 0xFFFFFFFF
SECTION_RECORD_SIZES = [16, 4, 4, 16, 32, 32, 64, 16, 16, 16, 48]


def merkle_internal(left: bytes, right: bytes) -> bytes:
    return hashlib.sha256(b"\x01" + left + right).digest()


def merkle_root_12(leaves: list[bytes]) -> bytes:
    l1 = [merkle_internal(leaves[2 * i], leaves[2 * i + 1]) for i in range(6)]
    l2 = [merkle_internal(l1[2 * i], l1[2 * i + 1]) for i in range(3)]
    l3_0 = merkle_internal(l2[0], l2[1])
    l3_1 = merkle_internal(l2[2], l2[2])
    return merkle_internal(l3_0, l3_1)


def rehash_sbir(buf: bytearray) -> bytes:
    version, flags, sec_cnt, step_b, max_l, lvl_b, ctx_d = struct.unpack_from("<7I", buf, 8)
    h0 = hashlib.sha256()
    h0.update(b"\x00")
    h0.update(struct.pack("<6I", version, flags, step_b, max_l, lvl_b, ctx_d))
    h0.update(bytes(buf[72:104]))  # decl_digest
    leaves = [h0.digest()]

    for idx in range(SECTION_COUNT):
        d_off = HEADER_SIZE + idx * SECTION_ENTRY_SIZE
        kind, rsz, rcnt, _, off, blen = struct.unpack_from("<4I2Q", buf, d_off)
        sec_hash = hashlib.sha256(bytes(buf[off : off + blen])).digest()
        buf[d_off + 32 : d_off + 64] = sec_hash
        leaves.append(
            hashlib.sha256(b"\x00" + struct.pack("<IIIQ", kind, rsz, rcnt, blen) + sec_hash).digest()
        )

    buf[40:72] = merkle_root_12(leaves)
    return bytes(buf)


def clmul_words(a_words: list[int], b_words: list[int], nwords: int) -> list[int]:
    """Carry-less multiplication truncated to nwords*32 bits (matches bs_clmul)."""
    out = [0] * nwords
    total_bits = nwords * 32
    for i in range(total_bits):
        if (a_words[i // 32] >> (i % 32)) & 1:
            for j in range(total_bits - i):
                if (b_words[j // 32] >> (j % 32)) & 1:
                    k = i + j
                    out[k // 32] ^= 1 << (k % 32)
    return out


def clmul_u256_fast(a: int, b: int) -> int:
    """Fast carry-less multiplication mod 2^256 in Python."""
    mask = (1 << 256) - 1
    res = 0
    cur = a & mask
    rem = b & mask
    while rem:
        lsb = rem & -rem
        shift = lsb.bit_length() - 1
        res ^= (cur << shift) & mask
        rem ^= lsb
    return res


def int_to_limbs(val: int) -> list[int]:
    if val == 0:
        return []
    out = []
    while val > 0:
        out.append(val & 0xFFFFFFFF)
        val >>= 32
    return out


def pack_sbir(
    flags: int,
    step_budget: int,
    max_limbs: int,
    level_budget: int,
    max_ctx: int,
    secs: list[bytearray],
) -> bytes:
    header = bytearray(HEADER_SIZE)
    header[0:8] = MAGIC
    struct.pack_into("<7I", header, 8, VERSION, flags, SECTION_COUNT, step_budget, max_limbs, level_budget, max_ctx)
    directory = bytearray()
    off = DIR_END
    padded_secs = []
    for skind, sec_bytes in enumerate(secs):
        rec_sz = SECTION_RECORD_SIZES[skind]
        cnt = len(sec_bytes) // rec_sz
        blen = len(sec_bytes)
        pad = (16 - (blen % 16)) % 16
        psec = bytearray(sec_bytes) + (b"\x00" * pad)
        directory.extend(struct.pack("<4I2Q32s", skind, rec_sz, cnt, 0, off, blen, b"\x00" * 32))
        off += len(psec)
        padded_secs.append(psec)

    full = bytearray(header + directory)
    for psec in padded_secs:
        full.extend(psec)
    return rehash_sbir(full)


def build_cert(idx: int, seed: int) -> tuple[int, str, bytes]:
    """Return (expected_verdict, category, sbir_bytes)."""
    rng = random.Random((seed * 0x9E3779B97F4A7C15) ^ (idx + 1))

    levels = bytearray()
    lists = bytearray()
    limbs = bytearray()
    bitstrings = bytearray()
    dyadics = bytearray()
    nodes = bytearray()
    deps = bytearray()
    engines = bytearray()
    vm_code = bytearray()
    contexts = bytearray()
    steps = bytearray()

    def add_level(tag: int, a: int, b: int, depth: int) -> int:
        i = len(levels) // 16
        levels.extend(struct.pack("<B3xIII", tag, a, b, depth))
        return i

    def add_node(tag: int, a: int, b: int, c: int, lbv: int) -> int:
        h = hashlib.sha256()
        h.update(struct.pack("<BB", 0x03, tag))
        if tag == 0:  # NODE_SORT
            lv_tag, lv_a, lv_b, _ = struct.unpack_from("<B3xIII", levels, a * 16)
            h.update(struct.pack("<BII", lv_tag, lv_a, lv_b))
        elif tag == 8:  # NODE_LIT_NAT
            h.update(struct.pack("<I", b))
            if b > 0:
                h.update(limbs[a * 4 : (a + b) * 4])
        elif tag == 9:  # NODE_LIT_BITSTRING
            blen, woff, _, _ = struct.unpack_from("<IIII", bitstrings, a * 16)
            words = (blen + 31) // 32
            h.update(struct.pack("<I", blen))
            if words > 0:
                h.update(limbs[woff * 4 : (woff + words) * 4])
        elif tag == 10:  # NODE_LIT_DYADIC
            ms, _, _, moff, mlen, mexp, eoff, elen, eexp, _ = struct.unpack_from("<BBHIIiIIiI", dyadics, a * 32)
            h.update(struct.pack("<BI", ms, mlen))
            if mlen > 0:
                h.update(limbs[moff * 4 : (moff + mlen) * 4])
            h.update(struct.pack("<iI", mexp, elen))
            if elen > 0:
                h.update(limbs[eoff * 4 : (eoff + elen) * 4])
            h.update(struct.pack("<i", eexp))
        hlo, hhi = struct.unpack_from("<II", h.digest(), 0)
        i = len(nodes) // 32
        nodes.extend(struct.pack("<BBHIIIIIII", tag, 0, 0, a, b, c, lbv, hlo, hhi, 0))
        return i

    def add_step(skind: int, rule: int, level: int, ctx_id: int, rs: list[int]) -> int:
        i = len(steps) // 48
        padded = (rs + [NONE] * 8)[:8]
        steps.extend(struct.pack("<BBHII8II", skind, rule, 0, level, ctx_id, *padded, 0))
        return i

    def add_limbs(ws: list[int]) -> tuple[int, int]:
        off = len(limbs) // 4
        for w in ws:
            limbs.extend(struct.pack("<I", w))
        return off, len(ws)

    bucket = idx % 20  # 0..19 -> exact 40/35/10/5/5/5% split
    step_budget = 1_000_000
    max_limbs = 64
    level_budget = 4096
    max_ctx = 1024

    if bucket < 8:
        # 40%: DyadicBall enclosure + DY_ADD + DY_MUL + DY_STRICT_POS (ACCEPT)
        flags = 1
        engines.extend(struct.pack("<IIII", 1, 1, 16, 0))
        m1 = rng.randint(1, 0xFFFFFF) + (idx & 0xFFFF)
        e1 = rng.randint(-12, -2)
        err1 = rng.randint(1, 3)
        ee1 = e1 - 8

        m2 = rng.randint(1, 0xFFFF)
        e2 = rng.randint(-10, -2)
        err2 = 1
        ee2 = e2 - 8

        m1_off, m1_len = add_limbs(int_to_limbs(m1))
        e1_off, e1_len = add_limbs(int_to_limbs(err1))
        m2_off, m2_len = add_limbs(int_to_limbs(m2))
        e2_off, e2_len = add_limbs(int_to_limbs(err2))

        dyadics.extend(struct.pack("<BBHIIiIIiI", 0, 0, 0, m1_off, m1_len, e1, e1_off, e1_len, ee1, 0))
        dyadics.extend(struct.pack("<BBHIIiIIiI", 0, 0, 0, m2_off, m2_len, e2, e2_off, e2_len, ee2, 0))

        vm_code.extend(struct.pack("<HHHHII", 4, 0, 0, 0, 0, 0))      # r0 = load dy0
        vm_code.extend(struct.pack("<HHHHII", 4, 0, 1, 0, 1, 0))      # r1 = load dy1
        vm_code.extend(struct.pack("<HHHHII", 30, 0, 2, 0, 0, 1))     # r2 = DY_ADD(r0, r1)
        vm_code.extend(struct.pack("<HHHHII", 33, 0, 3, 0, 2, 0))     # r3 = DY_SQR(r2)
        vm_code.extend(struct.pack("<HHHHII", 37, 0, 4, 0, 3, 0))     # r4 = DY_STRICT_POS(r3)

        one_off, one_len = add_limbs([1])
        n_rhs = add_node(8, one_off, one_len, 0, 0)
        add_step(5, 1, 0, NONE, [n_rhs, n_rhs, 1, 0, 5, 16])
        exp_verdict = 0
        cat = "dyadic_accept"

    elif bucket < 15:
        # 35%: BitVec256 CLMUL + BV_EQ (ACCEPT)
        flags = 1
        engines.extend(struct.pack("<IIII", 1, 1, 16, 0))
        a = rng.getrandbits(256) ^ (idx + 1)
        b = rng.getrandbits(256) ^ ((idx * 37) + 3)
        c = clmul_u256_fast(a, b)

        a_ws = [(a >> (32 * k)) & 0xFFFFFFFF for k in range(8)]
        b_ws = [(b >> (32 * k)) & 0xFFFFFFFF for k in range(8)]
        c_ws = [(c >> (32 * k)) & 0xFFFFFFFF for k in range(8)]

        a_off, _ = add_limbs(a_ws)
        b_off, _ = add_limbs(b_ws)
        c_off, _ = add_limbs(c_ws)

        bitstrings.extend(struct.pack("<IIII", 256, a_off, 0, 0))
        bitstrings.extend(struct.pack("<IIII", 256, b_off, 0, 0))
        bitstrings.extend(struct.pack("<IIII", 256, c_off, 0, 0))

        vm_code.extend(struct.pack("<HHHHII", 3, 0, 0, 0, 0, 0))   # r0 = load bs0
        vm_code.extend(struct.pack("<HHHHII", 3, 0, 1, 0, 1, 0))   # r1 = load bs1
        vm_code.extend(struct.pack("<HHHHII", 3, 0, 2, 0, 2, 0))   # r2 = load bs2
        vm_code.extend(struct.pack("<HHHHII", 28, 0, 3, 0, 0, 1))  # r3 = BV_CLMUL(r0, r1)
        vm_code.extend(struct.pack("<HHHHII", 29, 0, 4, 0, 3, 2))  # r4 = BV_EQ(r3, r2)

        one_off, one_len = add_limbs([1])
        n_rhs = add_node(8, one_off, one_len, 0, 0)
        add_step(5, 1, 0, NONE, [n_rhs, n_rhs, 1, 0, 5, 16])
        exp_verdict = 0
        cat = "bitvec256_clmul_accept"

    elif bucket < 17:
        # 10%: BigInt INT_ADD / INT_MUL (ACCEPT)
        flags = 1
        engines.extend(struct.pack("<IIII", 1, 1, 16, 0))
        a = rng.randint(1, 2**63 - 1) ^ (idx + 1)
        b = rng.randint(1, 2**63 - 1) ^ ((idx * 13) + 7)
        op = 10 if (idx % 2 == 0) else 12
        res = (a + b) if op == 10 else (a * b)

        a_off, a_len = add_limbs(int_to_limbs(a))
        b_off, b_len = add_limbs(int_to_limbs(b))
        r_off, r_len = add_limbs(int_to_limbs(res))

        vm_code.extend(struct.pack("<HHHHII", 1, 0, 0, 0, a_off, a_len))
        vm_code.extend(struct.pack("<HHHHII", 1, 0, 1, 0, b_off, b_len))
        vm_code.extend(struct.pack("<HHHHII", op, 0, 2, 0, 0, 1))

        n_rhs = add_node(8, r_off, r_len, 0, 0)
        add_step(5, 1, 0, NONE, [n_rhs, n_rhs, 1, 0, 3, 16])
        exp_verdict = 0
        cat = "int_accept"

    elif bucket == 17:
        # 5%: VM value mismatch with valid Merkle root (REJECT)
        flags = 1
        engines.extend(struct.pack("<IIII", 1, 1, 16, 0))
        a = rng.randint(10, 100000) + idx
        b = rng.randint(10, 100000) + (idx & 0xFF)
        res = (a + b) ^ 1  # wrong!

        a_off, a_len = add_limbs(int_to_limbs(a))
        b_off, b_len = add_limbs(int_to_limbs(b))
        r_off, r_len = add_limbs(int_to_limbs(res))

        vm_code.extend(struct.pack("<HHHHII", 1, 0, 0, 0, a_off, a_len))
        vm_code.extend(struct.pack("<HHHHII", 1, 0, 1, 0, b_off, b_len))
        vm_code.extend(struct.pack("<HHHHII", 10, 0, 2, 0, 0, 1))

        n_rhs = add_node(8, r_off, r_len, 0, 0)
        add_step(5, 1, 0, NONE, [n_rhs, n_rhs, 1, 0, 3, 16])
        exp_verdict = 1
        cat = "vm_mismatch_reject"

    elif bucket == 18:
        # 5%: Stratum violation C_SYM self-ref with valid Merkle root (REJECT)
        flags = 0
        p = add_level(4, idx, 0, 0)
        s = add_node(0, p, 0, 0, 0)
        add_step(3, 2, 0, NONE, [s, s, 0])
        exp_verdict = 1
        cat = "bad_step_reject"

    else:
        # 5%: Budget exhaustion (INCONCLUSIVE)
        flags = 1
        engines.extend(struct.pack("<IIII", 1, 1, 16, 0))
        a = rng.randint(1, 100000) + idx
        b = rng.randint(1, 100000) + idx
        res = a + b

        a_off, a_len = add_limbs(int_to_limbs(a))
        b_off, b_len = add_limbs(int_to_limbs(b))
        r_off, r_len = add_limbs(int_to_limbs(res))

        vm_code.extend(struct.pack("<HHHHII", 1, 0, 0, 0, a_off, a_len))
        vm_code.extend(struct.pack("<HHHHII", 1, 0, 1, 0, b_off, b_len))
        vm_code.extend(struct.pack("<HHHHII", 10, 0, 2, 0, 0, 1))

        n_rhs = add_node(8, r_off, r_len, 0, 0)
        add_step(5, 1, 0, NONE, [n_rhs, n_rhs, 1, 0, 3, 1])  # fuel=1 < pc_len=3 -> INCONCLUSIVE
        exp_verdict = 2
        cat = "budget_inconclusive"

    secs = [levels, lists, limbs, bitstrings, dyadics, nodes, deps, engines, vm_code, contexts, steps]
    raw = pack_sbir(flags, step_budget, max_limbs, level_budget, max_ctx, secs)
    return exp_verdict, cat, raw


def main() -> int:
    ap = argparse.ArgumentParser(description="Generate packed batch of distinct SBIR v1 certificates")
    ap.add_argument("--count", type=int, default=10000, help="Number of certificates (>= 10000)")
    ap.add_argument("--seed", type=int, default=20261126, help="Deterministic PRNG seed")
    ap.add_argument("--out", type=Path, default=Path("bench/batch_10k.sbirpack"))
    ap.add_argument("--spot-dir", type=Path, default=None, help="Optional dir to write sample .sbir files")
    ap.add_argument("--spot-count", type=int, default=100, help="Number of sample .sbir files to write")
    args = ap.parse_args()

    t0 = time.perf_counter()
    args.out.parent.mkdir(parents=True, exist_ok=True)
    if args.spot_dir is not None:
        args.spot_dir.mkdir(parents=True, exist_ok=True)

    blobs: list[bytes] = []
    verdicts: list[int] = []
    counts = {0: 0, 1: 0, 2: 0}

    for i in range(args.count):
        v, cat, blob = build_cert(i, args.seed)
        blobs.append(blob)
        verdicts.append(v)
        counts[v] += 1
        if args.spot_dir is not None and i < args.spot_count:
            (args.spot_dir / f"cert_{i:04d}_{cat}.sbir").write_bytes(blob)

    index_size = 16 + args.count * 16
    cur_off = index_size
    index_buf = bytearray(index_size)
    struct.pack_into("<8sII", index_buf, 0, PACK_MAGIC, args.count, 0)

    with open(args.out, "wb") as f:
        f.write(index_buf)  # placeholder
        for i, blob in enumerate(blobs):
            assert cur_off % 16 == 0
            assert len(blob) % 16 == 0
            struct.pack_into("<QII", index_buf, 16 + i * 16, cur_off, len(blob), verdicts[i])
            f.write(blob)
            cur_off += len(blob)
        f.seek(0)
        f.write(index_buf)

    dt = time.perf_counter() - t0
    print(
        f"Generated {args.count} distinct SBIR certs -> {args.out} ({cur_off:,} bytes) in {dt:.2f}s | "
        f"ACCEPT={counts[0]} REJECT={counts[1]} INCONCLUSIVE={counts[2]}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
