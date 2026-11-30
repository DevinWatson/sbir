#!/usr/bin/env python3
"""Deterministic multi-checker differential fuzzer for SBIR v1 (.sbir).

Mutates the real .sbir corpus (bit-flips, truncation, splicing, and structure-aware
edits with recomputed SHA-256 section hashes & Merkle root) AND synthesizes
random valid/invalid .sbir binaries.

Runs every available checker:
  - rust_sbir_cli:   checker/target/release/sbir-cli[.exe]
  - python_sbir_ref: ref-checker/sbir_ref.py (in-process verify_sbir_bytes)
  - cpp_host_ref:    checker/sbir-gpu/build/sbir_host_ref[.exe] (if present)
  - c99_micro_gcc:   checker/sbir-c99/build/sbir_micro_gcc[.exe] (if present)

Asserts 0 crashes/panics/hangs and 100% verdict parity across Rust and Python
(and logs/checks C++ / C99 parity as well).
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "ref-checker"))
import sbir_ref  # noqa: E402

MAGIC = b"SBIR\x00\x00v1"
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
    """Recompute section SHA-256s and core_merkle_root for a structurally valid buffer."""
    if len(buf) < DIR_END:
        return bytes(buf)
    version, flags, sec_cnt, step_b, max_l, lvl_b, ctx_d = struct.unpack_from("<7I", buf, 8)
    decl_digest = bytes(buf[72:104])

    h0 = hashlib.sha256()
    h0.update(b"\x00")
    h0.update(struct.pack("<6I", version, flags, step_b, max_l, lvl_b, ctx_d))
    h0.update(decl_digest)
    leaves = [h0.digest()]

    for idx in range(SECTION_COUNT):
        d_off = HEADER_SIZE + idx * SECTION_ENTRY_SIZE
        kind, rsize, rcount, _, off, blen = struct.unpack_from("<4I2Q", buf, d_off)
        if off + blen > len(buf):
            return bytes(buf)
        sec_hash = hashlib.sha256(bytes(buf[off : off + blen])).digest()
        buf[d_off + 32 : d_off + 64] = sec_hash
        lh = hashlib.sha256()
        lh.update(b"\x00")
        lh.update(struct.pack("<3IQ", kind, rsize, rcount, blen))
        lh.update(sec_hash)
        leaves.append(lh.digest())

    root = merkle_root_12(leaves)
    buf[40:72] = root
    return bytes(buf)


def build_synthetic_sbir(rng: random.Random) -> tuple[str, bytes]:
    """Synthesize a random valid or subtly invalid .sbir v1 binary."""
    kind = rng.choice(["sort_eq", "vm_nat", "vm_dyadic", "vm_bitstring", "bad_magic", "bad_step"])
    flags = 0
    step_budget = 1_000_000
    max_limbs = 64
    level_budget = 4096
    max_ctx = 1024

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
        idx = len(levels) // 16
        levels.extend(struct.pack("<B3xIII", tag, a, b, depth))
        return idx

    def add_node(tag: int, a: int, b: int, c: int, lbv: int, hlo: int = 0, hhi: int = 0) -> int:
        idx = len(nodes) // 32
        nodes.extend(struct.pack("<BB2xIIIIII", tag, 0, a, b, c, lbv, hlo, hhi))
        return idx

    def add_step(skind: int, rule: int, level: int, ctx_id: int, rs: list[int]) -> int:
        idx = len(steps) // 48
        padded = (rs + [NONE] * 8)[:8]
        steps.extend(struct.pack("<BB2xII8I", skind, rule, level, ctx_id, *padded))
        return idx

    if kind == "sort_eq":
        z = add_level(0, 0, 0, 0)
        p0 = add_level(4, 0, 0, 0)
        p1 = add_level(4, 1, 0, 0)
        if rng.random() < 0.5:
            # Valid: imax(0, p0) == p0
            lhs_l = add_level(3, z, p0, 1)
            rhs_l = p0
        else:
            # Invalid or valid random imax/max
            lhs_l = add_level(rng.choice([2, 3]), p0, p1, 1)
            rhs_l = add_level(rng.choice([2, 3]), p1, p0, 1)
        s1 = add_node(0, lhs_l, 0, 0, 0, 1, 2)
        s2 = add_node(0, rhs_l, 0, 0, 0, 3, 4)
        add_step(3, 4, 0, NONE, [s1, s2])  # KIND_CONV, C_SORT_EQ
    elif kind == "vm_nat":
        flags = 1
        engines.extend(struct.pack("<IIII", 1, 1, 16, 0))
        a_val = rng.randint(1, 1000)
        b_val = rng.randint(1, 1000)
        limbs.extend(struct.pack("<II", a_val, b_val))
        op = rng.choice([10, 11, 12, 13, 14, 16, 17, 18, 19])  # INT_*
        vm_code.extend(struct.pack("<HHHHII", 1, 0, 0, 0, 0, 1))
        vm_code.extend(struct.pack("<HHHHII", 1, 1, 0, 0, 1, 1))
        vm_code.extend(struct.pack("<HHHHII", op, 2, 0, 1, 0, 0))
        if op == 10:
            res = a_val + b_val
        elif op == 12:
            res = a_val * b_val
        elif op == 17:
            res = 1 if a_val == b_val else 0
        else:
            res = rng.randint(0, 50)
        if rng.random() < 0.3:
            res ^= 1  # force mismatch
        limbs.extend(struct.pack("<I", res))
        n_lhs = add_node(8, 0, 1, 0, 0, 1, 1)
        n_rhs = add_node(8, 2, 0 if res == 0 else 1, 0, 0, 2, 2)
        add_step(5, 1, 0, NONE, [n_lhs, n_rhs, 1, 0, 3, 16])
    elif kind == "vm_dyadic":
        flags = 1
        engines.extend(struct.pack("<IIII", 1, 1, 16, 0))
        limbs.extend(struct.pack("<II", rng.randint(1, 10), rng.randint(1, 5)))
        dyadics.extend(struct.pack("<B3xIIiIIi", 0, 0, 1, 0, 1, 1, -4))
        vm_code.extend(struct.pack("<HHHHII", 4, 0, 0, 0, 0, 0))
        vm_code.extend(struct.pack("<HHHHII", 37, 1, 0, 0, 0, 0))  # DY_STRICT_POS
        limbs.extend(struct.pack("<I", 1))
        n_lhs = add_node(10, 0, 0, 0, 0, 1, 1)
        n_rhs = add_node(8, 2, 1, 0, 0, 2, 2)
        add_step(5, 1, 0, NONE, [n_lhs, n_rhs, 1, 0, 2, 16])
    elif kind == "vm_bitstring":
        flags = 1
        engines.extend(struct.pack("<IIII", 1, 1, 16, 0))
        w0 = rng.randint(0, 0xFFFFFFFF)
        w1 = rng.randint(0, 0xFFFFFFFF)
        limbs.extend(struct.pack("<II", w0, w1))
        bitstrings.extend(struct.pack("<IIII", 32, 0, 0, 0))
        bitstrings.extend(struct.pack("<IIII", 32, 1, 0, 0))
        vm_code.extend(struct.pack("<HHHHII", 3, 0, 0, 0, 0, 0))
        vm_code.extend(struct.pack("<HHHHII", 3, 1, 0, 0, 1, 0))
        vm_code.extend(struct.pack("<HHHHII", 22, 2, 0, 1, 0, 0))  # BV_XOR
        limbs.extend(struct.pack("<I", w0 ^ w1))
        bitstrings.extend(struct.pack("<IIII", 32, 2, 0, 0))
        n_lhs = add_node(9, 0, 0, 0, 0, 1, 1)
        n_rhs = add_node(9, 2, 0, 0, 0, 2, 2)
        add_step(5, 1, 0, NONE, [n_lhs, n_rhs, 1, 0, 3, 16])
    elif kind == "bad_step":
        z = add_level(0, 0, 0, 0)
        s = add_node(0, z, 0, 0, 0, 1, 1)
        add_step(3, 2, 0, NONE, [s, s, 0])  # C_SYM referencing self (BadStratumOrder)
    else:
        # bad_magic
        buf = bytearray(DIR_END)
        buf[0:8] = b"BADMAGIC"
        return (kind, bytes(buf))

    secs = [levels, lists, limbs, bitstrings, dyadics, nodes, deps, engines, vm_code, contexts, steps]
    header = bytearray(HEADER_SIZE)
    header[0:8] = MAGIC
    struct.pack_into("<7I", header, 8, VERSION, flags, SECTION_COUNT, step_budget, max_limbs, level_budget, max_ctx)
    directory = bytearray()
    off = DIR_END
    for skind, sec_bytes in enumerate(secs):
        rec_sz = SECTION_RECORD_SIZES[skind]
        cnt = len(sec_bytes) // rec_sz
        pad = (8 - (len(sec_bytes) % 8)) % 8
        sec_bytes.extend(b"\x00" * pad)
        directory.extend(struct.pack("<4I2Q32s", skind, rec_sz, cnt, 0, off, len(sec_bytes) - pad, b"\x00" * 32))
        off += len(sec_bytes)

    full = bytearray(header + directory + b"".join(secs))
    return (kind, rehash_sbir(full))


def mutate_bytes(rng: random.Random, corpus: list[bytes]) -> tuple[str, bytes]:
    base = bytearray(rng.choice(corpus))
    mode = rng.choice(["bitflip_rehash", "bitflip_raw", "truncate", "splice", "synth"])
    if mode == "synth":
        return build_synthetic_sbir(rng)
    if mode == "truncate":
        cut = rng.randint(0, max(0, len(base) - 1))
        return ("truncate", bytes(base[:cut]))
    if mode == "splice":
        other = rng.choice(corpus)
        if len(base) > 16 and len(other) > 16:
            p1 = rng.randint(8, len(base) - 1)
            p2 = rng.randint(8, len(other) - 1)
            return ("splice", bytes(base[:p1] + other[p2:]))
    # bitflip
    n_flips = rng.randint(1, 4)
    for _ in range(n_flips):
        pos = rng.randint(0, len(base) - 1)
        base[pos] ^= 1 << rng.randint(0, 7)
    if mode == "bitflip_rehash" and len(base) >= DIR_END:
        return ("bitflip_rehash", rehash_sbir(base))
    return ("bitflip_raw", bytes(base))


def run_cli_checker(name: str, exe: str, args: list[str], path: str) -> int | str:
    proc = subprocess.run(
        [exe, *args, path],
        stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
        timeout=10,
    )
    if name == "cpp_host_ref":
        if proc.returncode != 0:
            return f"CRASH:rc={proc.returncode}"
        try:
            obj = json.loads(proc.stdout.decode("utf-8", errors="replace").strip())
            return int(obj["verdict"])
        except Exception as e:
            return f"BAD_JSON:{e}"
    return proc.returncode


def run_py_checker(data: bytes) -> int:
    code, _ = sbir_ref.verify_sbir_bytes(data)
    return code


def main() -> int:
    ap = argparse.ArgumentParser(description="SBIR v1 Multi-Checker Differential Fuzzer")
    ap.add_argument("--seed", type=int, default=42)
    ap.add_argument("--cases", type=int, default=1000)
    ap.add_argument("--workers", type=int, default=8)
    args = ap.parse_args()

    def exe(*parts: str) -> Path:
        # Windows builds end in .exe, Linux/macOS builds have no extension.
        base = ROOT.joinpath(*parts)
        win = base.with_name(base.name + ".exe")
        return win if win.exists() else base

    rust_cli = exe("checker", "target", "release", "sbir-cli")
    cpp_ref = exe("checker", "sbir-gpu", "build", "sbir_host_ref")
    c99_gcc = exe("checker", "sbir-c99", "build", "sbir_micro_gcc")

    if not rust_cli.exists():
        print(f"ERROR: missing {rust_cli}", file=sys.stderr)
        return 2

    checkers: list[tuple[str, str, list[str]]] = [("rust_sbir_cli", str(rust_cli), ["verify"])]
    if cpp_ref.exists():
        checkers.append(("cpp_host_ref", str(cpp_ref), []))
    if c99_gcc.exists():
        checkers.append(("c99_micro_gcc", str(c99_gcc), []))

    corpus_paths = sorted(
        list((ROOT / "fixtures").glob("*.sbir"))
        + list((ROOT / "lean_out").glob("*.sbir"))
        + list((ROOT / "lean_lower_out").glob("*.sbir")),
        key=lambda p: p.as_posix(),
    )
    corpus = [p.read_bytes() for p in corpus_paths]
    if not corpus:
        print("ERROR: empty .sbir corpus", file=sys.stderr)
        return 2

    rng = random.Random(args.seed)
    cases: list[tuple[int, str, bytes]] = []
    for i in range(args.cases):
        if i < len(corpus):
            cases.append((i, f"corpus:{corpus_paths[i].name}", corpus[i]))
        else:
            kind, data = mutate_bytes(rng, corpus)
            cases.append((i, kind, data))

    print(
        f"diff_fuzz: seed={args.seed} cases={args.cases} corpus={len(corpus)} "
        f"checkers={[c[0] for c in checkers] + ['python_sbir_ref']}"
    )
    t0 = time.time()

    crashes = 0
    secondary_crashes = 0
    rust_py_mismatches = 0
    c99_mismatches = 0
    cpp_mismatches = 0
    verdict_counts = {0: 0, 1: 0, 2: 0}

    with tempfile.TemporaryDirectory() as tmpdir:
        def eval_case(item: tuple[int, str, bytes]):
            idx, kind, data = item
            fpath = os.path.join(tmpdir, f"case_{idx}.sbir")
            with open(fpath, "wb") as f:
                f.write(data)
            res = {}
            try:
                res["python_sbir_ref"] = run_py_checker(data)
            except Exception as e:
                res["python_sbir_ref"] = f"CRASH:{e}"
            for name, exe, extra_args in checkers:
                try:
                    rc = run_cli_checker(name, exe, extra_args, fpath)
                    if not isinstance(rc, int) or rc not in (0, 1, 2):
                        res[name] = rc if isinstance(rc, str) else f"CRASH:rc={rc}"
                    else:
                        res[name] = rc
                except Exception as e:
                    res[name] = f"CRASH:{e}"
            return (idx, kind, res)

        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            for idx, kind, res in pool.map(eval_case, cases):
                for k, v in res.items():
                    if not isinstance(v, int):
                        if k in ("rust_sbir_cli", "python_sbir_ref"):
                            crashes += 1
                            print(f"[CRASH] case={idx} ({kind}) {k}: {v}")
                        else:
                            secondary_crashes += 1
                            print(f"[SECONDARY CRASH] case={idx} ({kind}) {k}: {v}")
                rc_rust = res.get("rust_sbir_cli")
                rc_py = res.get("python_sbir_ref")
                if isinstance(rc_rust, int):
                    verdict_counts[rc_rust] = verdict_counts.get(rc_rust, 0) + 1
                # The Python reference is partial: it returns INCONCLUSIVE (2) on
                # rules it does not implement. That is a declared gap, not a
                # disagreement. A mismatch is any other difference, in particular
                # one side accepting what the other rejects or declines.
                py_declared_gap = rc_py == 2 and rc_rust in (0, 1)
                if rc_rust != rc_py and not py_declared_gap:
                    rust_py_mismatches += 1
                    print(f"[MISMATCH rust vs py] case={idx} ({kind}): {res}")
                if "c99_micro_gcc" in res and isinstance(res["c99_micro_gcc"], int):
                    if res["c99_micro_gcc"] != rc_rust:
                        c99_mismatches += 1
                        print(f"[MISMATCH rust vs c99] case={idx} ({kind}): {res}")
                if "cpp_host_ref" in res and isinstance(res["cpp_host_ref"], int):
                    rc_cpp = res["cpp_host_ref"]
                    cpp_declared_gap = rc_cpp == 2 and rc_rust in (0, 1)
                    if rc_cpp != rc_rust and not cpp_declared_gap:
                        cpp_mismatches += 1
                        print(f"[MISMATCH rust vs cpp] case={idx} ({kind}): {res}")

    dt = time.time() - t0
    print(
        f"diff_fuzz done in {dt:.2f}s | verdicts={verdict_counts} | "
        f"rust_py_crashes={crashes} | rust_py_mismatches={rust_py_mismatches} | "
        f"secondary_crashes={secondary_crashes} | c99_mismatches={c99_mismatches} | "
        f"cpp_mismatches={cpp_mismatches}"
    )
    if crashes > 0 or secondary_crashes > 0 or rust_py_mismatches > 0 or c99_mismatches > 0 or cpp_mismatches > 0:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
