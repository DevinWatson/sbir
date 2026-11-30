#!/usr/bin/env python3
"""Multi-compiler cryptographic quorum certifier and receipt verifier for SBIR v1.

Pure Python 3 standard library only (zero third-party dependencies).

Subcommands:
  certify <files...> --out-dir <dir> [--with-hip-gpu] [--min-quorum N]
  verify-receipt <receipt.json...> [--sbir <path>] [--integrity-only]

Receipt schema v2 (2026-11-27): every checker's verdict is recorded; checkers
that return INCONCLUSIVE are listed as declined; the receipt verdict is what
all deciding checkers agree on (an ACCEPT/REJECT split gives no receipt), and
an ACCEPT or REJECT needs at least --min-quorum deciding checkers.
verify-receipt re-runs every recorded CPU checker available locally on the
byte-identical input and fails on any changed verdict. `receipt_sha256` is an
unkeyed integrity checksum, not evidence.
"""

from __future__ import annotations

import argparse
import datetime
import glob
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path
from typing import Any

SBIR_MAGIC = b"SBIR\x00\x00v1"
VERDICT_NAMES = {
    0: "ACCEPT",
    1: "REJECT",
    2: "INCONCLUSIVE",
}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def parse_sbir_header(data: bytes) -> tuple[str, str]:
    """Return (header_merkle_root_hex, decl_digest_hex) from SBIR v1 header."""
    if len(data) < 104 or data[:8] != SBIR_MAGIC:
        return ("", "")
    # Spec Section 2: bytes 40..72 = core_merkle_root, bytes 72..104 = decl_digest
    return (data[40:72].hex(), data[72:104].hex())


def find_repo_root() -> Path:
    return Path(__file__).resolve().parent.parent


def resolve_exe(root: Path, rel_no_ext: str) -> Path | None:
    """Resolve an executable path across Windows (.exe) and POSIX."""
    candidates = [root / f"{rel_no_ext}.exe", root / rel_no_ext]
    for c in candidates:
        if c.is_file():
            return c
    return None


def discover_cpu_checkers(root: Path) -> list[dict[str, Any]]:
    checkers: list[dict[str, Any]] = []

    rust_cli = resolve_exe(root, "checker/target/release/sbir-cli")
    if rust_cli is not None:
        checkers.append({"name": "rust_sbir_cli", "path": rust_cli, "kind": "rust_cli"})

    py_ref = root / "ref-checker/sbir_ref.py"
    if py_ref.is_file():
        checkers.append({"name": "python_sbir_ref", "path": py_ref, "kind": "python_ref"})

    cpp_ref = resolve_exe(root, "checker/sbir-gpu/build/sbir_host_ref")
    if cpp_ref is not None:
        checkers.append({"name": "cpp_host_ref", "path": cpp_ref, "kind": "host_cpp"})

    c99_gcc = resolve_exe(root, "checker/sbir-c99/build/sbir_micro_gcc")
    if c99_gcc is not None:
        checkers.append({"name": "c99_micro_gcc", "path": c99_gcc, "kind": "c99"})

    c99_clang = resolve_exe(root, "checker/sbir-c99/build/sbir_micro_clang")
    if c99_clang is not None:
        checkers.append({"name": "c99_micro_clang", "path": c99_clang, "kind": "c99"})

    return checkers


def run_cpu_checker(checker: dict[str, Any], sbir_path: Path) -> int:
    kind = checker["kind"]
    path: Path = checker["path"]

    if kind == "rust_cli":
        proc = subprocess.run(
            [str(path), "verify", str(sbir_path)],
            capture_output=True,
            text=True,
        )
        if proc.returncode not in VERDICT_NAMES:
            raise RuntimeError(
                f"{checker['name']} returned unexpected exit code {proc.returncode}: {proc.stderr.strip()}"
            )
        return proc.returncode

    if kind == "python_ref":
        proc = subprocess.run(
            [sys.executable, str(path), str(sbir_path)],
            capture_output=True,
            text=True,
        )
        if proc.returncode not in VERDICT_NAMES:
            raise RuntimeError(
                f"{checker['name']} returned unexpected exit code {proc.returncode}: {proc.stderr.strip()}"
            )
        return proc.returncode

    if kind == "host_cpp":
        proc = subprocess.run(
            [str(path), str(sbir_path)],
            capture_output=True,
            text=True,
        )
        stdout = proc.stdout.strip()
        if stdout:
            try:
                obj = json.loads(stdout.splitlines()[-1])
                v = int(obj["verdict"])
                if v in VERDICT_NAMES:
                    return v
            except (ValueError, KeyError, TypeError):
                pass
        if proc.returncode in VERDICT_NAMES:
            return proc.returncode
        raise RuntimeError(
            f"{checker['name']} failed (rc={proc.returncode}): {proc.stderr.strip()}"
        )

    if kind == "c99":
        proc = subprocess.run(
            [str(path), str(sbir_path)],
            capture_output=True,
            text=True,
        )
        stdout = proc.stdout.strip()
        if stdout.startswith("{"):
            try:
                obj = json.loads(stdout.splitlines()[-1])
                if "verdict" in obj and int(obj["verdict"]) in VERDICT_NAMES:
                    return int(obj["verdict"])
            except (ValueError, KeyError, TypeError):
                pass
        if proc.returncode not in VERDICT_NAMES:
            raise RuntimeError(
                f"{checker['name']} returned unexpected exit code {proc.returncode}: {proc.stderr.strip()}"
            )
        return proc.returncode

    raise ValueError(f"Unknown checker kind: {kind}")


def run_hip_gpu_batch(
    root: Path, sbir_paths: list[Path]
) -> tuple[Path, Path, dict[Path, tuple[int, int]]]:
    """Run sbir_hip_host once across all files; returns (host_exe, hsaco, {path: (verdict, mismatches)})."""
    host_exe = resolve_exe(root, "checker/sbir-gpu/build/sbir_hip_host")
    hsaco = root / "checker/sbir-gpu/build/sbir_gfx1100.hsaco"
    if host_exe is None or not hsaco.is_file():
        raise RuntimeError(
            "HIP GPU requested (--with-hip-gpu) but sbir_hip_host or sbir_gfx1100.hsaco was not found."
        )

    cmd = [str(host_exe), str(hsaco)] + [str(p) for p in sbir_paths]
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(
            f"HIP GPU runner failed with exit {proc.returncode}: {proc.stderr.strip()}"
        )

    results: dict[Path, tuple[int, int]] = {}
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip().startswith("{")]
    by_resolved: dict[str, tuple[int, int]] = {}
    by_name: dict[str, tuple[int, int]] = {}
    for ln in lines:
        obj = json.loads(ln)
        v = int(obj["verdict"])
        mm = int(obj["cpu_gpu_mismatches"])
        fpath = str(obj["file"])
        by_resolved[os.path.normcase(os.path.abspath(fpath))] = (v, mm)
        by_name[Path(fpath).name] = (v, mm)

    for p in sbir_paths:
        key = os.path.normcase(os.path.abspath(str(p)))
        if key in by_resolved:
            results[p] = by_resolved[key]
        elif p.name in by_name:
            results[p] = by_name[p.name]
        else:
            raise RuntimeError(f"Missing HIP GPU output for {p}")

    return host_exe, hsaco, results


RECEIPT_SCHEMA = "sbir-quorum-receipt-v2"
LEGACY_SCHEMA = "sbir-quorum-receipt-v1"
DECIDING = (0, 1)  # ACCEPT, REJECT; INCONCLUSIVE (2) means the checker declined


def checker_family(name: str) -> str:
    """Map compiler variants of the same implementation to one codebase family."""
    if name in ("c99_micro_gcc", "c99_micro_clang"):
        return "c99_micro"
    return name


def canonical_receipt_hash(receipt: dict[str, Any]) -> str:
    """Integrity checksum over the receipt body.

    This is an UNKEYED hash: anyone can recompute it, so it only detects
    accidental corruption. It is not evidence that any checker ran. Evidence
    comes from `verify-receipt` re-running the checkers on the input.
    """
    body = {k: v for k, v in receipt.items() if k not in ("receipt_sha256", "generated_utc")}
    payload = json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def expand_paths(patterns: list[str]) -> list[Path]:
    out: list[Path] = []
    seen: set[Path] = set()
    for pat in patterns:
        matched = sorted(glob.glob(pat))
        candidates = [Path(m) for m in matched] if matched else [Path(pat)]
        for p in candidates:
            rp = p.resolve()
            if rp not in seen:
                seen.add(rp)
                out.append(p)
    return out


def rel_to_root(p: Path, root: Path) -> str:
    try:
        return p.resolve().relative_to(root).as_posix()
    except ValueError:
        return p.as_posix()


def combine_verdicts(verdicts: list[int]) -> tuple[int | None, int]:
    """Combine per-checker verdicts.

    Checkers that return INCONCLUSIVE declined (several checkers are partial
    by design). The receipt verdict is what every DECIDING checker agrees on;
    an ACCEPT/REJECT split is a disagreement (returned as None). If every
    checker declined, the verdict is INCONCLUSIVE. Returns (verdict, deciders).
    """
    decided = [v for v in verdicts if v in DECIDING]
    if len(set(decided)) > 1:
        return None, len(decided)
    if not decided:
        return 2, 0
    return decided[0], len(decided)


def cmd_certify(args: argparse.Namespace) -> int:
    root = find_repo_root()
    files = expand_paths(args.files)
    if not files:
        print("ERROR: No input .sbir files matched.", file=sys.stderr)
        return 1
    for f in files:
        if not f.is_file():
            print(f"ERROR: Missing input file: {f}", file=sys.stderr)
            return 1

    cpu_checkers = discover_cpu_checkers(root)
    checker_hashes = {c["name"]: sha256_file(c["path"]) for c in cpu_checkers}

    hip_results: dict[Path, tuple[int, int]] | None = None
    hip_exe = hip_hsaco = None
    hip_exe_sha = hip_hsaco_sha = ""
    if args.with_hip_gpu:
        try:
            hip_exe, hip_hsaco, hip_results = run_hip_gpu_batch(root, files)
        except Exception as exc:
            print(f"FATAL (HIP GPU): {exc}", file=sys.stderr)
            return 1
        hip_exe_sha = sha256_file(hip_exe)
        hip_hsaco_sha = sha256_file(hip_hsaco)

    total = len(cpu_checkers) + (1 if args.with_hip_gpu else 0)
    avail_families = {checker_family(c["name"]) for c in cpu_checkers}
    if args.with_hip_gpu:
        avail_families.add("hip_gpu")
    if len(avail_families) < args.min_quorum:
        print(
            f"ERROR: Available distinct checker families ({len(avail_families)}) < --min-quorum ({args.min_quorum}). "
            f"Discovered CPU checkers: {[c['name'] for c in cpu_checkers]}",
            file=sys.stderr,
        )
        return 1

    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    print(
        f"Checkers ({total}): "
        + ", ".join(c["name"] for c in cpu_checkers)
        + (", hip_gpu" if args.with_hip_gpu else "")
    )

    failures = 0
    for f in files:
        data = f.read_bytes()
        header_merkle_root, decl_digest = parse_sbir_header(data)
        records: list[dict[str, Any]] = []
        verdicts: list[int] = []
        broken = False
        for c in cpu_checkers:
            try:
                v = run_cpu_checker(c, f)
            except Exception as exc:
                print(f"FAIL {f}: {c['name']} error: {exc}", file=sys.stderr)
                broken = True
                break
            verdicts.append(v)
            records.append(
                {
                    "name": c["name"],
                    "path": rel_to_root(c["path"], root),
                    "checker_sha256": checker_hashes[c["name"]],
                    "verdict": v,
                    "verdict_name": VERDICT_NAMES[v],
                }
            )
        if broken:
            failures += 1
            continue

        gpu_mismatches: int | None = None
        if args.with_hip_gpu and hip_results is not None:
            gpu_v, gpu_mm = hip_results[f]
            gpu_mismatches = gpu_mm
            if gpu_mm != 0:
                print(f"FATAL SDC DEFENSE on {f}: cpu_gpu_mismatches={gpu_mm} != 0", file=sys.stderr)
                failures += 1
                continue
            verdicts.append(gpu_v)
            records.append(
                {
                    "name": "hip_gpu",
                    "path": rel_to_root(hip_exe, root),
                    "checker_sha256": hip_exe_sha,
                    "hsaco_path": rel_to_root(hip_hsaco, root),
                    "hsaco_sha256": hip_hsaco_sha,
                    "verdict": gpu_v,
                    "verdict_name": VERDICT_NAMES[gpu_v],
                }
            )

        verdict, deciders = combine_verdicts(verdicts)
        decided_families = len({checker_family(r["name"]) for r in records if r["verdict"] in DECIDING})
        if verdict is None:
            print(
                f"DISAGREEMENT on {f}: {[(r['name'], r['verdict_name']) for r in records]}",
                file=sys.stderr,
            )
            failures += 1
            continue
        if verdict not in DECIDING:
            print(
                f"FAIL {f}: unanimous INCONCLUSIVE (0 deciding checkers); refusing to certify.",
                file=sys.stderr,
            )
            failures += 1
            continue
        if decided_families < args.min_quorum:
            print(
                f"FAIL {f}: only {decided_families} distinct checker family/families ({deciders} binary/binaries) "
                f"decided {VERDICT_NAMES[verdict]} (< --min-quorum {args.min_quorum}); declined: "
                f"{[r['name'] for r in records if r['verdict'] not in DECIDING]}",
                file=sys.stderr,
            )
            failures += 1
            continue

        records.sort(key=lambda r: r["name"])
        receipt: dict[str, Any] = {
            "schema": RECEIPT_SCHEMA,
            "file": rel_to_root(f, root),
            "filename": f.name,
            "sbir_sha256": hashlib.sha256(data).hexdigest(),
            "sbir_bytes": len(data),
            "header_merkle_root": header_merkle_root,
            "decl_digest": decl_digest,
            "verdict": verdict,
            "verdict_name": VERDICT_NAMES[verdict],
            "deciding_checkers": deciders,
            "deciding_families": decided_families,
            "declined": sorted(r["name"] for r in records if r["verdict"] not in DECIDING),
            "min_quorum": args.min_quorum,
            "hip_gpu_enabled": bool(args.with_hip_gpu),
            "cpu_gpu_mismatches": gpu_mismatches,
            "checkers": records,
            "note": "receipt_sha256 is an unkeyed integrity checksum, not evidence; "
                    "run `sbir_quorum.py verify-receipt` to re-run the checkers on the input.",
            "generated_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        }
        receipt["receipt_sha256"] = canonical_receipt_hash(receipt)
        out_path = out_dir / f"{f.name}.receipt.json"
        out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        print(
            f"OK   {f.name:<32} verdict={VERDICT_NAMES[verdict]:<12} decided={deciders} "
            f"declined={len(receipt['declined'])} -> {out_path.as_posix()}"
        )

    if failures:
        print(f"FAILED: {failures} file(s) failed certification.", file=sys.stderr)
        return 1
    print(f"Certified {len(files)}/{len(files)} SBIR file(s); no ACCEPT/REJECT disagreements.")
    return 0


def verify_one_receipt(receipt_path: Path, sbir_override: Path | None, integrity_only: bool,
                       root: Path, local: dict[str, dict[str, Any]]) -> bool:
    def fail(msg: str) -> bool:
        print(f"FAIL {receipt_path}: {msg}", file=sys.stderr)
        return False

    try:
        receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    except Exception as exc:
        return fail(f"invalid JSON ({exc})")
    schema = receipt.get("schema")
    if schema not in (RECEIPT_SCHEMA, LEGACY_SCHEMA):
        return fail(f"unsupported schema {schema!r}")
    if receipt.get("receipt_sha256") != canonical_receipt_hash(receipt):
        return fail("receipt_sha256 does not match the receipt body (corrupted or edited)")

    checkers = receipt.get("checkers", [])
    verdict = receipt.get("verdict")
    if verdict not in VERDICT_NAMES:
        return fail(f"invalid verdict {verdict!r}")
    recorded, deciders = combine_verdicts([c.get("verdict") for c in checkers])
    recorded_families = len({checker_family(str(c.get("name", ""))) for c in checkers if c.get("verdict") in DECIDING})
    if recorded != verdict:
        return fail("recorded checker verdicts do not combine to the receipt verdict")
    if verdict not in DECIDING:
        return fail("INCONCLUSIVE verdict cannot satisfy quorum")
    if recorded_families < receipt.get("min_quorum", 0):
        return fail(f"only {recorded_families} distinct deciding family/families ({deciders} checker(s)) recorded (< min_quorum)")
    if receipt.get("hip_gpu_enabled") and receipt.get("cpu_gpu_mismatches") != 0:
        return fail(f"cpu_gpu_mismatches={receipt.get('cpu_gpu_mismatches')} != 0")

    # The input must be present and byte-identical: a receipt for a file nobody
    # can obtain proves nothing.
    sbir_path = sbir_override if sbir_override is not None else root / str(receipt.get("file", ""))
    if not sbir_path.is_file():
        return fail(f"input not found ({sbir_path}); cannot re-check")
    data = sbir_path.read_bytes()
    if hashlib.sha256(data).hexdigest() != receipt.get("sbir_sha256"):
        return fail(f"input {sbir_path} does not match sbir_sha256")
    if len(data) != receipt.get("sbir_bytes"):
        return fail("sbir_bytes mismatch")
    if parse_sbir_header(data)[0] != receipt.get("header_merkle_root"):
        return fail("header_merkle_root mismatch")

    if integrity_only:
        print(f"INTEGRITY-ONLY {receipt_path.name:<40} verdict={receipt.get('verdict_name'):<12} "
              f"(no checker was re-run)")
        return True

    rerun = agree_deciding = 0
    agree_families: set[str] = set()
    rebuilt: list[str] = []
    missing: list[str] = []
    for c in checkers:
        name = c.get("name")
        if name == "hip_gpu":
            missing.append("hip_gpu (GPU is not re-run by verify-receipt)")
            continue
        lc = local.get(name)
        if lc is None:
            missing.append(name)
            continue
        try:
            v = run_cpu_checker(lc, sbir_path)
        except Exception as exc:
            return fail(f"{name} could not be re-run: {exc}")
        rerun += 1
        if sha256_file(lc["path"]) != c.get("checker_sha256"):
            rebuilt.append(name)
        if v != c.get("verdict"):
            return fail(f"{name} re-run gives {VERDICT_NAMES.get(v, v)}, receipt records "
                        f"{c.get('verdict_name')}")
        if v in DECIDING and v == verdict:
            agree_deciding += 1
            agree_families.add(checker_family(str(name)))
    need = receipt.get("min_quorum", 0)
    if len(agree_families) < need:
        return fail(f"re-ran {len(agree_families)} distinct deciding family/families ({agree_deciding} checker(s)) agreeing with {receipt.get('verdict_name')}, "
                    f"need {need}; not available here: {missing}")
    print(
        f"RECHECKED {receipt_path.name:<40} verdict={receipt.get('verdict_name'):<12} "
        f"re-run={rerun}/{len(checkers)} deciding-agree={agree_deciding}"
        + (f" rebuilt-binaries={rebuilt}" if rebuilt else " binaries=identical")
        + (f" not-re-run={missing}" if missing else "")
    )
    return True


def cmd_verify_receipt(args: argparse.Namespace) -> int:
    receipt_paths = expand_paths(args.receipts)
    if not receipt_paths:
        print("ERROR: No receipt files matched.", file=sys.stderr)
        return 1
    if args.sbir and len(receipt_paths) != 1:
        print("ERROR: --sbir may only be used with a single receipt file.", file=sys.stderr)
        return 1
    root = find_repo_root()
    local = {c["name"]: c for c in discover_cpu_checkers(root)}
    sbir_override = Path(args.sbir) if args.sbir else None
    ok = sum(
        1 for rp in receipt_paths
        if verify_one_receipt(rp, sbir_override, args.integrity_only, root, local)
    )
    if ok != len(receipt_paths):
        print(f"FAILED: {len(receipt_paths) - ok}/{len(receipt_paths)} receipt(s) failed.", file=sys.stderr)
        return 1
    mode = "integrity-checked only (nothing re-run)" if args.integrity_only else "re-checked"
    print(f"{ok}/{len(receipt_paths)} receipt(s) {mode}.")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Multi-compiler cryptographic quorum certifier for SBIR v1"
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_cert = sub.add_parser("certify", help="Certify .sbir files across all available checkers")
    p_cert.add_argument("files", nargs="+", help="SBIR v1 files or glob patterns")
    p_cert.add_argument("--out-dir", required=True, help="Output directory for .receipt.json files")
    p_cert.add_argument(
        "--with-hip-gpu",
        action="store_true",
        help="Also run AMD HIP GPU checker and enforce cpu_gpu_mismatches == 0",
    )
    p_cert.add_argument(
        "--min-quorum",
        type=int,
        default=3,
        help="Minimum number of agreeing checkers required (default: 3)",
    )
    p_cert.set_defaults(func=cmd_certify)

    p_ver = sub.add_parser(
        "verify-receipt",
        help="Re-check receipts: find the input, match its hash, re-run the recorded checkers",
    )
    p_ver.add_argument("receipts", nargs="+", help="Receipt JSON file(s) or glob patterns")
    p_ver.add_argument("--sbir", default=None, help="Input .sbir to use instead of the receipt's `file`")
    p_ver.add_argument(
        "--integrity-only",
        action="store_true",
        help="Only check the receipt checksum and the input hash; re-run nothing (says so in its output)",
    )
    p_ver.set_defaults(func=cmd_verify_receipt)

    args = parser.parse_args()
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
