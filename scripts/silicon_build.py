#!/usr/bin/env python3
"""
silicon_build.py — Pure Python 3 stdlib Consumer-Hardware Lean 4.37
Early-Cutoff Incremental Build Driver & CAS Benchmark.

Features:
  - Deterministic .sbih extraction (strips theorem/lemma proof bodies, keeps
    imports, defs, inductives, structures, instances, @[simp], and theorem/lemma
    type signatures).
  - Local Content-Addressed Store (--cas-dir) keyed by:
      SHA-256(source_bytes || dep_sbih_hashes || lean_version || module_name)
  - Early-Cutoff Incremental Rebuild: proof-body-only edits preserve .sbih hash
    and skip 100% of downstream module rebuilds via CAS .olean reuse.
  - --bench-cas-demo: runs all 4 scenarios (Cold, Naive Proof-Body, Early-Cutoff
    Proof-Body + CasApp soundness check, Type/Def Invalidation) on real stock
    Lean 4.37 and records exact wall-clock ms and Win32 PeakWorkingSetSize.
"""

from __future__ import annotations

import argparse
import ctypes
import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple


# ---------------------------------------------------------------------------
# Win32 / POSIX Peak Working Set Memory Measurement (stdlib only)
# ---------------------------------------------------------------------------

if sys.platform == "win32":
    import ctypes.wintypes as wt

    class _PROCESS_MEMORY_COUNTERS(ctypes.Structure):
        _fields_ = [
            ("cb", wt.DWORD),
            ("PageFaultCount", wt.DWORD),
            ("PeakWorkingSetSize", ctypes.c_size_t),
            ("WorkingSetSize", ctypes.c_size_t),
            ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
            ("QuotaPagedPoolUsage", ctypes.c_size_t),
            ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
            ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
            ("PagefileUsage", ctypes.c_size_t),
            ("PeakPagefileUsage", ctypes.c_size_t),
        ]


def _get_process_peak_ws_bytes(proc: subprocess.Popen) -> int:
    if sys.platform == "win32":
        try:
            pmc = _PROCESS_MEMORY_COUNTERS()
            pmc.cb = ctypes.sizeof(pmc)
            ok = ctypes.windll.kernel32.K32GetProcessMemoryInfo(
                int(proc._handle), ctypes.byref(pmc), pmc.cb
            )
            if ok:
                return int(pmc.PeakWorkingSetSize)
        except Exception:
            pass
    return 0


def run_timed_subprocess(
    cmd: List[str], env: Optional[Dict[str, str]] = None, cwd: Optional[Path] = None
) -> Tuple[int, float, int, str, str]:
    """Run subprocess, returning (returncode, wall_ms, peak_ws_bytes, stdout, stderr)."""
    t0 = time.perf_counter_ns()
    proc = subprocess.Popen(
        cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        env=env,
        cwd=str(cwd) if cwd else None,
    )
    stdout, stderr = proc.communicate()
    t1 = time.perf_counter_ns()
    peak_ws = _get_process_peak_ws_bytes(proc)
    wall_ms = (t1 - t0) / 1_000_000.0
    return proc.returncode, wall_ms, peak_ws, stdout, stderr


# ---------------------------------------------------------------------------
# Deterministic .sbih Extraction (Strips theorem/lemma proof bodies)
# ---------------------------------------------------------------------------

_TOP_DECL_STARTERS = {
    "import",
    "module",
    "prelude",
    "theorem",
    "lemma",
    "def",
    "abbrev",
    "irreducible_def",
    "inductive",
    "coinductive",
    "structure",
    "class",
    "instance",
    "axiom",
    "opaque",
    "constant",
    "namespace",
    "section",
    "end",
    "open",
    "export",
    "include",
    "omit",
    "variable",
    "variables",
    "universe",
    "universes",
    "attribute",
    "private",
    "protected",
    "public",
    "meta",
    "scoped",
    "local",
    "noncomputable",
    "unsafe",
    "partial",
    "mutual",
    "macro",
    "macro_rules",
    "syntax",
    "elab",
    "elab_rules",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "notation",
    "set_option",
    "initialize",
    "builtin_initialize",
    "deriving",
    "seal",
    "alias",
    "run_cmd",
    "#check",
    "#eval",
    "#print",
    "#reduce",
}


def strip_lean_comments(src: str) -> str:
    """Remove Lean line comments (-- ...) and nested block comments (/- ... -/) outside strings."""
    out: List[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
                if block_depth == 0:
                    out.append(" ")
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue

        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _split_top_level_blocks(clean_src: str) -> List[str]:
    """Split comment-stripped Lean source into top-level command/declaration blocks."""
    lines = clean_src.splitlines()
    blocks: List[List[str]] = []
    current: List[str] = []

    for line in lines:
        stripped = line.strip()
        if not stripped:
            continue
        is_col0 = len(line) > 0 and not line[0].isspace()
        first_tok = stripped.split()[0] if stripped.split() else ""
        starts_new = is_col0 and (
            first_tok in _TOP_DECL_STARTERS
            or stripped.startswith("@[")
            or stripped.startswith("/--")
        )
        if starts_new and current:
            blocks.append(current)
            current = [line]
        else:
            current.append(line)
    if current:
        blocks.append(current)
    return ["\n".join(b) for b in blocks]


def _is_theorem_or_lemma_block(block: str) -> bool:
    """Return True if a top-level block declares a theorem or lemma."""
    # Strip leading @[...] attributes and modifiers
    text = block.lstrip()
    while text.startswith("@["):
        depth = 0
        end_idx = -1
        for idx, ch in enumerate(text):
            if ch == "[":
                depth += 1
            elif ch == "]":
                depth -= 1
                if depth == 0:
                    end_idx = idx
                    break
        if end_idx == -1:
            break
        text = text[end_idx + 1 :].lstrip()

    tokens = re.findall(r"[A-Za-z_#][A-Za-z0-9_']*", text)
    for tok in tokens:
        if tok in {"private", "protected", "public", "meta", "scoped", "local", "noncomputable", "unsafe", "partial"}:
            continue
        return tok in {"theorem", "lemma"}
    return False


def _strip_theorem_proof_body(block: str) -> str:
    """Keep theorem/lemma signature up to depth-0 `:=` (after `:`, outside `let ... in`), preserving `where` clauses."""
    paren = brace = bracket = 0
    in_str = False
    seen_colon = False
    in_let_bind = False
    i = 0
    n = len(block)
    while i < n:
        ch = block[i]
        nxt = block[i + 1] if i + 1 < n else ""
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch == "(":
            paren += 1
        elif ch == ")":
            paren = max(0, paren - 1)
        elif ch == "{":
            brace += 1
        elif ch == "}":
            brace = max(0, brace - 1)
        elif ch == "[":
            bracket += 1
        elif ch == "]":
            bracket = max(0, bracket - 1)
        elif paren == 0 and brace == 0 and bracket == 0:
            if seen_colon and (ch.isalpha() or ch == "_"):
                j = i
                while j < n and (block[j].isalnum() or block[j] in "_'"):
                    j += 1
                word = block[i:j]
                if word == "let":
                    in_let_bind = True
                elif in_let_bind and word == "in":
                    in_let_bind = False
                i = j
                continue
            if in_let_bind and ch == ";":
                in_let_bind = False
            elif ch == ":" and nxt == "=":
                if seen_colon and not in_let_bind:
                    sig = block[:i].rstrip()
                    where_idx = block.find("\nwhere ", i)
                    if where_idx == -1:
                        where_idx = block.find("\nwhere\n", i)
                    if where_idx != -1:
                        return f"{sig} := <PROOF_STRIPPED>{block[where_idx:]}"
                    return f"{sig} := <PROOF_STRIPPED>"
                i += 2
                continue
            elif ch == ":":
                seen_colon = True
        i += 1
    return block


def extract_sbih(source_text: str) -> Tuple[str, str]:
    """
    Extract deterministic structural interface (.sbih) and its SHA-256 hex digest.
    Proof bodies of `theorem` and `lemma` declarations are stripped so proof-body
    edits yield an identical .sbih hash.
    """
    clean = strip_lean_comments(source_text)
    blocks = _split_top_level_blocks(clean)
    sbih_blocks: List[str] = []
    for b in blocks:
        if _is_theorem_or_lemma_block(b):
            stripped = _strip_theorem_proof_body(b)
        else:
            stripped = b
        # Normalize internal whitespace per line for determinism
        norm_lines = [" ".join(ln.split()) for ln in stripped.splitlines() if ln.strip()]
        if norm_lines:
            sbih_blocks.append("\n".join(norm_lines))
    sbih_text = "\n\n".join(sbih_blocks) + "\n"
    sbih_hash = hashlib.sha256(sbih_text.encode("utf-8")).hexdigest()
    return sbih_text, sbih_hash


# ---------------------------------------------------------------------------
# Dependency Graph & CAS Build Engine
# ---------------------------------------------------------------------------

def parse_imports(source_text: str) -> List[str]:
    clean = strip_lean_comments(source_text)
    imports: List[str] = []
    for line in clean.splitlines():
        m = re.match(r"^\s*import\s+([A-Za-z0-9_.]+)", line)
        if m:
            imports.append(m.group(1))
    return imports


def topo_sort_modules(module_files: Dict[str, Path]) -> Tuple[List[str], Dict[str, List[str]]]:
    deps: Dict[str, List[str]] = {}
    for mod, path in module_files.items():
        imps = parse_imports(path.read_text(encoding="utf-8"))
        deps[mod] = [imp for imp in imps if imp in module_files]

    visited: Dict[str, int] = {}
    order: List[str] = []

    def dfs(m: str) -> None:
        state = visited.get(m, 0)
        if state == 2:
            return
        if state == 1:
            raise RuntimeError(f"Cycle detected involving {m}")
        visited[m] = 1
        for d in deps[m]:
            dfs(d)
        visited[m] = 2
        order.append(m)

    for m in sorted(module_files.keys()):
        dfs(m)
    return order, deps


def compute_cas_key(
    source_bytes: bytes,
    dep_sbih_hashes: Dict[str, str],
    lean_version: str,
    module_name: str,
) -> str:
    h = hashlib.sha256()
    h.update(module_name.encode("utf-8"))
    h.update(b"\0")
    h.update(lean_version.encode("utf-8"))
    h.update(b"\0")
    h.update(source_bytes)
    h.update(b"\0")
    for dep in sorted(dep_sbih_hashes.keys()):
        h.update(dep.encode("utf-8"))
        h.update(b"=")
        h.update(dep_sbih_hashes[dep].encode("utf-8"))
        h.update(b"\0")
    return h.hexdigest()


def resolve_lean_toolchain(project_root: Path) -> Tuple[str, str, Dict[str, str]]:
    """Resolve `lean.exe` path, version string, and base LEAN_PATH from `lake env`."""
    res = subprocess.run(
        ["lake", "env", "lean", "--version"],
        cwd=str(project_root),
        capture_output=True,
        text=True,
        check=True,
    )
    lean_version = res.stdout.strip().splitlines()[0]

    env_res = subprocess.run(
        ["lake", "env", "python", "-c", "import os, shutil; print(shutil.which('lean') or ''); print(os.environ.get('LEAN_PATH', ''))"],
        cwd=str(project_root),
        capture_output=True,
        text=True,
        check=True,
    )
    lines = env_res.stdout.splitlines()
    lean_exe = lines[0].strip() if len(lines) > 0 and lines[0].strip() else "lean"
    base_lean_path = lines[1].strip() if len(lines) > 1 else ""
    base_env = os.environ.copy()
    if base_lean_path:
        base_env["LEAN_PATH"] = base_lean_path
    return lean_exe, lean_version, base_env


def _find_sbir_cas_bin() -> Optional[Path]:
    root = Path(__file__).resolve().parent.parent
    exe_name = "sbir-cas.exe" if sys.platform == "win32" else "sbir-cas"
    cand = root / "tools" / "sbir-cas" / "target" / "release" / exe_name
    return cand if cand.is_file() else None


def extract_sbih_for_file(src_path: Path, src_text: str, sbir_cas_bin: Optional[Path]) -> str:
    """Return .sbih hash via `sbir-cas hash-sbih` if built, else Python `extract_sbih`."""
    if sbir_cas_bin is not None:
        res = subprocess.run(
            [str(sbir_cas_bin), "hash-sbih", str(src_path)],
            capture_output=True,
            text=True,
            check=True,
        )
        return str(json.loads(res.stdout)["sbih_hash"])
    _, sbih_hash = extract_sbih(src_text)
    return sbih_hash


def compute_exported_closure_hash(own_sbih_hash: str, dep_closure_hashes: List[str]) -> str:
    """Transitive exported interface hash matching `sbir-cas` `compute_exported_closure_hash`."""
    h = hashlib.sha256()
    h.update(b"SBIR-EXPORT-v1\0")
    own_b = own_sbih_hash.encode("utf-8")
    h.update(struct.pack("<I", len(own_b)))
    h.update(own_b)
    sorted_deps = sorted(dep_closure_hashes)
    h.update(struct.pack("<I", len(sorted_deps)))
    for dep in sorted_deps:
        dep_b = dep.encode("utf-8")
        h.update(struct.pack("<I", len(dep_b)))
        h.update(dep_b)
    return h.hexdigest()


def build_dag(
    module_files: Dict[str, Path],
    build_lib_dir: Path,
    cas_dir: Path,
    lean_exe: str,
    lean_version: str,
    base_env: Dict[str, str],
    early_cutoff: bool = True,
    force_rebuild_all: bool = False,
) -> Dict[str, object]:
    """Build a module DAG with optional CAS + Early-Cutoff."""
    build_lib_dir.mkdir(parents=True, exist_ok=True)
    cas_dir.mkdir(parents=True, exist_ok=True)

    order, deps = topo_sort_modules(module_files)
    sbir_cas_bin = _find_sbir_cas_bin()
    env = base_env.copy()
    sep = ";" if sys.platform == "win32" else ":"
    existing_lp = env.get("LEAN_PATH", "")
    env["LEAN_PATH"] = f"{build_lib_dir}{sep}{existing_lp}" if existing_lp else str(build_lib_dir)

    built_closure: Dict[str, str] = {}
    records: List[Dict[str, object]] = []
    total_wall_ms = 0.0
    max_peak_ws_bytes = 0
    rebuilt_count = 0
    skipped_count = 0
    all_ok = True

    t_start = time.perf_counter_ns()
    for mod in order:
        src_path = module_files[mod]
        src_bytes = src_path.read_bytes()
        src_text = src_bytes.decode("utf-8")
        sbih_hash = extract_sbih_for_file(src_path, src_text, sbir_cas_bin)
        sbih_text, _ = extract_sbih(src_text)

        dep_closures = {d: built_closure[d] for d in deps[mod]}
        closure_hash = compute_exported_closure_hash(sbih_hash, list(dep_closures.values()))
        built_closure[mod] = closure_hash
        cas_key = compute_cas_key(src_bytes, dep_closures, lean_version, mod)
        cas_entry = cas_dir / cas_key

        mod_rel = Path(*mod.split("."))
        olean_out = build_lib_dir / mod_rel.with_suffix(".olean")
        ilean_out = build_lib_dir / mod_rel.with_suffix(".ilean")
        olean_out.parent.mkdir(parents=True, exist_ok=True)

        cas_olean = cas_entry / f"{mod}.olean"
        cas_ilean = cas_entry / f"{mod}.ilean"

        if early_cutoff and not force_rebuild_all and cas_olean.exists():
            t_hit0 = time.perf_counter_ns()
            shutil.copy2(cas_olean, olean_out)
            if cas_ilean.exists():
                shutil.copy2(cas_ilean, ilean_out)
            hit_ms = (time.perf_counter_ns() - t_hit0) / 1_000_000.0
            skipped_count += 1
            records.append(
                {
                    "module": mod,
                    "action": "skipped_cas_hit",
                    "cas_key": cas_key,
                    "sbih_hash": sbih_hash,
                    "compile_ms": round(hit_ms, 3),
                    "peak_ws_bytes": 0,
                    "exit_code": 0,
                }
            )
            continue

        cmd = [
            lean_exe,
            str(src_path),
            "-o",
            str(olean_out),
            "-i",
            str(ilean_out),
        ]
        rc, ms, peak_ws, stdout, stderr = run_timed_subprocess(cmd, env=env)
        max_peak_ws_bytes = max(max_peak_ws_bytes, peak_ws)
        rebuilt_count += 1

        if rc != 0:
            all_ok = False
            records.append(
                {
                    "module": mod,
                    "action": "rebuild_failed",
                    "cas_key": cas_key,
                    "sbih_hash": sbih_hash,
                    "compile_ms": round(ms, 3),
                    "peak_ws_bytes": peak_ws,
                    "exit_code": rc,
                    "stderr": (stderr or stdout).strip(),
                }
            )
            break

        if early_cutoff:
            cas_entry.mkdir(parents=True, exist_ok=True)
            shutil.copy2(olean_out, cas_olean)
            if ilean_out.exists():
                shutil.copy2(ilean_out, cas_ilean)
            (cas_entry / f"{mod}.sbih").write_text(sbih_text, encoding="utf-8")
            (cas_entry / "meta.json").write_text(
                json.dumps(
                    {
                        "module": mod,
                        "cas_key": cas_key,
                        "sbih_hash": sbih_hash,
                        "dep_closure_hashes": dep_closures,
                        "lean_version": lean_version,
                    },
                    indent=2,
                ),
                encoding="utf-8",
            )

        records.append(
            {
                "module": mod,
                "action": "rebuilt",
                "cas_key": cas_key,
                "sbih_hash": sbih_hash,
                "compile_ms": round(ms, 3),
                "peak_ws_bytes": peak_ws,
                "exit_code": 0,
            }
        )

    total_wall_ms = (time.perf_counter_ns() - t_start) / 1_000_000.0
    return {
        "success": all_ok,
        "early_cutoff": early_cutoff,
        "total_wall_ms": round(total_wall_ms, 3),
        "max_peak_ws_bytes": max_peak_ws_bytes,
        "max_peak_ws_mb": round(max_peak_ws_bytes / (1024 * 1024), 2),
        "rebuilt_count": rebuilt_count,
        "skipped_count": skipped_count,
        "modules": records,
    }


# ---------------------------------------------------------------------------
# 4-Scenario CAS & Early-Cutoff Benchmark (--bench-cas-demo)
# ---------------------------------------------------------------------------

def run_cas_demo_benchmark(project_root: Path, out_json: Optional[Path]) -> Dict[str, object]:
    demo_dir = project_root / "spine_bench" / "cas_demo"
    work_dir = demo_dir / ".bench_work"
    if work_dir.exists():
        shutil.rmtree(work_dir)
    src_dir = work_dir / "src"
    src_dir.mkdir(parents=True, exist_ok=True)

    mod_names = ["CasBase", "CasMid", "CasTop", "CasApp"]
    for m in mod_names:
        shutil.copy2(demo_dir / f"{m}.lean", src_dir / f"{m}.lean")

    module_files = {m: src_dir / f"{m}.lean" for m in mod_names}
    lean_exe, lean_version, base_env = resolve_lean_toolchain(project_root)

    cas_dir = work_dir / "cas"
    lib_dir = work_dir / "lib"

    # (a) Cold full build
    cold_res = build_dag(
        module_files, lib_dir, cas_dir, lean_exe, lean_version, base_env,
        early_cutoff=True, force_rebuild_all=True,
    )
    assert cold_res["success"], f"Cold build failed: {cold_res}"
    cold_base_sbih = cold_res["modules"][0]["sbih_hash"]

    # Prepare proof-body-only edit in CasBase.lean
    orig_base = (src_dir / "CasBase.lean").read_text(encoding="utf-8")
    proof_edited_base = orig_base.replace(
        "  | succ k ih =>\n    simp only [sumUpTo, Nat.mul_add, ih, Nat.add_mul]\n    omega",
        "  | succ k ih =>\n    have h_step : sumUpTo (k + 1) = sumUpTo k + (k + 1) := rfl\n    rw [h_step, Nat.mul_add, ih]\n    simp only [Nat.mul_add, Nat.add_mul]\n    omega",
    )
    assert proof_edited_base != orig_base, "Failed to apply proof-body edit"

    # (b) Stock naive transitive rebuild after proof-body edit
    (src_dir / "CasBase.lean").write_text(proof_edited_base, encoding="utf-8")
    naive_lib = work_dir / "lib_naive"
    naive_res = build_dag(
        module_files, naive_lib, cas_dir, lean_exe, lean_version, base_env,
        early_cutoff=False, force_rebuild_all=True,
    )
    assert naive_res["success"], f"Naive rebuild failed: {naive_res}"

    # (c) Early-Cutoff rebuild after the EXACT same proof-body edit
    # lib_dir still has the cold-built .oleans and cas_dir has the cold CAS entries.
    early_res = build_dag(
        module_files, lib_dir, cas_dir, lean_exe, lean_version, base_env,
        early_cutoff=True, force_rebuild_all=False,
    )
    assert early_res["success"], f"Early-cutoff rebuild failed: {early_res}"
    early_base_sbih = early_res["modules"][0]["sbih_hash"]
    assert early_base_sbih == cold_base_sbih, "Proof-body edit unexpectedly changed .sbih hash!"
    assert early_res["rebuilt_count"] == 1 and early_res["skipped_count"] == 3

    # Verify CasApp.olean still checks cleanly against the newly compiled CasBase.olean!
    verify_harness = work_dir / "VerifyCasApp.lean"
    verify_harness.write_text(
        "import CasApp\n#check app_cert\n#check sumUpTo_double\n",
        encoding="utf-8",
    )
    sep = ";" if sys.platform == "win32" else ":"
    verify_env = base_env.copy()
    verify_env["LEAN_PATH"] = f"{lib_dir}{sep}{verify_env.get('LEAN_PATH', '')}"
    v_rc, v_ms, v_ws, v_out, v_err = run_timed_subprocess(
        [lean_exe, str(verify_harness)], env=verify_env
    )
    assert v_rc == 0, f"Post-early-cutoff CasApp verification failed: {v_err or v_out}"

    # (d) Type-signature / def edit in CasBase.lean (proves invalidation fires cleanly)
    type_edited_base = proof_edited_base.replace(
        "def baseScale : Nat := 3",
        "def baseScale : Nat := 7",
    )
    assert type_edited_base != proof_edited_base
    (src_dir / "CasBase.lean").write_text(type_edited_base, encoding="utf-8")
    invalidation_res = build_dag(
        module_files, lib_dir, cas_dir, lean_exe, lean_version, base_env,
        early_cutoff=True, force_rebuild_all=False,
    )
    assert invalidation_res["success"], f"Invalidation rebuild failed: {invalidation_res}"
    inv_base_sbih = invalidation_res["modules"][0]["sbih_hash"]
    assert inv_base_sbih != cold_base_sbih, "Type/def edit did not change .sbih hash!"
    assert invalidation_res["rebuilt_count"] == 4, f"Expected full 4-module transitive invalidation, got {invalidation_res}"

    speedup = (
        naive_res["total_wall_ms"] / early_res["total_wall_ms"]
        if early_res["total_wall_ms"] > 0
        else 0.0
    )

    report = {
        "lean_version": lean_version,
        "chain": mod_names,
        "cold_base_sbih_sha256": cold_base_sbih,
        "proof_edit_base_sbih_sha256": early_base_sbih,
        "sbih_preserved_on_proof_edit": (cold_base_sbih == early_base_sbih),
        "type_edit_base_sbih_sha256": inv_base_sbih,
        "sbih_invalidated_on_type_def_edit": (cold_base_sbih != inv_base_sbih),
        "early_cutoff_speedup_vs_naive": round(speedup, 2),
        "post_early_cutoff_casapp_check": {
            "exit_code": v_rc,
            "wall_ms": round(v_ms, 3),
            "peak_ws_bytes": v_ws,
            "peak_ws_mb": round(v_ws / (1024 * 1024), 2),
        },
        "scenarios": {
            "a_cold_full_build": cold_res,
            "b_naive_transitive_proof_edit": naive_res,
            "c_early_cutoff_proof_edit": early_res,
            "d_type_def_invalidation_rebuild": invalidation_res,
        },
    }

    if out_json:
        out_json.parent.mkdir(parents=True, exist_ok=True)
        out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    return report


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Consumer-hardware Lean 4.37 Early-Cutoff Incremental Build Driver"
    )
    parser.add_argument(
        "--project-root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Lean project root containing lakefile.toml",
    )
    parser.add_argument(
        "--cas-dir",
        type=Path,
        default=None,
        help="Local CAS directory (default: <project-root>/.silicon_cas)",
    )
    parser.add_argument(
        "--bench-cas-demo",
        action="store_true",
        help="Run the 4-scenario CAS & Early-Cutoff benchmark on spine_bench/cas_demo/",
    )
    parser.add_argument(
        "--out-json",
        type=Path,
        default=None,
        help="Write JSON report to this path",
    )
    parser.add_argument(
        "files",
        nargs="*",
        type=Path,
        help="Lean source files to build incrementally with CAS + Early-Cutoff",
    )
    args = parser.parse_args()
    project_root = args.project_root.resolve()

    if args.bench_cas_demo:
        report = run_cas_demo_benchmark(project_root, args.out_json)
        print(json.dumps(report, indent=2))
        return 0

    if not args.files:
        parser.error("Provide .lean files to build or pass --bench-cas-demo")

    lean_exe, lean_version, base_env = resolve_lean_toolchain(project_root)
    cas_dir = (args.cas_dir or (project_root / ".silicon_cas")).resolve()
    lib_dir = project_root / ".silicon_build_lib"
    module_files = {p.stem: p.resolve() for p in args.files}
    res = build_dag(
        module_files, lib_dir, cas_dir, lean_exe, lean_version, base_env,
        early_cutoff=True, force_rebuild_all=False,
    )
    if args.out_json:
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(res, indent=2))
    return 0 if res["success"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
