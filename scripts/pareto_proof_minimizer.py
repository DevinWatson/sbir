#!/usr/bin/env python3
"""Pareto Top-N .sbih Early-Cutoff Proof Minimizer for Lean 4.

Uses pure Python 3 stdlib + stock Lean (from community-rh `lake env`) + `sbir-cas.exe`.
Every proof-body edit is gated by:
  1. Bit-identical `.sbih` hash (`sbir-cas.exe hash-sbih`), ensuring 0 downstream rebuilds.
  2. Stock Lean `v4.37.0-rc1` compilation (`exit=0`) and 0 `sorry`/`admit`/`native_decide`.
Import pruning is run in a separate final phase after `.sbih` invariance is verified.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Tuple

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

DEFAULT_COMMUNITY_RH = Path(os.environ.get("COMMUNITY_RH_DIR", "../community-rh"))
DEFAULT_SBIR_CAS = Path(r"<REPO_ROOT>\tools\sbir-cas\target\release\sbir-cas.exe")
DEFAULT_PILOT_DIR = Path(r"<REPO_ROOT>\spine_bench\pareto_pilot")

THM_RE = re.compile(
    r"^(\s*)(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_.'\u0080-\uffff]*)"
)
DECL_RE = re.compile(
    r"^(\s*)(?:@\[|/--|/-!|(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque|macro|syntax|elab|attribute|section|end|namespace|open|variable|universe|import|set_option|#))(?:\s|$|\[)"
)
FORBIDDEN_RE = re.compile(r"\b(?:sorry|admit|native_decide)\b")


@dataclass
class TheoremSpan:
    name: str
    kind: str
    start: int  # 0-based inclusive line index
    end: int    # 0-based exclusive line index
    indent: int

    @property
    def line_count(self) -> int:
        return self.end - self.start


def resolve_lean_env(community_rh_dir: Path) -> Tuple[str, Dict[str, str]]:
    """Resolve stock `lean` binary and `LEAN_PATH` once via `lake env`."""
    cmd = [
        "lake",
        "env",
        sys.executable,
        "-c",
        "import json, os, shutil; print(json.dumps({'lean': shutil.which('lean'), 'LEAN_PATH': os.environ.get('LEAN_PATH', ''), 'PATH': os.environ.get('PATH', '')}))",
    ]
    res = subprocess.run(cmd, cwd=str(community_rh_dir), capture_output=True, text=True, check=True)
    info = json.loads(res.stdout.strip().splitlines()[-1])
    lean_exe = info["lean"]
    if not lean_exe:
        raise RuntimeError("Could not locate `lean` inside `lake env`.")
    env = os.environ.copy()
    env["LEAN_PATH"] = info["LEAN_PATH"]
    env["PATH"] = info["PATH"]
    return lean_exe, env


def hash_sbih(sbir_cas: Path, lean_file: Path) -> dict:
    res = subprocess.run(
        [str(sbir_cas), "hash-sbih", str(lean_file)],
        capture_output=True,
        text=True,
        check=True,
    )
    return json.loads(res.stdout)


def compile_lean(lean_exe: str, lean_env: Dict[str, str], lean_file: Path, timeout_s: float = 45.0) -> Tuple[bool, float, str]:
    t0 = time.perf_counter()
    try:
        res = subprocess.run(
            [lean_exe, str(lean_file)],
            env=lean_env,
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
        ms = (time.perf_counter() - t0) * 1000.0
        out = (res.stdout + "\n" + res.stderr).strip()
        return res.returncode == 0, ms, out
    except subprocess.TimeoutExpired:
        ms = (time.perf_counter() - t0) * 1000.0
        return False, ms, "TIMEOUT"


def strip_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", " ", text, flags=re.DOTALL)
    text = re.sub(r"--[^\n]*", "", text)
    return text


def has_forbidden(text: str) -> bool:
    return bool(FORBIDDEN_RE.search(strip_comments(text)))


def parse_theorems(lines: List[str]) -> List[TheoremSpan]:
    thms: List[TheoremSpan] = []
    i = 0
    n = len(lines)
    in_bc = 0
    while i < n:
        line = lines[i]
        s = line.strip()
        if in_bc > 0:
            in_bc += line.count("/-") - line.count("-/")
            if in_bc < 0:
                in_bc = 0
            i += 1
            continue
        if s.startswith("/-") and not s.startswith("/--") and not s.startswith("/-!"):
            in_bc += line.count("/-") - line.count("-/")
            if in_bc < 0:
                in_bc = 0
            i += 1
            continue
        m = THM_RE.match(line)
        if m:
            indent = len(m.group(1))
            kind = m.group(2)
            name = m.group(3)
            start = i
            j = i + 1
            bc = line.count("/-") - line.count("-/")
            if bc < 0:
                bc = 0
            while j < n:
                lj = lines[j]
                sj = lj.strip()
                if bc > 0:
                    bc += lj.count("/-") - lj.count("-/")
                    if bc < 0:
                        bc = 0
                    j += 1
                    continue
                if sj.startswith("/-") and not sj.startswith("/--") and not sj.startswith("/-!"):
                    bc += lj.count("/-") - lj.count("-/")
                    if bc < 0:
                        bc = 0
                    j += 1
                    continue
                dm = DECL_RE.match(lj)
                if dm and len(dm.group(1)) <= indent:
                    break
                j += 1
            end = j
            while end > start + 1 and not lines[end - 1].strip():
                end -= 1
            thms.append(TheoremSpan(name=name, kind=kind, start=start, end=end, indent=indent))
            i = j
            continue
        i += 1
    return thms


def find_by_offset(thm_lines: List[str]) -> Optional[Tuple[int, int]]:
    """Return (line_idx_within_thm, col_after_by) for the proof `:= by` or `by`."""
    in_bc = 0
    for idx, line in enumerate(thm_lines):
        if in_bc > 0:
            in_bc += line.count("/-") - line.count("-/")
            if in_bc < 0:
                in_bc = 0
            continue
        code = line.split("--", 1)[0]
        if "/-" in code:
            in_bc += code.count("/-") - code.count("-/")
            if in_bc < 0:
                in_bc = 0
        m = re.search(r":=\s*by\b", code)
        if m:
            return idx, m.end()
    return None


def extract_premises_and_axioms(
    lean_exe: str, lean_env: Dict[str, str], lean_file: Path, tmp_dir: Path
) -> Tuple[Dict[str, List[str]], Dict[str, List[str]], bool]:
    """Run a single Lean probe using `Expr.getUsedConstants` and `Lean.collectAxioms`."""
    raw = lean_file.read_text(encoding="utf-8", errors="replace")
    lines = raw.splitlines(keepends=True)
    is_module = any(ln.strip() == "module" for ln in lines[:25])
    insert_idx = 0
    for idx, ln in enumerate(lines):
        s = ln.strip()
        if s == "module":
            insert_idx = max(insert_idx, idx + 1)
        elif re.match(r"^(?:public\s+|private\s+|meta\s+)*import\s+", s):
            insert_idx = idx + 1
    has_import_lean = any(re.match(r"^(?:public\s+|private\s+|meta\s+)*import\s+Lean\b", ln.strip()) for ln in lines[: insert_idx + 2])
    probe_lines = list(lines)
    if not has_import_lean:
        imp_stmt = "public meta import Lean\n" if is_module else "import Lean\n"
        probe_lines.insert(insert_idx, imp_stmt)
    probe_footer = """
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  for (n, ci) in env.constants.map₂.toList do
    match ci with
    | .thmInfo v =>
      let used := v.value.getUsedConstants.toList.map (·.toString)
      let axsArr ← liftCoreM (Lean.collectAxioms n)
      let axs := axsArr.toList.map (·.toString)
      IO.println s!"PROBE_THM|{n}|{String.intercalate "," used}|{String.intercalate "," axs}"
    | _ => pure ()
"""
    probe_file = tmp_dir / f"probe_{lean_file.name}"
    probe_file.write_text("".join(probe_lines) + "\n" + probe_footer, encoding="utf-8")
    ok, _, out = compile_lean(lean_exe, lean_env, probe_file, timeout_s=60.0)
    if not ok:
        print(f"  [WARN] probe failed for {lean_file.name}: {out[:300]}", flush=True)
    premises: Dict[str, List[str]] = {}
    axioms: Dict[str, List[str]] = {}
    for line in out.splitlines():
        if line.startswith("PROBE_THM|"):
            parts = line.split("|", 3)
            if len(parts) == 4:
                full_name, used_s, axs_s = parts[1], parts[2], parts[3]
                short = full_name.split(".")[-1]
                used_list = [u for u in used_s.split(",") if u]
                axs_list = [a for a in axs_s.split(",") if a]
                premises[short] = used_list
                premises[full_name] = used_list
                axioms[full_name] = axs_list
    return premises, axioms, ok


def filter_seed_premises(raw_consts: List[str], local_names: set) -> List[str]:
    """Filter kernel constants down to useful user/Mathlib lemma short names."""
    skip_prefixes = (
        "Eq.", "And.", "Or.", "Not.", "Iff.", "Exists.", "Subtype.", "Prod.",
        "Nat.", "Int.", "Real.", "Complex.", "Classical.", "Lean.", "Init.",
        "propext", "Quot.", "funext", "congr", "rfl", "id", "OfNat.", "HAdd.",
        "HSub.", "HMul.", "HDiv.", "HPow.", "LT.", "LE.", "GT.", "GE.",
        "Add.", "Mul.", "Sub.", "Div.", "Neg.", "Inv.", "Zero.", "One.",
        "Decidable.", "ite", "dite", "match_", "_",
    )
    out: List[str] = []
    seen = set()
    for c in raw_consts:
        if any(c.startswith(p) for p in skip_prefixes):
            continue
        if c.endswith(".rec") or c.endswith(".casesOn") or c.endswith(".mk"):
            continue
        short = c.split(".")[-1]
        if not short or short.startswith("_") or short in seen or short in local_names:
            continue
        if len(short) < 3:
            continue
        seen.add(short)
        out.append(short)
        if len(out) >= 12:
            break
    return out


def gate_candidate(
    candidate_text: str,
    target_sbih: str,
    sbir_cas: Path,
    lean_exe: str,
    lean_env: Dict[str, str],
    tmp_file: Path,
    timeout_s: float = 35.0,
) -> Tuple[bool, float]:
    """Gate a candidate proof-body edit: must not use sorry, must preserve .sbih, must compile."""
    if has_forbidden(candidate_text):
        return False, 0.0
    tmp_file.write_text(candidate_text, encoding="utf-8")
    h = hash_sbih(sbir_cas, tmp_file)
    if h["sbih_hash"] != target_sbih:
        return False, 0.0
    ok, ms, _ = compile_lean(lean_exe, lean_env, tmp_file, timeout_s=timeout_s)
    return ok, ms


def try_premise_collapse(
    lines: List[str],
    thm: TheoremSpan,
    seed_premises: List[str],
    target_sbih: str,
    sbir_cas: Path,
    lean_exe: str,
    lean_env: Dict[str, str],
    tmp_file: Path,
) -> Tuple[List[str], Optional[str]]:
    """Pass 3: Try collapsing the entire theorem body using kernel-premise-seeded tactics."""
    thm_lines = lines[thm.start : thm.end]
    if len(thm_lines) <= 2:
        return lines, None
    by_loc = find_by_offset(thm_lines)
    if by_loc is None:
        return lines, None
    by_idx, by_col = by_loc
    prefix_head = thm_lines[:by_idx] + [thm_lines[by_idx][:by_col]]

    tactics = [
        "simpa",
        "grind",
        "linarith",
        "ring",
        "positivity",
        "fun_prop",
        "norm_num",
        "omega",
    ]
    if seed_premises:
        plist = ", ".join(seed_premises[:8])
        tactics.extend([
            f"simpa [{plist}]",
            f"grind [{plist}]",
        ])

    for tac in tactics:
        new_thm_lines = list(prefix_head)
        new_thm_lines[-1] = new_thm_lines[-1] + f" {tac}\n"
        if len(new_thm_lines) >= len(thm_lines):
            continue
        cand = lines[: thm.start] + new_thm_lines + lines[thm.end :]
        ok, _ = gate_candidate("".join(cand), target_sbih, sbir_cas, lean_exe, lean_env, tmp_file)
        if ok:
            return cand, tac
    return lines, None


def try_binding_collapse(
    lines: List[str],
    thm: TheoremSpan,
    target_sbih: str,
    sbir_cas: Path,
    lean_exe: str,
    lean_env: Dict[str, str],
    tmp_file: Path,
) -> Tuple[List[str], int]:
    """Pass 2: Single-use have/let tail & binding collapse, rw/simp chaining."""
    thm_lines = lines[thm.start : thm.end]
    by_loc = find_by_offset(thm_lines)
    if by_loc is None:
        return lines, 0
    by_idx, _ = by_loc
    edits = 0

    # Build a batched rewrite first, fall back to one-by-one if needed
    def apply_patterns(blk: List[str]) -> Tuple[List[str], List[Tuple[int, int, List[str]]]]:
        repls: List[Tuple[int, int, List[str]]] = []
        i = by_idx + 1
        while i + 1 < len(blk):
            l1 = blk[i]
            l2 = blk[i + 1]
            s1 = l1.strip()
            s2 = l2.strip()
            ind1 = len(l1) - len(l1.lstrip())
            ind2 = len(l2) - len(l2.lstrip())
            if ind1 == ind2:
                # have h := e; exact h -> exact e
                m_have = re.match(r"^(?:have|let)\s+([A-Za-z_][A-Za-z0-9_']*)\s*(?::[^:=]+)?\s*:=\s*(.+)$", s1)
                if m_have and not s1.endswith("by"):
                    var_name, expr = m_have.group(1), m_have.group(2).strip()
                    if re.match(rf"^exact\s+{re.escape(var_name)}$", s2):
                        repls.append((i, i + 2, [" " * ind1 + f"exact {expr}\n"]))
                        i += 2
                        continue
                # rw [a]; rw [b] -> rw [a, b]
                m_rw1 = re.match(r"^rw\s+\[(.+)\]$", s1)
                m_rw2 = re.match(r"^rw\s+\[(.+)\]$", s2)
                if m_rw1 and m_rw2:
                    merged = f"rw [{m_rw1.group(1)}, {m_rw2.group(1)}]"
                    repls.append((i, i + 2, [" " * ind1 + merged + "\n"]))
                    i += 2
                    continue
                # simp ...; exact h -> simpa ... using h
                m_simp = re.match(r"^simp(\s+only)?(\s+\[[^\]]*\])?$", s1)
                m_ex = re.match(r"^exact\s+(.+)$", s2)
                if m_simp and m_ex:
                    only_p = m_simp.group(1) or ""
                    args_p = m_simp.group(2) or ""
                    repls.append((i, i + 2, [" " * ind1 + f"simpa{only_p}{args_p} using {m_ex.group(1)}\n"]))
                    i += 2
                    continue
            i += 1
        return blk, repls

    _, repls = apply_patterns(thm_lines)
    if not repls:
        return lines, 0

    # Try batch first
    new_blk: List[str] = []
    pos = 0
    for a, b, rep in repls:
        new_blk.extend(thm_lines[pos:a])
        new_blk.extend(rep)
        pos = b
    new_blk.extend(thm_lines[pos:])
    cand = lines[: thm.start] + new_blk + lines[thm.end :]
    ok, _ = gate_candidate("".join(cand), target_sbih, sbir_cas, lean_exe, lean_env, tmp_file)
    if ok:
        return cand, len(repls)

    # Fallback: one-by-one from bottom to top
    cur_blk = list(thm_lines)
    for a, b, rep in reversed(repls):
        trial_blk = cur_blk[:a] + rep + cur_blk[b:]
        cand = lines[: thm.start] + trial_blk + lines[thm.end :]
        ok, _ = gate_candidate("".join(cand), target_sbih, sbir_cas, lean_exe, lean_env, tmp_file)
        if ok:
            cur_blk = trial_blk
            edits += 1
    return lines[: thm.start] + cur_blk + lines[thm.end :], edits


def try_dead_step_delta_debug(
    lines: List[str],
    thm: TheoremSpan,
    target_sbih: str,
    sbir_cas: Path,
    lean_exe: str,
    lean_env: Dict[str, str],
    tmp_file: Path,
    max_probes: int = 15,
) -> Tuple[List[str], int]:
    """Pass 1: Drop unused have/let/show/change/simp/rw/dsimp steps gated by .sbih + lean."""
    cur_blk = list(lines[thm.start : thm.end])
    by_loc = find_by_offset(cur_blk)
    if by_loc is None:
        return lines, 0
    by_idx, _ = by_loc
    dropped_lines = 0
    probes = 0

    idx = by_idx + 1
    while idx < len(cur_blk) and probes < max_probes:
        line = cur_blk[idx]
        s = line.strip()
        ind = len(line) - len(line.lstrip())
        if not s or s.startswith("--"):
            idx += 1
            continue

        # Identify span of this step (single line or indented block)
        span_end = idx + 1
        while span_end < len(cur_blk):
            nxt = cur_blk[span_end]
            ns = nxt.strip()
            if not ns:
                span_end += 1
                continue
            nind = len(nxt) - len(nxt.lstrip())
            if nind > ind:
                span_end += 1
            else:
                break

        should_try = False
        m_bind = re.match(r"^(?:have|let)\s+([A-Za-z_][A-Za-z0-9_']*)\b", s)
        if m_bind:
            ident = m_bind.group(1)
            rest_text = "".join(cur_blk[span_end:])
            if not re.search(rf"\b{re.escape(ident)}\b", rest_text):
                should_try = True
        elif re.match(r"^(?:show|change|dsimp|simp|rw|ring_nf|norm_num|push_neg|clear)\b", s):
            should_try = True

        if should_try and span_end < len(cur_blk):
            probes += 1
            trial_blk = cur_blk[:idx] + cur_blk[span_end:]
            cand = lines[: thm.start] + trial_blk + lines[thm.end :]
            ok, _ = gate_candidate("".join(cand), target_sbih, sbir_cas, lean_exe, lean_env, tmp_file)
            if ok:
                dropped_lines += span_end - idx
                cur_blk = trial_blk
                continue
        idx += 1

    return lines[: thm.start] + cur_blk + lines[thm.end :], dropped_lines


def cleanup_comments_and_blanks(text: str) -> str:
    """Pass 4a: Remove `--` line comments (keep `/--` docstrings) and collapse blank lines."""
    out: List[str] = []
    prev_blank = False
    for line in text.splitlines(keepends=True):
        s = line.strip()
        if s.startswith("--"):
            continue
        if not s:
            if not prev_blank:
                out.append("\n")
            prev_blank = True
            continue
        prev_blank = False
        out.append(line)
    return "".join(out).rstrip() + "\n"


def prune_unused_imports(
    lines: List[str],
    lean_exe: str,
    lean_env: Dict[str, str],
    tmp_file: Path,
) -> Tuple[List[str], List[str]]:
    """Pass 4b: Prune unused `import` lines (after .sbih proof-body invariance is verified)."""
    pruned: List[str] = []
    cur = list(lines)
    import_indices = [
        i for i, ln in enumerate(cur)
        if re.match(r"^(?:public\s+|private\s+|meta\s+)*import\s+", ln.strip())
    ]
    for orig_idx in reversed(import_indices):
        imp_line = cur[orig_idx].strip()
        trial = cur[:orig_idx] + cur[orig_idx + 1 :]
        tmp_file.write_text("".join(trial), encoding="utf-8")
        ok, _, _ = compile_lean(lean_exe, lean_env, tmp_file, timeout_s=35.0)
        if ok:
            pruned.append(imp_line)
            cur = trial
    pruned.reverse()
    return cur, pruned


def count_metrics(text: str) -> dict:
    lines = text.splitlines()
    non_blank = sum(1 for ln in lines if ln.strip())
    code_lines = sum(1 for ln in lines if ln.strip() and not ln.strip().startswith("--"))
    return {
        "lines": len(lines),
        "non_blank_lines": non_blank,
        "code_lines": code_lines,
        "bytes": len(text.encode("utf-8")),
    }


def minimize_module(
    src_path: Path,
    out_path: Path,
    sbir_cas: Path,
    lean_exe: str,
    lean_env: Dict[str, str],
    tmp_dir: Path,
) -> dict:
    orig_text = src_path.read_text(encoding="utf-8", errors="replace")
    orig_metrics = count_metrics(orig_text)
    orig_sbih = hash_sbih(sbir_cas, src_path)
    target_sbih = orig_sbih["sbih_hash"]

    orig_ok, orig_ms, orig_err = compile_lean(lean_exe, lean_env, src_path, timeout_s=45.0)
    if not orig_ok:
        raise RuntimeError(f"Original module failed to compile: {src_path}\n{orig_err}")

    premises_map, _, _ = extract_premises_and_axioms(lean_exe, lean_env, src_path, tmp_dir)

    tmp_file = tmp_dir / f"work_{src_path.name}"
    cur_lines = orig_text.splitlines(keepends=True)

    # Pareto order: sort theorems by descending line count
    initial_thms = parse_theorems(cur_lines)
    thm_order = sorted([t.name for t in initial_thms], key=lambda nm: -next(t.line_count for t in initial_thms if t.name == nm))
    local_names = set(thm_order)

    collapsed_tactics: Dict[str, str] = {}
    binding_edits_total = 0
    dead_lines_total = 0

    for thm_name in thm_order:
        # Re-parse spans after each edit because line numbers shift
        spans = [t for t in parse_theorems(cur_lines) if t.name == thm_name]
        if not spans:
            continue
        thm = spans[0]
        if thm.line_count <= 2:
            continue

        # Pass 3: Kernel-premise-seeded tactic collapse on Pareto fat theorems (>=10L)
        if thm.line_count >= 10:
            seeds = filter_seed_premises(premises_map.get(thm.name, []), local_names)
            cur_lines, tac = try_premise_collapse(
                cur_lines, thm, seeds, target_sbih, sbir_cas, lean_exe, lean_env, tmp_file
            )
            if tac is not None:
                collapsed_tactics[thm.name] = tac
                continue

        # Pass 2: Single-use have/let & rw/simp binding collapse (fast batched check on all theorems)
        cur_lines, b_edits = try_binding_collapse(
            cur_lines, thm, target_sbih, sbir_cas, lean_exe, lean_env, tmp_file
        )
        binding_edits_total += b_edits

        # Pass 1: Dead-step delta-debugging on Pareto fat theorems (>=10L)
        if thm.line_count >= 10:
            spans = [t for t in parse_theorems(cur_lines) if t.name == thm_name]
            if spans:
                cur_lines, d_lines = try_dead_step_delta_debug(
                    cur_lines, spans[0], target_sbih, sbir_cas, lean_exe, lean_env, tmp_file, max_probes=10
                )
                dead_lines_total += d_lines

    # Pass 4a: Comment & blank cleanup (must preserve .sbih)
    cleaned_text = cleanup_comments_and_blanks("".join(cur_lines))
    tmp_file.write_text(cleaned_text, encoding="utf-8")
    if hash_sbih(sbir_cas, tmp_file)["sbih_hash"] == target_sbih:
        ok_clean, _, _ = compile_lean(lean_exe, lean_env, tmp_file, timeout_s=45.0)
        if ok_clean and not has_forbidden(cleaned_text):
            cur_lines = cleaned_text.splitlines(keepends=True)

    # Verify .sbih invariance BEFORE import pruning
    pre_import_text = "".join(cur_lines)
    tmp_file.write_text(pre_import_text, encoding="utf-8")
    pre_import_sbih = hash_sbih(sbir_cas, tmp_file)["sbih_hash"]
    sbih_preserved_proof_edits = (pre_import_sbih == target_sbih)
    if not sbih_preserved_proof_edits:
        raise RuntimeError(f".sbih hash drifted during proof edits for {src_path}")

    # Pass 4b: Unused import pruning (tracked separately)
    cur_lines, pruned_imports = prune_unused_imports(cur_lines, lean_exe, lean_env, tmp_file)

    final_text = "".join(cur_lines)
    out_path.write_text(final_text, encoding="utf-8")
    final_metrics = count_metrics(final_text)
    final_sbih = hash_sbih(sbir_cas, out_path)
    final_ok, final_ms, final_err = compile_lean(lean_exe, lean_env, out_path, timeout_s=45.0)
    if not final_ok:
        raise RuntimeError(f"Final shrunk module failed to compile: {out_path}\n{final_err}")
    if has_forbidden(final_text):
        raise RuntimeError(f"Final shrunk module contains forbidden token: {out_path}")

    _, final_axioms_map, probe_ok = extract_premises_and_axioms(lean_exe, lean_env, out_path, tmp_dir)
    all_axioms = sorted({ax for axs in final_axioms_map.values() for ax in axs})
    axioms_clean = probe_ok and set(all_axioms).issubset(ALLOWED_AXIOMS)

    return {
        "module": src_path.name,
        "source_path": str(src_path),
        "output_path": str(out_path),
        "orig_sbih": target_sbih,
        "pre_import_sbih": pre_import_sbih,
        "final_sbih": final_sbih["sbih_hash"],
        "sbih_preserved_proof_edits": sbih_preserved_proof_edits,
        "sbih_preserved_final": final_sbih["sbih_hash"] == target_sbih,
        "orig": orig_metrics,
        "final": final_metrics,
        "delta": {
            "lines": final_metrics["lines"] - orig_metrics["lines"],
            "non_blank_lines": final_metrics["non_blank_lines"] - orig_metrics["non_blank_lines"],
            "code_lines": final_metrics["code_lines"] - orig_metrics["code_lines"],
            "bytes": final_metrics["bytes"] - orig_metrics["bytes"],
        },
        "orig_compile_ms": round(orig_ms, 2),
        "final_compile_ms": round(final_ms, 2),
        "theorems_total": len(initial_thms),
        "theorems_collapsed": len(collapsed_tactics),
        "collapsed_tactics": collapsed_tactics,
        "binding_edits": binding_edits_total,
        "dead_lines_dropped": dead_lines_total,
        "pruned_imports": pruned_imports,
        "axioms": all_axioms,
        "axioms_clean": axioms_clean,
        "compile_exit_zero": final_ok,
    }


def discover_candidates(
    src_root: Path,
    lean_exe: str,
    lean_env: Dict[str, str],
    min_lines: int,
    max_lines: int,
    max_compile_s: float,
    limit: int,
) -> List[dict]:
    """Scan built RH modules (with .olean) in [min_lines, max_lines], sort by size descending, benchmark compile time."""
    olean_root = src_root.parent / ".lake" / "build" / "lib" / "lean"
    candidates: List[Tuple[int, int, Path]] = []
    for dp, _, fn in os.walk(olean_root):
        for f in fn:
            if not f.endswith(".olean"):
                continue
            rel = os.path.relpath(os.path.join(dp, f), olean_root)[:-6] + ".lean"
            p = src_root / rel
            if not p.exists():
                continue
            text = p.read_text(encoding="utf-8", errors="replace")
            lines = text.splitlines(keepends=True)
            lc = len(lines)
            if min_lines <= lc <= max_lines:
                thms = parse_theorems(lines)
                if thms:
                    candidates.append((lc, len(thms), p))
    candidates.sort(key=lambda x: (-x[0], -x[1]))

    selected: List[dict] = []
    # Scan candidates largest-first until `limit` fast-compiling ones (< max_compile_s) are found
    for lc, n_thms, p in candidates:
        ok, ms, _ = compile_lean(lean_exe, lean_env, p, timeout_s=max_compile_s)
        if ok and ms < max_compile_s * 1000.0:
            selected.append({"lines": lc, "theorems": n_thms, "compile_ms": round(ms, 2), "path": str(p)})
            print(f"  [OK] {lc}L ({n_thms} thms) {ms:.0f}ms {p}", flush=True)
            if len(selected) >= limit:
                break
    return selected


def main() -> int:
    ap = argparse.ArgumentParser(description="Pareto Top-N .sbih Early-Cutoff Proof Minimizer")
    ap.add_argument("--community-rh", type=Path, default=DEFAULT_COMMUNITY_RH)
    ap.add_argument("--sbir-cas", type=Path, default=DEFAULT_SBIR_CAS)
    ap.add_argument("--out-dir", type=Path, default=DEFAULT_PILOT_DIR)
    ap.add_argument("--discover", action="store_true", help="Discover fat fast-compiling RH modules")
    ap.add_argument("--min-lines", type=int, default=120)
    ap.add_argument("--max-lines", type=int, default=450)
    ap.add_argument("--max-compile-s", type=float, default=15.0)
    ap.add_argument("--limit", type=int, default=10)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--from-discovered", type=Path, default=None, help="Load target files from discovered_candidates.json")
    ap.add_argument("--files", nargs="*", type=Path, default=[])
    args = ap.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    lean_exe, lean_env = resolve_lean_env(args.community_rh)

    target_files: List[Path] = list(args.files)
    if args.from_discovered:
        found = json.loads(args.from_discovered.read_text(encoding="utf-8"))
        target_files = [Path(item["path"]) for item in found]
    elif args.discover or not target_files:
        found = discover_candidates(
            args.community_rh / "src",
            lean_exe,
            lean_env,
            args.min_lines,
            args.max_lines,
            args.max_compile_s,
            args.limit,
        )
        (args.out_dir / "discovered_candidates.json").write_text(json.dumps(found, indent=2), encoding="utf-8")
        if args.discover and not args.files:
            return 0
        target_files = [Path(item["path"]) for item in found]

    def run_one(idx: int, src: Path) -> Tuple[int, dict]:
        out_file = args.out_dir / src.name
        print(f"[{idx}/{len(target_files)}] Minimizing {src.name} ...", flush=True)
        with tempfile.TemporaryDirectory() as td:
            res = minimize_module(src, out_file, args.sbir_cas, lean_exe, lean_env, Path(td))
        print(
            f"  [{src.name}] {res['orig']['lines']}L -> {res['final']['lines']}L "
            f"({res['delta']['lines']}L), collapsed={res['theorems_collapsed']}/{res['theorems_total']}, "
            f"sbih_proof_ok={res['sbih_preserved_proof_edits']}, axioms_clean={res['axioms_clean']}",
            flush=True,
        )
        return idx, res

    indexed_results: List[Tuple[int, dict]] = []
    with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        futs = [pool.submit(run_one, idx, src) for idx, src in enumerate(target_files, 1)]
        for fut in as_completed(futs):
            indexed_results.append(fut.result())
    indexed_results.sort(key=lambda x: x[0])
    results = [r for _, r in indexed_results]

    agg = {
        "modules_count": len(results),
        "orig_lines": sum(r["orig"]["lines"] for r in results),
        "final_lines": sum(r["final"]["lines"] for r in results),
        "orig_non_blank_lines": sum(r["orig"]["non_blank_lines"] for r in results),
        "final_non_blank_lines": sum(r["final"]["non_blank_lines"] for r in results),
        "orig_code_lines": sum(r["orig"]["code_lines"] for r in results),
        "final_code_lines": sum(r["final"]["code_lines"] for r in results),
        "orig_bytes": sum(r["orig"]["bytes"] for r in results),
        "final_bytes": sum(r["final"]["bytes"] for r in results),
        "orig_compile_ms": round(sum(r["orig_compile_ms"] for r in results), 2),
        "final_compile_ms": round(sum(r["final_compile_ms"] for r in results), 2),
        "theorems_total": sum(r["theorems_total"] for r in results),
        "theorems_collapsed": sum(r["theorems_collapsed"] for r in results),
        "binding_edits": sum(r["binding_edits"] for r in results),
        "dead_lines_dropped": sum(r["dead_lines_dropped"] for r in results),
        "pruned_imports_total": sum(len(r["pruned_imports"]) for r in results),
        "sbih_proof_edits_preserved_count": sum(1 for r in results if r["sbih_preserved_proof_edits"]),
        "all_compile_exit_zero": all(r["compile_exit_zero"] for r in results),
        "all_axioms_clean": all(r["axioms_clean"] for r in results),
    }
    report = {"aggregate": agg, "modules": results}
    report_path = args.out_dir / "pareto_pilot_report.json"
    report_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps(agg, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
