#!/usr/bin/env python3
"""Sub-Goal (`have`-Block & Tactic-Tail) Proof Compressor for Lean 4.

Pure Python 3 stdlib only, 0 TCB LoC.
Strictly gated by:
  1. Bit-identical `.sbih` hash (`sbir-cas.exe hash-sbih`) on all proof-body edits
     (Passes 1, 2, 3, and 4a), ensuring 0 downstream rebuilds.
  2. Stock Lean `v4.37.0-rc1` compilation (`exit=0`), 0 `sorry`/`admit`/`native_decide`,
     and `Lean.collectAxioms` strictly subset of `{propext, Classical.choice, Quot.sound}`.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable, Dict, List, Optional, Set, Tuple

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

DEFAULT_COMMUNITY_RH = Path(os.environ.get("COMMUNITY_RH_DIR", "../community-rh"))
DEFAULT_SBIR_CAS = Path(r"<REPO_ROOT>\tools\sbir-cas\target\release\sbir-cas.exe")
DEFAULT_PILOT_DIR = Path(r"<REPO_ROOT>\spine_bench\pareto_pilot")
DEFAULT_OUT_DIR = Path(r"<REPO_ROOT>\spine_bench\subgoal_bench")

THEORY_DIRS = [
    "AbelianVarietyTheory",
    "AutomorphicArithmetic",
    "AutomorphicSpectrum",
    "DiscreteGroups",
    "EtaleCohomology",
    "ResolutionOfSingularities",
    "WeilBound",
]

PASS1_TACTICS = [
    "grind",
    "simp_all",
    "simpa",
    "aesop",
    "linarith",
    "nlinarith",
    "ring",
    "positivity",
    "norm_num",
    "omega",
    "field_simp; ring",
    "fun_prop",
]

PASS2_TACTICS = [
    "grind",
    "simp_all",
    "aesop",
    "linarith",
    "ring",
    "positivity",
    "norm_num",
    "omega",
]

THM_RE = re.compile(
    r"^(\s*)(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_.'\u0080-\uffff]*)"
)
DECL_RE = re.compile(
    r"^(\s*)(?:@\[|/--|/-!|(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque|macro|syntax|elab|attribute|section|end|namespace|open|variable|universe|import|set_option|#))(?:\s|$|\[)"
)
FORBIDDEN_RE = re.compile(r"\b(?:sorry|admit|native_decide)\b")
IMPORT_RE = re.compile(r"^(?:public\s+|private\s+|meta\s+)*import\s+")
HAVE_HEADER_RE = re.compile(
    r"^(\s*)(?:have|let)\s+(?:([A-Za-z_][A-Za-z0-9_']*)\s*)?(?::\s*.*?)?:=\s*by\s*$"
)
BULLET_RE = re.compile(r"^(\s*)·\s*(.*)$")


@dataclass
class TheoremSpan:
    name: str
    kind: str
    start: int  # 0-based inclusive
    end: int    # 0-based exclusive
    indent: int

    @property
    def line_count(self) -> int:
        return self.end - self.start


@dataclass
class EditOp:
    start: int
    end: int
    replacement: List[str]
    tag: str = ""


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


def compile_lean(
    lean_exe: str, lean_env: Dict[str, str], lean_file: Path, timeout_s: float = 30.0
) -> Tuple[bool, float, str]:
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


def verify_axioms(
    lean_exe: str, lean_env: Dict[str, str], lean_file: Path, tmp_dir: Path
) -> Tuple[bool, Dict[str, List[str]], List[str]]:
    """Run Lean.collectAxioms on all theorems in `lean_file`."""
    raw = lean_file.read_text(encoding="utf-8", errors="replace")
    lines = raw.splitlines(keepends=True)
    is_module = any(ln.strip() == "module" for ln in lines[:25])
    insert_idx = 0
    for idx, ln in enumerate(lines):
        s = ln.strip()
        if s == "module":
            insert_idx = max(insert_idx, idx + 1)
        elif IMPORT_RE.match(s):
            insert_idx = idx + 1
    has_import_lean = any(
        re.match(r"^(?:public\s+|private\s+|meta\s+)*import\s+Lean\b", ln.strip())
        for ln in lines[: insert_idx + 2]
    )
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
    | .thmInfo _ =>
      let axsArr ← liftCoreM (Lean.collectAxioms n)
      let axs := axsArr.toList.map (·.toString)
      IO.println s!"PROBE_AX|{n}|{String.intercalate "," axs}"
    | _ => pure ()
"""
    probe_file = tmp_dir / f"axprobe_{os.getpid()}_{lean_file.name}"
    probe_file.write_text("".join(probe_lines) + "\n" + probe_footer, encoding="utf-8")
    ok, _, out = compile_lean(lean_exe, lean_env, probe_file, timeout_s=45.0)
    axioms: Dict[str, List[str]] = {}
    bad: List[str] = []
    for line in out.splitlines():
        if line.startswith("PROBE_AX|"):
            parts = line.split("|", 2)
            if len(parts) == 3:
                full_name, axs_s = parts[1], parts[2]
                axs_list = [a for a in axs_s.split(",") if a]
                axioms[full_name] = axs_list
                disallowed = [a for a in axs_list if a not in ALLOWED_AXIOMS]
                if disallowed:
                    bad.append(f"{full_name}: {disallowed}")
    return ok and not bad, axioms, bad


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


def gate_candidate(
    candidate_text: str,
    target_sbih: str,
    sbir_cas: Path,
    lean_exe: str,
    lean_env: Dict[str, str],
    tmp_file: Path,
    timeout_s: float = 25.0,
) -> bool:
    if has_forbidden(candidate_text):
        return False
    tmp_file.write_text(candidate_text, encoding="utf-8")
    h = hash_sbih(sbir_cas, tmp_file)
    if h["sbih_hash"] != target_sbih:
        return False
    ok, _, _ = compile_lean(lean_exe, lean_env, tmp_file, timeout_s=timeout_s)
    return ok


def gate_compile_only(
    candidate_text: str,
    lean_exe: str,
    lean_env: Dict[str, str],
    tmp_file: Path,
    timeout_s: float = 25.0,
) -> bool:
    if has_forbidden(candidate_text):
        return False
    tmp_file.write_text(candidate_text, encoding="utf-8")
    ok, _, _ = compile_lean(lean_exe, lean_env, tmp_file, timeout_s=timeout_s)
    return ok


def apply_edit_subset(base_lines: List[str], edits: List[EditOp], indices: Set[int]) -> List[str]:
    if not indices:
        return list(base_lines)
    out: List[str] = []
    pos = 0
    for idx in sorted(indices):
        op = edits[idx]
        out.extend(base_lines[pos : op.start])
        out.extend(op.replacement)
        pos = op.end
    out.extend(base_lines[pos:])
    return out


def bisect_apply(
    base_lines: List[str],
    edits: List[EditOp],
    validator: Callable[[str], bool],
    stats: Optional[Dict[str, int]] = None,
) -> Tuple[List[str], Set[int]]:
    """Optimistic batching + binary-bisect fallback for non-overlapping edits."""
    if not edits:
        return list(base_lines), set()

    def check(idx_set: Set[int]) -> bool:
        if stats is not None:
            stats["lean_calls"] = stats.get("lean_calls", 0) + 1
        cand = "".join(apply_edit_subset(base_lines, edits, idx_set))
        return validator(cand)

    def solve(cand_indices: List[int], fixed: Set[int]) -> Set[int]:
        if not cand_indices:
            return set()
        trial = fixed | set(cand_indices)
        if check(trial):
            return set(cand_indices)
        if len(cand_indices) == 1:
            return set()
        mid = len(cand_indices) // 2
        acc_left = solve(cand_indices[:mid], fixed)
        acc_right = solve(cand_indices[mid:], fixed | acc_left)
        return acc_left | acc_right

    accepted = solve(list(range(len(edits))), set())
    return apply_edit_subset(base_lines, edits, accepted), accepted


def find_have_blocks(lines: List[str]) -> List[Tuple[int, int, str]]:
    """Find non-overlapping multi-line `have/let ... := by` blocks (2-35 body lines) inside theorems."""
    blocks: List[Tuple[int, int, str]] = []
    thms = parse_theorems(lines)
    for thm in thms:
        thm_lines = lines[thm.start : thm.end]
        by_loc = find_by_offset(thm_lines)
        if by_loc is None:
            continue
        i = thm.start + by_loc[0] + 1
        while i < thm.end:
            line = lines[i]
            m = HAVE_HEADER_RE.match(line)
            if m:
                ind = len(m.group(1))
                j = i + 1
                while j < thm.end:
                    lj = lines[j]
                    sj = lj.strip()
                    if not sj or sj.startswith("--"):
                        j += 1
                        continue
                    nind = len(lj) - len(lj.lstrip())
                    if nind > ind:
                        j += 1
                    else:
                        break
                span_end = j
                while span_end > i + 1 and not lines[span_end - 1].strip():
                    span_end -= 1
                body_len = span_end - (i + 1)
                if 2 <= body_len <= 35:
                    blocks.append((i, span_end, line.rstrip()))
                    i = span_end
                    continue
            i += 1
    return blocks


def find_bullet_branches(lines: List[str]) -> List[Tuple[int, int, int]]:
    """Find non-overlapping multi-line `·` branches (>= 3 lines) inside theorems."""
    branches: List[Tuple[int, int, int]] = []
    thms = parse_theorems(lines)
    for thm in thms:
        thm_lines = lines[thm.start : thm.end]
        by_loc = find_by_offset(thm_lines)
        if by_loc is None:
            continue
        i = thm.start + by_loc[0] + 1
        while i < thm.end:
            line = lines[i]
            m = BULLET_RE.match(line)
            if m:
                ind = len(m.group(1))
                j = i + 1
                while j < thm.end:
                    lj = lines[j]
                    sj = lj.strip()
                    if not sj or sj.startswith("--"):
                        j += 1
                        continue
                    nind = len(lj) - len(lj.lstrip())
                    if nind > ind:
                        j += 1
                    else:
                        break
                span_end = j
                while span_end > i + 1 and not lines[span_end - 1].strip():
                    span_end -= 1
                if span_end - i >= 3:
                    branches.append((i, span_end, ind))
                    i = span_end
                    continue
            i += 1
    return branches


def find_tactic_tails(lines: List[str]) -> List[Tuple[int, int, int]]:
    """Find the longest 3..8-line tail at main body indentation for each theorem."""
    tails: List[Tuple[int, int, int]] = []
    thms = parse_theorems(lines)
    for thm in thms:
        thm_lines = lines[thm.start : thm.end]
        by_loc = find_by_offset(thm_lines)
        if by_loc is None:
            continue
        body_start = thm.start + by_loc[0] + 1
        if thm.end - body_start < 4:
            continue
        # Determine main body indentation from first non-empty tactic line
        body_ind: Optional[int] = None
        for k in range(body_start, thm.end):
            s = lines[k].strip()
            if s and not s.startswith("--"):
                body_ind = len(lines[k]) - len(lines[k].lstrip())
                break
        if body_ind is None:
            continue
        # Find earliest line at body_ind within last 3..8 lines
        best_start: Optional[int] = None
        for k in range(max(body_start, thm.end - 8), thm.end - 2):
            s = lines[k].strip()
            if not s or s.startswith("--"):
                continue
            ind = len(lines[k]) - len(lines[k].lstrip())
            if ind == body_ind and not s.startswith("·"):
                best_start = k
                break
        if best_start is not None and thm.end - best_start >= 3:
            tails.append((best_start, thm.end, body_ind))
    return tails


def build_first_oracle(tactics: List[str]) -> str:
    clauses = " | ".join(f"({t}; done)" for t in tactics)
    return f"first | {clauses}"


def run_pass1_have_collapse(
    cur_lines: List[str],
    validator: Callable[[str], bool],
    stats: Dict[str, int],
) -> Tuple[List[str], int, Dict[str, int]]:
    """Pass 1: Collapse multi-line `have`/`let ... := by` blocks."""
    collapsed_count = 0
    tac_counts: Dict[str, int] = {}

    blocks = find_have_blocks(cur_lines)
    if not blocks:
        return cur_lines, 0, tac_counts

    # Fast oracle pre-filter: find which have-blocks are collapsible by ANY Pass 1 tactic
    oracle = build_first_oracle(PASS1_TACTICS)
    oracle_edits = [
        EditOp(start=a, end=b, replacement=[f"{hdr} {oracle}\n"], tag="oracle")
        for (a, b, hdr) in blocks
    ]
    _, collapsible_idx = bisect_apply(cur_lines, oracle_edits, validator, stats)
    if not collapsible_idx:
        return cur_lines, 0, tac_counts

    remaining = [blocks[i] for i in sorted(collapsible_idx)]
    # Now replace each collapsible block with the cleanest single tactic
    for tac in PASS1_TACTICS:
        if not remaining:
            break
        edits = [
            EditOp(start=a, end=b, replacement=[f"{hdr} {tac}\n"], tag=tac)
            for (a, b, hdr) in remaining
        ]
        next_lines, acc = bisect_apply(cur_lines, edits, validator, stats)
        if acc:
            cur_lines = next_lines
            collapsed_count += len(acc)
            tac_counts[tac] = tac_counts.get(tac, 0) + len(acc)
            # Re-locate remaining uncollapsed blocks by header+content? Simpler: re-find
            # only those not yet collapsed; since `remaining` had indices in `cur_lines` before
            # this edit, we re-scan and filter out 1-line have's automatically!
            remaining = [b for b in find_have_blocks(cur_lines) if any(b[2] == remaining[i][2] for i in range(len(remaining)) if i not in acc)]
    return cur_lines, collapsed_count, tac_counts


def run_pass2_branch_and_tail_collapse(
    cur_lines: List[str],
    validator: Callable[[str], bool],
    stats: Dict[str, int],
) -> Tuple[List[str], int, int, Dict[str, int]]:
    """Pass 2: Collapse multi-line `·` branches (>=3L) and 3..8L tactic tails."""
    branch_count = 0
    tail_count = 0
    tac_counts: Dict[str, int] = {}
    oracle = build_first_oracle(PASS2_TACTICS)

    # 2a: Bullet branches
    branches = find_bullet_branches(cur_lines)
    if branches:
        oracle_edits = [
            EditOp(start=a, end=b, replacement=[" " * ind + f"· {oracle}\n"], tag="oracle")
            for (a, b, ind) in branches
        ]
        _, collapsible_idx = bisect_apply(cur_lines, oracle_edits, validator, stats)
        if collapsible_idx:
            rem_branches = [branches[i] for i in sorted(collapsible_idx)]
            for tac in PASS2_TACTICS:
                if not rem_branches:
                    break
                edits = [
                    EditOp(start=a, end=b, replacement=[" " * ind + f"· {tac}\n"], tag=tac)
                    for (a, b, ind) in rem_branches
                ]
                # Map (start, end) to track uncollapsed
                next_lines, acc = bisect_apply(cur_lines, edits, validator, stats)
                if acc:
                    cur_lines = next_lines
                    branch_count += len(acc)
                    tac_counts[tac] = tac_counts.get(tac, 0) + len(acc)
                    # Re-scan branches; any collapsed branch is now 1 line so excluded by find_bullet_branches
                    rem_branches = find_bullet_branches(cur_lines)
                    if not rem_branches:
                        break
                    # Filter to only those still collapsible
                    o2 = [EditOp(a, b, [" " * ind + f"· {oracle}\n"]) for (a, b, ind) in rem_branches]
                    _, c2 = bisect_apply(cur_lines, o2, validator, stats)
                    rem_branches = [rem_branches[i] for i in sorted(c2)]

    # 2b: Tactic tails (3..8 lines)
    tails = find_tactic_tails(cur_lines)
    if tails:
        oracle_edits = [
            EditOp(start=a, end=b, replacement=[" " * ind + f"{oracle}\n"], tag="oracle")
            for (a, b, ind) in tails
        ]
        _, collapsible_idx = bisect_apply(cur_lines, oracle_edits, validator, stats)
        if collapsible_idx:
            rem_tails = [tails[i] for i in sorted(collapsible_idx)]
            for tac in PASS2_TACTICS:
                if not rem_tails:
                    break
                edits = [
                    EditOp(start=a, end=b, replacement=[" " * ind + f"{tac}\n"], tag=tac)
                    for (a, b, ind) in rem_tails
                ]
                next_lines, acc = bisect_apply(cur_lines, edits, validator, stats)
                if acc:
                    cur_lines = next_lines
                    tail_count += len(acc)
                    tac_counts[tac] = tac_counts.get(tac, 0) + len(acc)
                    if len(acc) == len(rem_tails):
                        break
                    rem_tails = find_tactic_tails(cur_lines)
                    o2 = [EditOp(a, b, [" " * ind + f"{oracle}\n"]) for (a, b, ind) in rem_tails]
                    _, c2 = bisect_apply(cur_lines, o2, validator, stats)
                    rem_tails = [rem_tails[i] for i in sorted(c2)]

    return cur_lines, branch_count, tail_count, tac_counts


def run_pass3_dead_and_fusion(
    cur_lines: List[str],
    validator: Callable[[str], bool],
    stats: Dict[str, int],
) -> Tuple[List[str], int, int]:
    """Pass 3: Safe fusion (`have h := e; exact h`, `rw [a]; rw [b]`) + dead step elimination."""
    fusion_edits_count = 0
    dead_lines_removed = 0

    # 3a: Safe fusion
    thms = parse_theorems(cur_lines)
    fusion_ops: List[EditOp] = []
    for thm in thms:
        thm_lines = cur_lines[thm.start : thm.end]
        by_loc = find_by_offset(thm_lines)
        if by_loc is None:
            continue
        i = thm.start + by_loc[0] + 1
        while i + 1 < thm.end:
            l1, l2 = cur_lines[i], cur_lines[i + 1]
            s1, s2 = l1.strip(), l2.strip()
            ind1 = len(l1) - len(l1.lstrip())
            ind2 = len(l2) - len(l2.lstrip())
            if ind1 == ind2:
                m_have = re.match(r"^(?:have|let)\s+([A-Za-z_][A-Za-z0-9_']*)\s*(?::[^:=]+)?\s*:=\s*(.+)$", s1)
                if m_have and not s1.endswith("by"):
                    var_name, expr = m_have.group(1), m_have.group(2).strip()
                    if re.match(rf"^exact\s+{re.escape(var_name)}$", s2):
                        fusion_ops.append(EditOp(i, i + 2, [" " * ind1 + f"exact {expr}\n"], "have-exact"))
                        i += 2
                        continue
                m_rw1 = re.match(r"^rw\s+\[(.+)\]$", s1)
                m_rw2 = re.match(r"^rw\s+\[(.+)\]$", s2)
                if m_rw1 and m_rw2:
                    fusion_ops.append(EditOp(i, i + 2, [" " * ind1 + f"rw [{m_rw1.group(1)}, {m_rw2.group(1)}]\n"], "rw-fuse"))
                    i += 2
                    continue
                m_simp = re.match(r"^simp(\s+only)?(\s+\[[^\]]*\])?$", s1)
                m_ex = re.match(r"^exact\s+(.+)$", s2)
                if m_simp and m_ex:
                    only_p = m_simp.group(1) or ""
                    args_p = m_simp.group(2) or ""
                    fusion_ops.append(EditOp(i, i + 2, [" " * ind1 + f"simpa{only_p}{args_p} using {m_ex.group(1)}\n"], "simp-exact"))
                    i += 2
                    continue
            i += 1
    if fusion_ops:
        cur_lines, acc = bisect_apply(cur_lines, fusion_ops, validator, stats)
        fusion_edits_count = len(acc)

    # 3b: Dead step elimination (split unused have/let bindings from show/change/dsimp)
    thms = parse_theorems(cur_lines)
    unused_bind_ops: List[EditOp] = []
    other_dead_ops: List[EditOp] = []
    for thm in thms:
        thm_lines = cur_lines[thm.start : thm.end]
        by_loc = find_by_offset(thm_lines)
        if by_loc is None:
            continue
        i = thm.start + by_loc[0] + 1
        while i < thm.end:
            line = cur_lines[i]
            s = line.strip()
            ind = len(line) - len(line.lstrip())
            if not s or s.startswith("--"):
                i += 1
                continue
            span_end = i + 1
            while span_end < thm.end:
                nxt = cur_lines[span_end]
                ns = nxt.strip()
                if not ns:
                    span_end += 1
                    continue
                nind = len(nxt) - len(nxt.lstrip())
                if nind > ind:
                    span_end += 1
                else:
                    break
            while span_end > i + 1 and not cur_lines[span_end - 1].strip():
                span_end -= 1

            m_bind = re.match(r"^(?:have|let)\s+([A-Za-z_][A-Za-z0-9_']*)\b", s)
            if m_bind and span_end < thm.end:
                ident = m_bind.group(1)
                rest_text = "".join(cur_lines[span_end : thm.end])
                if not re.search(rf"\b{re.escape(ident)}\b", rest_text):
                    unused_bind_ops.append(EditOp(i, span_end, [], "dead_bind"))
                    i = span_end
                    continue
            elif re.match(r"^(?:show|change|clear|dsimp|ring_nf|push_neg)\b", s) and span_end < thm.end:
                other_dead_ops.append(EditOp(i, span_end, [], "dead_tac"))
                i = span_end
                continue
            i += 1

    if unused_bind_ops:
        cur_lines, acc = bisect_apply(cur_lines, unused_bind_ops, validator, stats)
        dead_lines_removed += sum(unused_bind_ops[k].end - unused_bind_ops[k].start for k in acc)
    if other_dead_ops:
        # Re-parse only if unused_bind_ops shifted lines
        if unused_bind_ops:
            thms = parse_theorems(cur_lines)
            other_dead_ops = []
            for thm in thms:
                thm_lines = cur_lines[thm.start : thm.end]
                by_loc = find_by_offset(thm_lines)
                if by_loc is None:
                    continue
                i = thm.start + by_loc[0] + 1
                while i < thm.end:
                    line = cur_lines[i]
                    s = line.strip()
                    ind = len(line) - len(line.lstrip())
                    if re.match(r"^(?:show|change|clear|dsimp|ring_nf|push_neg)\b", s):
                        span_end = i + 1
                        while span_end < thm.end:
                            nxt = cur_lines[span_end]
                            if not nxt.strip() or (len(nxt) - len(nxt.lstrip())) > ind:
                                span_end += 1
                            else:
                                break
                        while span_end > i + 1 and not cur_lines[span_end - 1].strip():
                            span_end -= 1
                        if span_end < thm.end:
                            other_dead_ops.append(EditOp(i, span_end, [], "dead_tac"))
                            i = span_end
                            continue
                    i += 1
        if other_dead_ops:
            cur_lines, acc = bisect_apply(cur_lines, other_dead_ops, validator, stats)
            dead_lines_removed += sum(other_dead_ops[k].end - other_dead_ops[k].start for k in acc)

    return cur_lines, fusion_edits_count, dead_lines_removed


def cleanup_comments_and_blanks(text: str) -> str:
    """Pass 4a: Remove `--` line comments (preserve `/--` and `/-!`) and collapse blank lines."""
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


def prune_unused_imports_bisect(
    cur_lines: List[str],
    lean_exe: str,
    lean_env: Dict[str, str],
    tmp_file: Path,
    stats: Dict[str, int],
) -> Tuple[List[str], List[str]]:
    """Pass 4b: Binary-bisect prune unused `import`/`public import` lines."""
    import_ops: List[EditOp] = []
    for i, ln in enumerate(cur_lines):
        s = ln.strip()
        if IMPORT_RE.match(s):
            import_ops.append(EditOp(i, i + 1, [], s))
    if not import_ops:
        return cur_lines, []

    def val_compile(cand: str) -> bool:
        return gate_compile_only(cand, lean_exe, lean_env, tmp_file, timeout_s=30.0)

    new_lines, acc = bisect_apply(cur_lines, import_ops, val_compile, stats)
    pruned = [import_ops[i].tag for i in sorted(acc)]
    return new_lines, pruned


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


def compress_module(
    src_path: Path,
    out_path: Path,
    theory: str,
    sbir_cas: Path,
    lean_exe: str,
    lean_env: Dict[str, str],
    tmp_dir: Path,
) -> dict:
    orig_text = src_path.read_text(encoding="utf-8", errors="replace")
    orig_metrics = count_metrics(orig_text)
    orig_sbih = hash_sbih(sbir_cas, src_path)
    target_sbih = orig_sbih["sbih_hash"]

    orig_ok, orig_ms, orig_err = compile_lean(lean_exe, lean_env, src_path, timeout_s=30.0)
    if not orig_ok:
        raise RuntimeError(f"Original module failed to compile: {src_path}\n{orig_err}")

    tmp_file = tmp_dir / f"work_{os.getpid()}_{src_path.name}"
    cur_lines = orig_text.splitlines(keepends=True)
    stats: Dict[str, int] = {"lean_calls": 0}

    def sbih_validator(cand: str) -> bool:
        return gate_candidate(cand, target_sbih, sbir_cas, lean_exe, lean_env, tmp_file)

    # Pass 1: Internal `have` sub-block collapsing
    cur_lines, have_collapsed, have_tacs = run_pass1_have_collapse(cur_lines, sbih_validator, stats)

    # Pass 2: Bullet `·` branch & tactic-tail collapsing
    cur_lines, branches_collapsed, tails_collapsed, pass2_tacs = run_pass2_branch_and_tail_collapse(
        cur_lines, sbih_validator, stats
    )

    # Pass 3: Safe fusion + dead step elimination
    cur_lines, fusion_edits, dead_lines_removed = run_pass3_dead_and_fusion(cur_lines, sbih_validator, stats)

    # Pass 4a: Comment/blank cleanup (must preserve .sbih)
    cleaned_text = cleanup_comments_and_blanks("".join(cur_lines))
    if sbih_validator(cleaned_text):
        cur_lines = cleaned_text.splitlines(keepends=True)

    # Verify .sbih invariance before Pass 4b
    tmp_file.write_text("".join(cur_lines), encoding="utf-8")
    pre_import_sbih = hash_sbih(sbir_cas, tmp_file)["sbih_hash"]
    sbih_preserved = pre_import_sbih == target_sbih
    if not sbih_preserved:
        raise RuntimeError(f".sbih mismatch after proof-body passes on {src_path.name}")

    # Pass 4b: Binary-bisect unused import pruning
    cur_lines, pruned_imports = prune_unused_imports_bisect(cur_lines, lean_exe, lean_env, tmp_file, stats)

    final_text = "".join(cur_lines)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(final_text, encoding="utf-8")

    # Strict final verification gate
    final_ok, final_ms, final_err = compile_lean(lean_exe, lean_env, out_path, timeout_s=30.0)
    forbidden = has_forbidden(final_text)
    ax_ok, _, bad_axioms = verify_axioms(lean_exe, lean_env, out_path, tmp_dir)

    shrunk_metrics = count_metrics(final_text)
    line_saved = orig_metrics["lines"] - shrunk_metrics["lines"]
    code_saved = orig_metrics["code_lines"] - shrunk_metrics["code_lines"]

    return {
        "module": src_path.name,
        "theory": theory,
        "src_path": str(src_path),
        "out_path": str(out_path),
        "orig": orig_metrics,
        "shrunk": shrunk_metrics,
        "lines_saved": line_saved,
        "lines_saved_pct": round(100.0 * line_saved / max(1, orig_metrics["lines"]), 2),
        "code_lines_saved": code_saved,
        "code_lines_saved_pct": round(100.0 * code_saved / max(1, orig_metrics["code_lines"]), 2),
        "have_blocks_collapsed": have_collapsed,
        "have_tactics": have_tacs,
        "branches_collapsed": branches_collapsed,
        "tails_collapsed": tails_collapsed,
        "pass2_tactics": pass2_tacs,
        "fusion_edits": fusion_edits,
        "dead_lines_removed": dead_lines_removed,
        "imports_pruned": len(pruned_imports),
        "pruned_import_list": pruned_imports,
        "sbih_hash": target_sbih,
        "sbih_preserved": sbih_preserved,
        "final_compile_ok": final_ok and not forbidden and ax_ok,
        "forbidden_found": forbidden,
        "axioms_ok": ax_ok,
        "bad_axioms": bad_axioms,
        "orig_compile_ms": round(orig_ms, 2),
        "shrunk_compile_ms": round(final_ms, 2),
        "lean_calls": stats["lean_calls"],
        "compile_err": "" if final_ok else final_err[:300],
    }


def discover_30_modules(
    community_rh: Path,
    pilot_dir: Path,
    lean_exe: str,
    lean_env: Dict[str, str],
    target_count: int = 30,
) -> List[Tuple[str, Path, float]]:
    """Scan built `.olean`s across sub-theories, excluding pareto_pilot, pick 30 fast (<10s) modules."""
    excluded_names: Set[str] = {p.name for p in pilot_dir.glob("*.lean")}
    cand_json = pilot_dir / "discovered_candidates.json"
    if cand_json.exists():
        for entry in json.loads(cand_json.read_text(encoding="utf-8")):
            excluded_names.add(Path(entry["path"]).name)

    src_root = community_rh / "src"
    olean_root = community_rh / ".lake" / "build" / "lib" / "lean"

    by_theory: Dict[str, List[Path]] = {}
    for olean in olean_root.rglob("*.olean"):
        rel = olean.relative_to(olean_root).with_suffix(".lean")
        src = src_root / rel
        if not src.exists() or src.name in excluded_names:
            continue
        text = src.read_text(encoding="utf-8", errors="replace")
        nlines = len(text.splitlines())
        if not (80 <= nlines <= 450):
            continue
        if "theorem " not in text and "lemma " not in text:
            continue
        if "have " not in text and "· " not in text:
            continue
        theory = rel.parent.name or "root"
        by_theory.setdefault(theory, []).append(src)

    # Round-robin order across sub-theories so we get broad diversity
    ordered_cands: List[Tuple[str, Path]] = []
    theories = sorted(by_theory.keys())
    ptrs = {t: 0 for t in theories}
    while True:
        progressed = False
        for t in theories:
            if ptrs[t] < len(by_theory[t]):
                ordered_cands.append((t, by_theory[t][ptrs[t]]))
                ptrs[t] += 1
                progressed = True
        if not progressed:
            break

    # Benchmark compile time (<10s) in parallel batches (4 workers to avoid CPU contention)
    selected: List[Tuple[str, Path, float]] = []
    seen: Set[str] = set()
    batch_size = 12
    for i in range(0, len(ordered_cands), batch_size):
        if len(selected) >= target_count:
            break
        batch = ordered_cands[i : i + batch_size]
        with ThreadPoolExecutor(max_workers=4) as pool:
            futs = {pool.submit(compile_lean, lean_exe, lean_env, p, 12.0): (t, p) for t, p in batch}
            for fut in as_completed(futs):
                t, p = futs[fut]
                if p.name in seen or len(selected) >= target_count:
                    continue
                ok, ms, _ = fut.result()
                if ok and ms < 10000.0:
                    selected.append((t, p, ms))
                    seen.add(p.name)
                    print(f"  [select {len(selected):2d}/{target_count}] {t}/{p.name} ({ms:.0f} ms)", flush=True)
    return selected


def main() -> int:
    parser = argparse.ArgumentParser(description="Sub-Goal (`have`-Block & Tactic-Tail) Proof Compressor")
    parser.add_argument("--community-rh", type=Path, default=DEFAULT_COMMUNITY_RH)
    parser.add_argument("--sbir-cas", type=Path, default=DEFAULT_SBIR_CAS)
    parser.add_argument("--pilot-dir", type=Path, default=DEFAULT_PILOT_DIR)
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_DIR)
    parser.add_argument("--target-count", type=int, default=30)
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    lean_exe, lean_env = resolve_lean_env(args.community_rh)
    print(f"Lean: {lean_exe}", flush=True)

    cand_cache = args.out_dir / "selected_modules.json"
    if cand_cache.exists():
        cached = json.loads(cand_cache.read_text(encoding="utf-8"))
        if len(cached) >= args.target_count:
            selected = [(c["theory"], Path(c["path"]), c["compile_ms"]) for c in cached[: args.target_count]]
            print(f"Loaded {len(selected)} cached modules from {cand_cache}", flush=True)
        else:
            selected = discover_30_modules(args.community_rh, args.pilot_dir, lean_exe, lean_env, args.target_count)
            cand_cache.write_text(
                json.dumps([{"theory": t, "path": str(p), "compile_ms": round(ms, 2)} for t, p, ms in selected], indent=2),
                encoding="utf-8",
            )
    else:
        selected = discover_30_modules(args.community_rh, args.pilot_dir, lean_exe, lean_env, args.target_count)
        cand_cache.write_text(
            json.dumps([{"theory": t, "path": str(p), "compile_ms": round(ms, 2)} for t, p, ms in selected], indent=2),
            encoding="utf-8",
        )

    print(f"\nCompressing {len(selected)} modules with {args.workers} workers...", flush=True)
    t_all = time.perf_counter()
    results: List[dict] = []

    with tempfile.TemporaryDirectory(prefix="subgoal_bench_") as tmp_s:
        tmp_dir = Path(tmp_s)
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            futs = {}
            for theory, src_path, _ in selected:
                out_path = args.out_dir / f"{theory}__{src_path.name}"
                fut = pool.submit(
                    compress_module, src_path, out_path, theory, args.sbir_cas, lean_exe, lean_env, tmp_dir
                )
                futs[fut] = (theory, src_path.name)
            for fut in as_completed(futs):
                theory, name = futs[fut]
                try:
                    res = fut.result()
                    results.append(res)
                    print(
                        f"  [done {len(results):2d}/{len(selected)}] {theory}/{name}: "
                        f"{res['orig']['lines']}L -> {res['shrunk']['lines']}L (-{res['lines_saved_pct']}%), "
                        f"have={res['have_blocks_collapsed']}, br={res['branches_collapsed']}, "
                        f"tail={res['tails_collapsed']}, dead={res['dead_lines_removed']}, "
                        f"imp=-{res['imports_pruned']}, ok={res['final_compile_ok']}",
                        flush=True,
                    )
                except Exception as exc:
                    print(f"  [FAIL] {theory}/{name}: {exc}", flush=True)
                    results.append({"module": name, "theory": theory, "error": str(exc), "final_compile_ok": False})

    wall_s = round(time.perf_counter() - t_all, 2)
    ok_res = [r for r in results if r.get("final_compile_ok")]
    orig_lines = sum(r["orig"]["lines"] for r in ok_res)
    shrunk_lines = sum(r["shrunk"]["lines"] for r in ok_res)
    orig_code = sum(r["orig"]["code_lines"] for r in ok_res)
    shrunk_code = sum(r["shrunk"]["code_lines"] for r in ok_res)
    orig_bytes = sum(r["orig"]["bytes"] for r in ok_res)
    shrunk_bytes = sum(r["shrunk"]["bytes"] for r in ok_res)

    summary = {
        "modules_targeted": len(selected),
        "modules_verified_ok": len(ok_res),
        "sbih_preserved_count": sum(1 for r in ok_res if r.get("sbih_preserved")),
        "sbih_preservation_rate": round(100.0 * sum(1 for r in ok_res if r.get("sbih_preserved")) / max(1, len(ok_res)), 2),
        "orig_total_lines": orig_lines,
        "shrunk_total_lines": shrunk_lines,
        "lines_saved": orig_lines - shrunk_lines,
        "lines_saved_pct": round(100.0 * (orig_lines - shrunk_lines) / max(1, orig_lines), 2),
        "orig_code_lines": orig_code,
        "shrunk_code_lines": shrunk_code,
        "code_lines_saved": orig_code - shrunk_code,
        "code_lines_saved_pct": round(100.0 * (orig_code - shrunk_code) / max(1, orig_code), 2),
        "orig_bytes": orig_bytes,
        "shrunk_bytes": shrunk_bytes,
        "bytes_saved_pct": round(100.0 * (orig_bytes - shrunk_bytes) / max(1, orig_bytes), 2),
        "have_blocks_collapsed": sum(r["have_blocks_collapsed"] for r in ok_res),
        "branches_collapsed": sum(r["branches_collapsed"] for r in ok_res),
        "tails_collapsed": sum(r["tails_collapsed"] for r in ok_res),
        "fusion_edits": sum(r["fusion_edits"] for r in ok_res),
        "dead_lines_removed": sum(r["dead_lines_removed"] for r in ok_res),
        "imports_pruned": sum(r["imports_pruned"] for r in ok_res),
        "total_lean_calls": sum(r["lean_calls"] for r in ok_res),
        "wall_seconds": wall_s,
    }

    report = {"summary": summary, "modules": sorted(results, key=lambda r: (r.get("theory", ""), r.get("module", "")))}
    report_path = args.out_dir / "subgoal_bench_report.json"
    report_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print("\n=== AGGREGATE SUMMARY ===", flush=True)
    print(json.dumps(summary, indent=2), flush=True)
    return 0 if len(ok_res) == len(selected) else 1


if __name__ == "__main__":
    raise SystemExit(main())
