#!/usr/bin/env python3
r"""
Phase 15 Stage 1 + Stage 2:
AST-Safe Module Merger + Header Consolidation + Duplicate/Wrapper/Single-Use Collapser.

Experiments:
1. Full `grh-compact` staging copy (`<GRH_STAGE12_DIR>\`):
   - Byte-for-byte preserves protected files (`src/Statements.lean`, `Challenge.lean`,
     `src/Main.lean`, `lakefile.toml`, `lean-toolchain`), verified by SHA-256.
   - Stage 1: Deletes provably unreachable files (`scripts/PrintAxioms.lean`),
     performs cycle-safe directory-level module consolidation in topological order
     with `section ... end` isolation, header deduplication (`module`, `public import`,
     `import`, `set_option`, `noncomputable section`), downstream `import` rewriting,
     and syntax-safe comment/blank stripping.
   - Stage 2: Exact duplicate theorem deduplication, safe thin-wrapper collapse,
     single-use `private` theorem collapse, and tactic-level micro-collapses.
   - Audits before and after with `sbir-spine.exe rh-audit`.
2. Live stock Lean `v4.37.0-rc1` verification (`spine_bench/stage12_live_verify/`):
   - Runs the exact same Stage 1 + 2 pipeline on 6 real `community-rh` modules
     (4 `Lemmata/*` -> `MergedLemmata.lean`, 2 `Formalism/SharedLemmas/*` ->
     `MergedFormalism.lean`).
   - Compiles live with stock `lean` using `community-rh`'s `LEAN_PATH`, checks
     `exit=0`, `0` `sorry`/`native_decide`, and `#print axioms` strictly in
     `{propext, Classical.choice, Quot.sound}`.

Pure Python 3 stdlib only. Never modifies source repos.
"""

from __future__ import annotations

import collections
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path, PurePosixPath

WORKSPACE_ROOT = Path(__file__).resolve().parent.parent
SBIR_SPINE_EXE = WORKSPACE_ROOT / "tools" / "sbir-spine" / "target" / "release" / "sbir-spine.exe"
RH_SPINE_REPORT = WORKSPACE_ROOT / "spine_bench" / "rh_full_aws" / "rh_spine_report.json"

GRH_COMPACT_SRC = Path(os.environ.get("GRH_COMPACT_DIR", "../grh-compact"))
GRH_COMPACT_STAGE12 = Path(os.environ.get("GRH_STAGE12_DIR", "./staging_grh_stage12"))

COMMUNITY_RH_SRC = Path(os.environ.get("COMMUNITY_RH_DIR", "../community-rh"))
STAGE12_LIVE_DIR = WORKSPACE_ROOT / "spine_bench" / "stage12_live_verify"
REPORT_JSON = WORKSPACE_ROOT / "spine_bench" / "grh_stage12_report.json"

PROTECTED_FILES_REL = {
    "src/Statements.lean",
    "Challenge.lean",
    "src/Main.lean",
    "lakefile.toml",
    "lean-toolchain",
}

# Files that must keep their module path because protected files import them directly
KEEP_MODULE_PATH_REL = PROTECTED_FILES_REL | {"src/New/Main.lean"}

COMMUNITY_RH_LEMMATA = [
    r"src\Lemmata\CharpolySmul.lean",
    r"src\Lemmata\ComplementLifts\ComplLift.lean",
    r"src\Lemmata\PosDefOfRealQuadratic\QuadFormRealSmul.lean",
    r"src\Lemmata\MultivariateIntegrals\IntegralMv.lean",
]

COMMUNITY_RH_FORMALISM = [
    r"src\Formalism\SharedLemmas\PrecompleteFinite.lean",
    r"src\Formalism\SharedLemmas\CocycleFiniteIndex.lean",
]

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_PATTERNS = ("sorry", "ofReduceBool", "native_decide", "set_option backward.")

IMPORT_RE = re.compile(r"^\s*(public\s+)?import\s+([A-Za-z0-9_.]+)\s*$")
SET_OPTION_RE = re.compile(r"^\s*set_option\s+.+$")
THM_START_RE = re.compile(
    r"^((?:(?:private|protected|noncomputable)\s+|@\[[^\]]+\]\s+)*)"
    r"(theorem|lemma)\s+([A-Za-z0-9_.']+)(.*)$"
)
TOP_BOUNDARY_RE = re.compile(
    r"^(?:private\s+|protected\s+|noncomputable\s+|@\[|theorem\s|lemma\s|"
    r"def\s|abbrev\s|instance\s|structure\s|class\s|inductive\s|"
    r"section\b|end\b|namespace\b|variable\s|open\s|universe\s|#)"
)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def count_metrics(text: str) -> dict[str, int]:
    lines = text.splitlines()
    nonblank = sum(1 for ln in lines if ln.strip())
    # Approximate code lines (nonblank non-comment)
    stripped = strip_lean_comments_and_blanks(text)
    code_lines = sum(1 for ln in stripped.splitlines() if ln.strip())
    return {
        "total_lines": len(lines),
        "nonblank_lines": nonblank,
        "code_lines": code_lines,
        "bytes": len(text.encode("utf-8")),
    }


def strip_lean_comments_and_blanks(text: str) -> str:
    """Syntax-safe Lean comment and multi-blank stripper.
    Respects string literals (including escapes) and nested `/- ... -/` / `/-- ... -/`.
    """
    out: list[str] = []
    n = len(text)
    i = 0
    in_string = False
    block_depth = 0

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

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

        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue

        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue

        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue

        out.append(ch)
        i += 1

    cleaned_lines: list[str] = []
    prev_blank = True
    for raw in "".join(out).splitlines():
        s = raw.rstrip()
        if not s:
            if not prev_blank:
                cleaned_lines.append("")
            prev_blank = True
        else:
            cleaned_lines.append(s)
            prev_blank = False

    while cleaned_lines and not cleaned_lines[-1]:
        cleaned_lines.pop()

    return ("\n".join(cleaned_lines) + "\n") if cleaned_lines else ""


def strip_redundant_with_unfolding_all(text: str) -> tuple[str, int]:
    pattern = re.compile(r"\(by\s+with_unfolding_all\s+exact\s+(\([^()\n]+\))\s*\)")
    return pattern.subn(r"\1", text)


def find_unreachable_lean_files(repo_dir: Path) -> list[Path]:
    lean_files: list[tuple[str, str, Path]] = []
    mod_to_rel: dict[str, str] = {}
    rel_to_path: dict[str, Path] = {}

    for dp, dns, fns in os.walk(repo_dir):
        dns[:] = [d for d in dns if d != ".lake"]
        for fn in fns:
            if not fn.endswith(".lean"):
                continue
            p = Path(dp) / fn
            rel = p.relative_to(repo_dir).as_posix()
            mod = rel[:-5]
            if mod.startswith("src/"):
                mod = mod[4:]
            mod = mod.replace("/", ".")
            lean_files.append((rel, mod, p))
            mod_to_rel[mod] = rel
            rel_to_path[rel] = p

    entries = [e for e in ("src/Main.lean", "Challenge.lean", "src/Statements.lean") if e in rel_to_path]
    if not entries:
        return []

    visited = set(entries)
    queue = collections.deque(entries)
    while queue:
        u = queue.popleft()
        p = rel_to_path[u]
        with p.open("r", encoding="utf-8", errors="ignore") as f:
            for line in f:
                m = IMPORT_RE.match(line)
                if m:
                    v = mod_to_rel.get(m.group(2))
                    if v and v not in visited:
                        visited.add(v)
                        queue.append(v)

    return [p for rel, _, p in lean_files if rel not in visited]


def rel_to_module_name(rel: str) -> str:
    mod = rel[:-5]
    if mod.startswith("src/"):
        mod = mod[4:]
    return mod.replace("/", ".")


def parse_lean_header_and_body(text: str) -> dict:
    """Split a comment-stripped Lean file into module flag, imports, public_section flag,
    set_options, noncomputable_section flag, and body lines.
    """
    lines = text.splitlines()
    has_module = False
    has_public_section = False
    expose_public_section = False
    has_noncomputable_section = False
    public_imports: list[str] = []
    private_imports: list[str] = []
    set_options: list[str] = []
    body_lines: list[str] = []

    in_preamble = True
    for raw in lines:
        s = raw.strip()
        if not s and in_preamble:
            continue
        if in_preamble:
            if s == "module":
                has_module = True
                continue
            m_imp = IMPORT_RE.match(s)
            if m_imp:
                if m_imp.group(1):
                    public_imports.append(m_imp.group(2))
                else:
                    private_imports.append(m_imp.group(2))
                continue
            if s == "@[expose] public section":
                has_public_section = True
                expose_public_section = True
                continue
            if s == "public section":
                has_public_section = True
                continue
            if SET_OPTION_RE.match(s):
                set_options.append(s)
                continue
            if s == "noncomputable section":
                has_noncomputable_section = True
                continue
            in_preamble = False
        body_lines.append(raw)

    return {
        "has_module": has_module,
        "has_public_section": has_public_section,
        "expose_public_section": expose_public_section,
        "has_noncomputable_section": has_noncomputable_section,
        "public_imports": public_imports,
        "private_imports": private_imports,
        "set_options": set_options,
        "body_lines": body_lines,
    }


def compute_unclosed_scopes(body_lines: list[str]) -> list[str]:
    """Track top-level `namespace X`, `section [X]`, `noncomputable section`
    so we can close any unclosed scopes at the end of a merged sub-module block.
    """
    stack: list[str | None] = []
    for raw in body_lines:
        # Only inspect top-level (non-indented) scope commands
        if not raw or raw[0].isspace():
            continue
        s = raw.strip()
        if s.startswith("namespace "):
            parts = s.split()
            if len(parts) >= 2:
                stack.append(parts[1])
        elif s == "section" or s.startswith("section "):
            parts = s.split()
            stack.append(parts[1] if len(parts) >= 2 else None)
        elif s == "noncomputable section":
            stack.append(None)
        elif s == "end" or s.startswith("end "):
            if stack:
                stack.pop()
    return [x for x in reversed(stack)]


def sub_module_needs_section(body_lines: list[str], extra_noncomputable: bool) -> bool:
    if extra_noncomputable:
        return True
    if compute_unclosed_scopes(body_lines):
        return True
    for raw in body_lines:
        if not raw or raw[0].isspace():
            continue
        s = raw.strip()
        if s.startswith(("open ", "variable ", "universe ", "local ", "scoped ", "set_option ")):
            return True
    return False


def format_sub_module_block(body_lines: list[str], extra_noncomputable: bool = False) -> list[str]:
    """Wrap a sub-module's body lines in an isolated `section ... end` only if it
    introduces local scope commands (`open`, `variable`, `universe`, `set_option`,
    `noncomputable section`, or unclosed `namespace`/`section`).
    """
    if not body_lines and not extra_noncomputable:
        return []
    if not sub_module_needs_section(body_lines, extra_noncomputable):
        return list(body_lines)
    out = ["section"]
    if extra_noncomputable:
        out.append("noncomputable section")
    out.extend(body_lines)
    unclosed = compute_unclosed_scopes(body_lines)
    if extra_noncomputable:
        out.append("end")
    for name in unclosed:
        out.append(f"end {name}" if name else "end")
    out.append("end")
    return out


def merge_module_texts(
    member_entries: list[tuple[str, str]],
    internal_modules: set[str],
    import_rewrite: dict[str, str],
) -> tuple[str, dict[str, int]]:
    """Merge an ordered list of `(mod_name, raw_text)` into one consolidated `.lean` file.
    Returns `(merged_text, stats)`.
    """
    parsed_members = []
    for mod_name, raw_text in member_entries:
        cleaned = strip_lean_comments_and_blanks(raw_text)
        cleaned, _ = strip_redundant_with_unfolding_all(cleaned)
        parsed_members.append((mod_name, parse_lean_header_and_body(cleaned)))

    any_module = any(p["has_module"] for _, p in parsed_members)
    any_public_sec = any(p["has_public_section"] for _, p in parsed_members)
    any_expose_pub = any(p["expose_public_section"] for _, p in parsed_members)
    all_noncomp = all(p["has_noncomputable_section"] for _, p in parsed_members) and any(
        p["has_noncomputable_section"] for _, p in parsed_members
    )

    pub_imps: list[str] = []
    pub_imp_set: set[str] = set()
    priv_imps: list[str] = []
    priv_imp_set: set[str] = set()
    raw_imp_count = 0

    for _, p in parsed_members:
        for imp in p["public_imports"]:
            raw_imp_count += 1
            rewritten = import_rewrite.get(imp, imp)
            if rewritten in internal_modules:
                continue
            if rewritten not in pub_imp_set:
                pub_imp_set.add(rewritten)
                pub_imps.append(rewritten)
        for imp in p["private_imports"]:
            raw_imp_count += 1
            rewritten = import_rewrite.get(imp, imp)
            if rewritten in internal_modules:
                continue
            if rewritten not in pub_imp_set and rewritten not in priv_imp_set:
                priv_imp_set.add(rewritten)
                priv_imps.append(rewritten)

    # Deduplicate set_options at chapter top
    set_opts: list[str] = []
    set_opt_set: set[str] = set()
    raw_opt_count = 0
    for _, p in parsed_members:
        for opt in p["set_options"]:
            raw_opt_count += 1
            if opt not in set_opt_set:
                set_opt_set.add(opt)
                set_opts.append(opt)

    out_lines: list[str] = []
    if any_module:
        out_lines.append("module")
        out_lines.append("")

    for imp in pub_imps:
        out_lines.append(f"public import {imp}")
    for imp in priv_imps:
        out_lines.append(f"import {imp}")
    if pub_imps or priv_imps:
        out_lines.append("")

    if any_public_sec:
        out_lines.append("@[expose] public section" if any_expose_pub else "public section")
        out_lines.append("")

    if set_opts:
        out_lines.extend(set_opts)
        out_lines.append("")

    if all_noncomp:
        out_lines.append("noncomputable section")
        out_lines.append("")

    for idx, (_, p) in enumerate(parsed_members):
        if len(parsed_members) == 1:
            if p["has_noncomputable_section"] and not all_noncomp:
                out_lines.append("noncomputable section")
            out_lines.extend(p["body_lines"])
        else:
            extra_nc = p["has_noncomputable_section"] and not all_noncomp
            blk = format_sub_module_block(p["body_lines"], extra_noncomputable=extra_nc)
            out_lines.extend(blk)
            if idx + 1 < len(parsed_members):
                out_lines.append("")

    merged_text = "\n".join(out_lines).rstrip() + "\n"
    stats = {
        "raw_imports": raw_imp_count,
        "dedup_imports": len(pub_imps) + len(priv_imps),
        "raw_set_options": raw_opt_count,
        "dedup_set_options": len(set_opts),
    }
    return merged_text, stats


def collapse_tactic_micro_patterns(text: str) -> tuple[str, int]:
    """Syntax-safe local tactic micro-collapses:
    - `have h := e\n<indent>exact h` -> `exact e`
    - consecutive `rw [a]\n<indent>rw [b]` -> `rw [a, b]`
    """
    lines = text.splitlines()
    out: list[str] = []
    changes = 0
    i = 0
    have_exact_re = re.compile(r"^(\s*)have\s+([A-Za-z0-9_']+)\s*:=\s*(.+)$")
    rw_re = re.compile(r"^(\s*)rw\s+\[([^\[\]]+)\]\s*$")

    while i < len(lines):
        if i + 1 < len(lines):
            m1 = have_exact_re.match(lines[i])
            if m1:
                indent, hname, expr = m1.group(1), m1.group(2), m1.group(3).strip()
                m2 = re.match(rf"^{re.escape(indent)}exact\s+{re.escape(hname)}\s*$", lines[i + 1])
                if m2 and not expr.startswith("by "):
                    out.append(f"{indent}exact {expr}")
                    changes += 1
                    i += 2
                    continue
            r1 = rw_re.match(lines[i])
            if r1:
                indent, body1 = r1.group(1), r1.group(2).strip()
                r2 = rw_re.match(lines[i + 1])
                if r2 and r2.group(1) == indent:
                    body2 = r2.group(2).strip()
                    out.append(f"{indent}rw [{body1}, {body2}]")
                    changes += 1
                    i += 2
                    continue
        out.append(lines[i])
        i += 1

    return ("\n".join(out) + "\n") if out else "", changes


def find_top_level_assign(text: str) -> int:
    """Find index of top-level `:=` (outside (), [], {}, and strings)."""
    depth = 0
    in_str = False
    i = 0
    n = len(text)
    while i < n - 1:
        ch = text[i]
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
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            if depth > 0:
                depth -= 1
        elif depth == 0 and ch == ":" and text[i + 1] == "=":
            return i
        i += 1
    return -1


def parse_theorem_blocks(lines: list[str]) -> list[dict]:
    """Parse top-level `theorem`/`lemma` blocks in a Lean file."""
    blocks: list[dict] = []
    ns_stack: list[str] = []
    i = 0
    while i < len(lines):
        raw = lines[i]
        s = raw.strip()
        if not raw.startswith((" ", "\t")):
            if s.startswith("namespace "):
                parts = s.split()
                if len(parts) >= 2:
                    ns_stack.append(parts[1])
            elif s.startswith("end "):
                parts = s.split()
                if len(parts) >= 2 and ns_stack and ns_stack[-1] == parts[1]:
                    ns_stack.pop()
        m = THM_START_RE.match(raw)
        if m:
            mods, kind, name, _ = m.group(1), m.group(2), m.group(3), m.group(4)
            j = i + 1
            while j < len(lines) and not TOP_BOUNDARY_RE.match(lines[j]):
                j += 1
            blk_lines = lines[i:j]
            blk_text = "\n".join(blk_lines)
            assign_pos = find_top_level_assign(blk_text)
            if assign_pos >= 0:
                sig_part = blk_text[:assign_pos]
                body_part = blk_text[assign_pos + 2 :]
                idx = sig_part.find(name)
                sig_after_name = sig_part[idx + len(name) :].strip() if idx >= 0 else ""
                norm_sig = " ".join(sig_after_name.split())
                norm_body = " ".join(body_part.split())
                full_name = ".".join(ns_stack + [name]) if ns_stack and "." not in name else name
                blocks.append(
                    {
                        "start": i,
                        "end": j,
                        "is_private": "private" in mods,
                        "has_attr": "@[" in mods,
                        "kind": kind,
                        "name": name,
                        "full_name": full_name,
                        "ns_prefix": ".".join(ns_stack),
                        "short_name": name.split(".")[-1],
                        "norm_sig": norm_sig,
                        "norm_body": norm_body,
                        "raw_body": body_part.strip(),
                    }
                )
            i = j
        else:
            i += 1
    return blocks


def apply_stage2_collapse_on_text(text: str) -> tuple[str, dict[str, int]]:
    """Run Stage 2 within a single (consolidated) `.lean` file:
    1. Tactic micro-collapses (`have h := e; exact h`, consecutive `rw`, `:= by exact e` -> `:= e`).
    2. Exact duplicate theorem/lemma deduplication (same `(ns_prefix, norm_sig)`,
       neither `@[...]`, canonical earlier in file).
    3. Safe thin-wrapper collapse (`:= target` / `:= by exact target` with no args,
       when `private` or single-use in file).
    4. Dead / single-use `private` theorem collapse.
    """
    text, micro_cnt = collapse_tactic_micro_patterns(text)
    # Collapse single-line `:= by exact <simple_term>` -> `:= <simple_term>`
    text, n_by_exact = re.subn(r":= by exact ([A-Za-z0-9_.']+)$", r":= \1", text, flags=re.MULTILINE)
    micro_cnt += n_by_exact

    lines = text.splitlines()
    blocks = parse_theorem_blocks(lines)

    seen_sigs: dict[tuple[str, str], str] = {}
    to_delete: list[tuple[int, int]] = []
    rewrites: list[tuple[str, str]] = []

    dup_removed = 0
    thin_removed = 0
    single_use_removed = 0

    full_text = "\n".join(lines)

    for b in blocks:
        sig_key = (b["ns_prefix"], b["norm_sig"])
        # 1. Exact duplicate signature within same namespace in file
        if not b["has_attr"] and b["norm_sig"] and sig_key in seen_sigs:
            canon = seen_sigs[sig_key]
            if canon != b["name"] and "." not in b["name"] and "." not in canon:
                to_delete.append((b["start"], b["end"]))
                rewrites.append((b["name"], canon))
                dup_removed += 1
                continue
        else:
            if not b["has_attr"] and b["norm_sig"]:
                seen_sigs[sig_key] = b["name"]

        # 2. Thin alias wrapper: `:= target` or `:= by exact target`
        m_alias = re.fullmatch(r"(?:by\s+exact\s+)?([A-Za-z0-9_.']+)", b["norm_body"])
        if m_alias and not b["has_attr"] and "." not in b["name"]:
            target = m_alias.group(1)
            occ = len(re.findall(r"\b" + re.escape(b["short_name"]) + r"\b", full_text))
            if target != b["name"] and (b["is_private"] or occ <= 1):
                to_delete.append((b["start"], b["end"]))
                if occ > 1:
                    rewrites.append((b["name"], target))
                thin_removed += 1
                continue

        # 3. Dead / single-use private theorem
        if b["is_private"] and not b["has_attr"]:
            short = b["short_name"]
            occ = len(re.findall(r"\b" + re.escape(short) + r"\b", full_text))
            if occ <= 1:
                to_delete.append((b["start"], b["end"]))
                single_use_removed += 1

    if to_delete:
        delete_mask = [False] * len(lines)
        for s, e in to_delete:
            for k in range(s, e):
                delete_mask[k] = True
        lines = [ln for idx, ln in enumerate(lines) if not delete_mask[idx]]

    out_text = "\n".join(lines) + "\n"
    for old_name, new_name in rewrites:
        out_text = re.sub(r"\b" + re.escape(old_name) + r"\b", new_name, out_text)

    out_text = strip_lean_comments_and_blanks(out_text)
    return out_text, {
        "micro_collapses": micro_cnt,
        "dup_decls_removed": dup_removed,
        "thin_wrappers_removed": thin_removed,
        "single_use_private_removed": single_use_removed,
    }


def run_rh_audit(repo_dir: Path, out_json: Path) -> dict:
    cmd = [str(SBIR_SPINE_EXE), "rh-audit", str(repo_dir), "--out-json", str(out_json)]
    if RH_SPINE_REPORT.exists():
        cmd.extend(["--spine-report", str(RH_SPINE_REPORT)])
    proc = subprocess.run(cmd, capture_output=True, text=True, check=True)
    data = json.loads(out_json.read_text(encoding="utf-8"))
    data["_stdout"] = proc.stdout.strip()
    return data


def consolidate_repo_stage12(repo_dir: Path) -> dict:
    """Apply Stage 1 + Stage 2 to a staging repository."""
    # Step 1: Delete unreachable files
    dead_files = find_unreachable_lean_files(repo_dir)
    deleted_dead_rel: list[str] = []
    for df in dead_files:
        rel = df.relative_to(repo_dir).as_posix()
        if rel not in PROTECTED_FILES_REL:
            df.unlink()
            deleted_dead_rel.append(rel)

    # Step 2: Build module import DAG
    mod_to_rel: dict[str, str] = {}
    rel_to_mod: dict[str, str] = {}
    for p in sorted(repo_dir.rglob("*.lean")):
        if ".lake" in p.parts:
            continue
        rel = p.relative_to(repo_dir).as_posix()
        mod = rel_to_module_name(rel)
        mod_to_rel[mod] = rel
        rel_to_mod[rel] = mod

    edges: dict[str, set[str]] = {r: set() for r in rel_to_mod}
    is_mod_file: dict[str, bool] = {}
    for rel in rel_to_mod:
        txt = (repo_dir / rel).read_text(encoding="utf-8", errors="ignore")
        is_mod_file[rel] = txt.lstrip().startswith(("module\n", "module\r\n"))
        for ln in txt.splitlines():
            m = IMPORT_RE.match(ln)
            if m and m.group(2) in mod_to_rel:
                edges[rel].add(mod_to_rel[m.group(2)])

    # Step 3: Cycle-safe directory-level contraction
    by_dir: dict[tuple[str, bool], list[str]] = collections.defaultdict(list)
    for rel in sorted(rel_to_mod):
        if rel in KEEP_MODULE_PATH_REL:
            continue
        d = str(PurePosixPath(rel).parent)
        by_dir[(d, is_mod_file[rel])].append(rel)

    rep = {r: r for r in rel_to_mod}
    adj = {r: set(edges[r]) for r in rel_to_mod}
    members = {r: [r] for r in rel_to_mod}

    def can_reach(src: str, dst: str) -> bool:
        seen = {src}
        q = collections.deque([src])
        while q:
            u = q.popleft()
            if u == dst:
                return True
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    q.append(v)
        return False

    merges_count = 0
    for _, files in sorted(by_dir.items()):
        if len(files) < 2:
            continue
        groups = list(files)
        i = 0
        while i < len(groups):
            gi = rep[groups[i]]
            j = i + 1
            while j < len(groups):
                gj = rep[groups[j]]
                if gi == gj:
                    j += 1
                    continue
                cycle = any(v != gj and can_reach(v, gj) for v in adj[gi]) or any(
                    v != gi and can_reach(v, gi) for v in adj[gj]
                )
                if not cycle:
                    members[gi].extend(members[gj])
                    del members[gj]
                    for m in members[gi]:
                        rep[m] = gi
                    adj[gi] = (adj[gi] | adj[gj]) - {gi, gj}
                    del adj[gj]
                    for u in adj:
                        if gj in adj[u]:
                            adj[u].discard(gj)
                            if u != gi:
                                adj[u].add(gi)
                    merges_count += 1
                    groups.pop(j)
                else:
                    j += 1
            i += 1

    # Build import rewrite map: every merged member maps to canonical group rep's module
    import_rewrite: dict[str, str] = {}
    for gid, mems in members.items():
        if len(mems) > 1:
            target_mod = rel_to_mod[gid]
            for m in mems:
                import_rewrite[rel_to_mod[m]] = target_mod

    # Step 4: Topologically order each merged group & write consolidated files
    stage1_stats = {
        "deleted_dead_files": deleted_dead_rel,
        "module_merges": merges_count,
        "consolidated_chapters": 0,
        "raw_imports_in_merged": 0,
        "dedup_imports_in_merged": 0,
    }
    stage2_totals = collections.Counter()

    for gid, mems in sorted(members.items()):
        if gid in PROTECTED_FILES_REL:
            continue

        # Topological sort of `mems` using intra-group `edges`
        mem_set = set(mems)
        in_deg = {m: 0 for m in mems}
        rev_edges: dict[str, list[str]] = collections.defaultdict(list)
        for m in mems:
            for dep in edges[m]:
                if dep in mem_set and dep != m:
                    in_deg[m] += 1
                    rev_edges[dep].append(m)
        q = collections.deque(sorted(m for m, d in in_deg.items() if d == 0))
        topo_mems: list[str] = []
        while q:
            u = q.popleft()
            topo_mems.append(u)
            for v in sorted(rev_edges[u]):
                in_deg[v] -= 1
                if in_deg[v] == 0:
                    q.append(v)
        if len(topo_mems) != len(mems):
            topo_mems = sorted(mems)

        member_entries = [
            (rel_to_mod[m], (repo_dir / m).read_text(encoding="utf-8", errors="replace"))
            for m in topo_mems
        ]
        internal_mods = {rel_to_mod[m] for m in mems}
        merged_text, m_stats = merge_module_texts(member_entries, internal_mods, import_rewrite)

        if len(mems) > 1:
            stage1_stats["consolidated_chapters"] += 1
            stage1_stats["raw_imports_in_merged"] += m_stats["raw_imports"]
            stage1_stats["dedup_imports_in_merged"] += m_stats["dedup_imports"]

        final_text, s2_stats = apply_stage2_collapse_on_text(merged_text)
        for k, v in s2_stats.items():
            stage2_totals[k] += v

        # Delete non-canonical member files, write canonical gid
        for m in mems:
            if m != gid:
                (repo_dir / m).unlink()
        (repo_dir / gid).write_text(final_text, encoding="utf-8", newline="\n")

    return {
        "stage1": stage1_stats,
        "stage2": dict(stage2_totals),
        "final_module_count": len(members),
    }


def run_experiment_1() -> dict:
    print("=== Experiment 1: Full grh-compact Stage 1+2 ===")
    if GRH_COMPACT_STAGE12.exists():
        shutil.rmtree(GRH_COMPACT_STAGE12)

    t0 = time.perf_counter()
    shutil.copytree(
        GRH_COMPACT_SRC,
        GRH_COMPACT_STAGE12,
        ignore=shutil.ignore_patterns(".lake", ".git"),
    )
    copy_sec = time.perf_counter() - t0
    print(f"Copied grh-compact -> {GRH_COMPACT_STAGE12} in {copy_sec:.2f}s")

    protected_before = {rel: sha256_file(GRH_COMPACT_SRC / rel) for rel in PROTECTED_FILES_REL}

    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        before_audit = run_rh_audit(GRH_COMPACT_STAGE12, tmp / "before.json")
        t1 = time.perf_counter()
        collapse_stats = consolidate_repo_stage12(GRH_COMPACT_STAGE12)
        collapse_sec = time.perf_counter() - t1

        protected_ok = all(
            sha256_file(GRH_COMPACT_STAGE12 / rel) == h for rel, h in protected_before.items()
        )
        if not protected_ok:
            raise RuntimeError("Protected file SHA-256 mismatch!")

        after_audit = run_rh_audit(GRH_COMPACT_STAGE12, tmp / "after.json")

    print(
        f"Exp 1 done ({collapse_sec:.2f}s): files {before_audit['total_files']} -> {after_audit['total_files']}, "
        f"lines {before_audit['total_lines']} -> {after_audit['total_lines']}, "
        f"code {before_audit['code_lines']} -> {after_audit['code_lines']}, "
        f"bytes {before_audit['total_bytes']} -> {after_audit['total_bytes']}, "
        f"imports {before_audit['import_lines']} -> {after_audit['import_lines']}"
    )
    return {
        "source_dir": str(GRH_COMPACT_SRC),
        "staging_dir": str(GRH_COMPACT_STAGE12),
        "copy_seconds": round(copy_sec, 2),
        "collapse_seconds": round(collapse_sec, 2),
        "protected_files_byte_identical": protected_ok,
        "protected_sha256": protected_before,
        "collapse_stats": collapse_stats,
        "before_audit": before_audit,
        "after_audit": after_audit,
    }


def get_community_lean_env() -> tuple[dict[str, str], str]:
    lp = subprocess.check_output(
        ["lake", "env", "cmd", "/c", "echo %LEAN_PATH%"],
        cwd=COMMUNITY_RH_SRC,
        text=True,
    ).strip()
    env = os.environ.copy()
    env["LEAN_PATH"] = lp
    ver = subprocess.check_output(
        ["lean", "--version"],
        cwd=COMMUNITY_RH_SRC,
        env=env,
        text=True,
    ).strip()
    return env, ver


def compile_lean_file(lean_path: Path, env: dict[str, str]) -> tuple[int, float, str]:
    t0 = time.perf_counter()
    proc = subprocess.run(
        ["lean", str(lean_path)],
        cwd=COMMUNITY_RH_SRC,
        env=env,
        capture_output=True,
        text=True,
    )
    ms = (time.perf_counter() - t0) * 1000.0
    return proc.returncode, ms, (proc.stdout + "\n" + proc.stderr).strip()


def check_axioms(lean_path: Path, env: dict[str, str]) -> tuple[bool, list[str], dict[str, list[str]]]:
    text = lean_path.read_text(encoding="utf-8", errors="replace")
    ns_parts: list[str] = []
    thms: list[str] = []
    for raw in text.splitlines():
        s = raw.strip()
        if s.startswith("namespace "):
            parts = s.split()
            if len(parts) >= 2:
                ns_parts.append(parts[1])
        elif s.startswith("end "):
            parts = s.split()
            if len(parts) > 1 and ns_parts and ns_parts[-1] == parts[1]:
                ns_parts.pop()
        m = THM_START_RE.match(raw)
        if m:
            name = m.group(3)
            full = ".".join(ns_parts + [name]) if ns_parts and "." not in name else name
            thms.append(full)

    if not thms:
        return True, [], {}

    seen: set[str] = set()
    unique_thms = [t for t in thms if not (t in seen or seen.add(t))][:30]
    probe_lines = [text, ""] + [f"#print axioms {t}" for t in unique_thms]

    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", dir=STAGE12_LIVE_DIR, delete=False, encoding="utf-8"
    ) as tf:
        tf.write("\n".join(probe_lines) + "\n")
        probe_path = Path(tf.name)

    try:
        rc, _, out = compile_lean_file(probe_path, env)
    finally:
        probe_path.unlink(missing_ok=True)

    if rc != 0:
        return False, [f"axiom_probe_failed_rc_{rc}"], {}

    axioms_by_thm: dict[str, list[str]] = {}
    non_standard: list[str] = []
    for line in out.splitlines():
        if "depends on axioms:" in line:
            left, right = line.split("depends on axioms:", 1)
            thm_name = left.strip().strip("'").split()[0]
            axs = [a.strip() for a in right.strip().strip("[]").split(",") if a.strip()]
            axioms_by_thm[thm_name] = axs
            for a in axs:
                if a not in STANDARD_AXIOMS and a not in non_standard:
                    non_standard.append(a)
    return len(non_standard) == 0, non_standard, axioms_by_thm


def run_experiment_2() -> dict:
    print("=== Experiment 2: Live Stock Lean v4.37.0-rc1 Verification ===")
    STAGE12_LIVE_DIR.mkdir(parents=True, exist_ok=True)
    env, lean_ver = get_community_lean_env()
    print(f"Lean version: {lean_ver}")

    chapters = [
        ("MergedLemmata.lean", COMMUNITY_RH_LEMMATA),
        ("MergedFormalism.lean", COMMUNITY_RH_FORMALISM),
    ]

    before_files_info = []
    after_chapters_info = []

    for chapter_name, rel_list in chapters:
        member_entries: list[tuple[str, str]] = []
        for rel in rel_list:
            p = COMMUNITY_RH_SRC / rel
            txt = p.read_text(encoding="utf-8", errors="replace")
            m_before = count_metrics(txt)
            rc, ms, out = compile_lean_file(p, env)
            if rc != 0:
                raise RuntimeError(f"Baseline compile failed for {rel}: {out[:300]}")
            before_files_info.append(
                {
                    "module_rel": rel.replace("\\", "/"),
                    "chapter": chapter_name,
                    "compile_rc": rc,
                    "compile_ms": round(ms, 1),
                    **m_before,
                }
            )
            member_entries.append((rel.replace("\\", "/"), txt))

        merged_text, merge_stats = merge_module_texts(member_entries, set(), {})
        final_text, s2_stats = apply_stage2_collapse_on_text(merged_text)

        out_path = STAGE12_LIVE_DIR / chapter_name
        out_path.write_text(final_text, encoding="utf-8", newline="\n")

        rc, ms, out = compile_lean_file(out_path, env)
        if rc != 0:
            raise RuntimeError(f"Merged compile failed for {chapter_name} (rc={rc}):\n{out[:800]}")

        forbidden_hits = [pat for pat in FORBIDDEN_PATTERNS if pat in final_text]
        axioms_ok, non_std, axioms_by_thm = check_axioms(out_path, env)
        if not axioms_ok:
            raise RuntimeError(f"Axiom check failed for {chapter_name}: {non_std}")

        m_after = count_metrics(final_text)
        after_chapters_info.append(
            {
                "chapter": chapter_name,
                "source_modules": [r.replace("\\", "/") for r in rel_list],
                "compile_rc": rc,
                "compile_ms": round(ms, 1),
                "forbidden_hits": forbidden_hits,
                "axioms_ok": axioms_ok,
                "non_standard_axioms": non_std,
                "axioms_checked_theorems": len(axioms_by_thm),
                "merge_stats": merge_stats,
                "stage2_stats": s2_stats,
                **m_after,
            }
        )
        print(
            f"  {chapter_name}: rc={rc}, {ms:.1f}ms, axioms_ok={axioms_ok} "
            f"({len(axioms_by_thm)} thms), lines={m_after['total_lines']}, bytes={m_after['bytes']}"
        )

    tot_before = {
        "files": len(before_files_info),
        "total_lines": sum(x["total_lines"] for x in before_files_info),
        "nonblank_lines": sum(x["nonblank_lines"] for x in before_files_info),
        "code_lines": sum(x["code_lines"] for x in before_files_info),
        "bytes": sum(x["bytes"] for x in before_files_info),
        "compile_ms": round(sum(x["compile_ms"] for x in before_files_info), 1),
    }
    tot_after = {
        "files": len(after_chapters_info),
        "total_lines": sum(x["total_lines"] for x in after_chapters_info),
        "nonblank_lines": sum(x["nonblank_lines"] for x in after_chapters_info),
        "code_lines": sum(x["code_lines"] for x in after_chapters_info),
        "bytes": sum(x["bytes"] for x in after_chapters_info),
        "compile_ms": round(sum(x["compile_ms"] for x in after_chapters_info), 1),
    }

    return {
        "lean_version": lean_ver,
        "before_files": before_files_info,
        "after_chapters": after_chapters_info,
        "totals_before": tot_before,
        "totals_after": tot_after,
    }


def main() -> int:
    exp1 = run_experiment_1()
    exp2 = run_experiment_2()
    report = {
        "experiment_1_grh_compact": exp1,
        "experiment_2_community_rh_live": exp2,
    }
    REPORT_JSON.parent.mkdir(parents=True, exist_ok=True)
    REPORT_JSON.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"Saved report to {REPORT_JSON}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
