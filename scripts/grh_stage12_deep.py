#!/usr/bin/env python3
r"""
Phase 16 Deep Stages 1+2+4 Structural Collapse:
Hierarchical Subtree Chapter Merger + Header/Directive Hoisting +
Exact Duplicate Dedup + Thin-Wrapper Collapse + Single-Use Theorem Folding.

Strict Ownership & Safety:
- Never modifies `<GRH_ROOT>\`, `<GRH_STAGING_DIR>\`,
  `<GRH_STAGE12_DIR>\`, or `<COMMUNITY_RH_ROOT>\`.
- Stages fresh copy to `<GRH_DEEP_DIR>\`.
- Preserves 5 protected files byte-for-byte (verified by SHA-256).
- Live-verifies 14 real `community-rh` modules merged into consolidated chapters in
  `spine_bench/stage12_deep_live/` using stock Lean `v4.37.0-rc1`.
- Pure Python 3 stdlib only, 0 TCB LoC.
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
GRH_COMPACT_DEEP = Path(os.environ.get("GRH_DEEP_DIR", "./staging_grh_deep"))

COMMUNITY_RH_SRC = Path(os.environ.get("COMMUNITY_RH_DIR", "../community-rh"))
STAGE12_DEEP_LIVE_DIR = WORKSPACE_ROOT / "spine_bench" / "stage12_deep_live"
REPORT_JSON = WORKSPACE_ROOT / "spine_bench" / "grh_stage12_deep_report.json"

PROTECTED_FILES_REL = {
    "src/Statements.lean",
    "Challenge.lean",
    "src/Main.lean",
    "lakefile.toml",
    "lean-toolchain",
}

KEEP_MODULE_PATH_REL = PROTECTED_FILES_REL | {"src/New/Main.lean"}

COMMUNITY_RH_CHAPTERS = [
    (
        "Chapter_Lemmata.lean",
        [
            r"src\Lemmata\CharpolySmul.lean",
            r"src\Lemmata\ComplementLifts\ComplLift.lean",
            r"src\Lemmata\PosDefOfRealQuadratic\QuadFormRealSmul.lean",
            r"src\Lemmata\MultivariateIntegrals\IntegralMv.lean",
        ],
    ),
    (
        "Chapter_Formalism.lean",
        [
            r"src\Formalism\SharedLemmas\PrecompleteFinite.lean",
            r"src\Formalism\SharedLemmas\CocycleFiniteIndex.lean",
            r"src\Formalism\ZeroFreeRegion\PerronKernelBounds.lean",
        ],
    ),
    (
        "Chapter_Reciprocity.lean",
        [
            r"src\ReciprocityTheory\ReductiveGroups\ArithmeticGeometry\ArithmeticIntersection\CardQuotEqNatAbsNorm.lean",
            r"src\ReciprocityTheory\ReductiveGroups\ArithmeticGeometry\ArakelovVolumes\TrdegPf.lean",
        ],
    ),
    (
        "Chapter_Companion.lean",
        [
            r"src\CompanionTheory\SpectralGeometry\LocalGlobalProofs\AdelicAnalysis\HaarMeasureProdOfAddGroups.lean",
            r"src\CompanionTheory\SpectralGeometry\LocalGlobalProofs\AdelicAnalysis\ContinuousDensitiesEqOfIntegralsOnCompacts.lean",
            r"src\CompanionTheory\SpectralGeometry\LocalGlobalProofs\AdelicAnalysis\InfiniteProductMultipliable.lean",
        ],
    ),
    (
        "Chapter_GroundAndPositivity.lean",
        [
            r"src\GroundTheory\HeightsAndTheta\Heights\ComplexAnalyticSets\PSimpleRootBranch.lean",
            r"src\PositivityTheory\AutomorphicForms\PublishedInputs\BorelInjectivity\EquivariantProjections\ExistsEquivariantProjOfLeSumIrreducible.lean",
        ],
    ),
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
IDENT_RE = re.compile(r"\b([A-Za-z_][A-Za-z0-9_']*)\b")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def strip_lean_comments_and_blanks(text: str) -> str:
    """Syntax-safe Lean comment and multi-blank stripper."""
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


def count_metrics(text: str) -> dict[str, int]:
    lines = text.splitlines()
    nonblank = sum(1 for ln in lines if ln.strip())
    stripped = strip_lean_comments_and_blanks(text)
    code_lines = sum(1 for ln in stripped.splitlines() if ln.strip())
    return {
        "total_lines": len(lines),
        "nonblank_lines": nonblank,
        "code_lines": code_lines,
        "bytes": len(text.encode("utf-8")),
    }


def strip_redundant_with_unfolding_all(text: str) -> tuple[str, int]:
    pattern = re.compile(r"\(by\s+with_unfolding_all\s+exact\s+(\([^()\n]+\))\s*\)")
    return pattern.subn(r"\1", text)


def rel_to_module_name(rel: str) -> str:
    mod = rel[:-5]
    if mod.startswith("src/"):
        mod = mod[4:]
    return mod.replace("/", ".")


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
            mod = rel_to_module_name(rel)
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


def parse_lean_header_and_body(text: str) -> dict:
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

    # Also hoist leading `open ...` lines if at top of body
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


def compute_unclosed_scopes(body_lines: list[str]) -> list[str | None]:
    stack: list[str | None] = []
    for raw in body_lines:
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


def sub_module_has_local_directives(body_lines: list[str]) -> bool:
    for raw in body_lines:
        if not raw or raw[0].isspace():
            continue
        s = raw.strip()
        if s.startswith(("open ", "variable ", "universe ", "local ", "scoped ", "set_option ")):
            return True
    return False


def format_sub_module_block(body_lines: list[str], is_last: bool) -> list[str]:
    """Emit `section ... end` ONLY when the sub-module has unclosed scopes
    or local directives AND is not the final block of the chapter.
    """
    if not body_lines:
        return []
    unclosed = compute_unclosed_scopes(body_lines)
    needs_sec = (not is_last and sub_module_has_local_directives(body_lines)) or (
        not is_last and bool(unclosed)
    )
    if not needs_sec:
        return list(body_lines)
    out: list[str] = ["section"]
    out.extend(body_lines)
    for name in unclosed:
        out.append(f"end {name}" if name else "end")
    out.append("end")
    return out


def merge_module_texts(
    member_entries: list[tuple[str, str]],
    internal_modules: set[str],
    import_rewrite: dict[str, str],
) -> tuple[str, dict[str, int]]:
    parsed_members = []
    for mod_name, raw_text in member_entries:
        cleaned = strip_lean_comments_and_blanks(raw_text)
        cleaned, _ = strip_redundant_with_unfolding_all(cleaned)
        parsed_members.append((mod_name, parse_lean_header_and_body(cleaned)))

    any_module = any(p["has_module"] for _, p in parsed_members)
    any_public_sec = any(p["has_public_section"] for _, p in parsed_members)
    any_expose_pub = any(p["expose_public_section"] for _, p in parsed_members)
    any_noncomp = any(p["has_noncomputable_section"] for _, p in parsed_members)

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

    set_opts: list[str] = []
    set_opt_set: set[str] = set()
    raw_opt_count = 0
    for _, p in parsed_members:
        for opt in p["set_options"]:
            raw_opt_count += 1
            if opt not in set_opt_set:
                set_opt_set.add(opt)
                set_opts.append(opt)

    # Hoist identical leading `open ...` lines shared by ALL members in chapter
    common_opens: list[str] = []
    if len(parsed_members) > 1:
        member_leading_opens: list[list[str]] = []
        for _, p in parsed_members:
            opens: list[str] = []
            for ln in p["body_lines"]:
                s = ln.strip()
                if s.startswith("open ") and not s.startswith("open scoped "):
                    opens.append(s)
                elif not s:
                    continue
                else:
                    break
            member_leading_opens.append(opens)
        if member_leading_opens and all(member_leading_opens):
            first_set = member_leading_opens[0]
            for op in first_set:
                if all(op in m_ops for m_ops in member_leading_opens[1:]):
                    common_opens.append(op)
            if common_opens:
                common_set = set(common_opens)
                for _, p in parsed_members:
                    new_body: list[str] = []
                    skipping = True
                    for ln in p["body_lines"]:
                        s = ln.strip()
                        if skipping and s in common_set:
                            continue
                        if skipping and not s:
                            continue
                        skipping = False
                        new_body.append(ln)
                    p["body_lines"] = new_body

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

    if any_noncomp:
        out_lines.append("noncomputable section")
        out_lines.append("")

    if common_opens:
        out_lines.extend(common_opens)
        out_lines.append("")

    sections_added = 0
    for idx, (_, p) in enumerate(parsed_members):
        is_last = idx + 1 == len(parsed_members)
        if len(parsed_members) == 1:
            out_lines.extend(p["body_lines"])
        else:
            blk = format_sub_module_block(p["body_lines"], is_last=is_last)
            if blk and blk[0] == "section":
                sections_added += 1
            out_lines.extend(blk)
            if not is_last:
                out_lines.append("")

    merged_text = "\n".join(out_lines).rstrip() + "\n"
    stats = {
        "raw_imports": raw_imp_count,
        "dedup_imports": len(pub_imps) + len(priv_imps),
        "raw_set_options": raw_opt_count,
        "dedup_set_options": len(set_opts),
        "sections_added": sections_added,
        "common_opens_hoisted": len(common_opens),
    }
    return merged_text, stats


def find_top_level_assign(text: str) -> int:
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
            mods, kind, name, _ = m.group(1), m.group(2), m.group(3).rstrip("."), m.group(4)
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
                        "is_protected": "protected" in mods,
                        "has_attr": "@[" in mods,
                        "kind": kind,
                        "name": name,
                        "full_name": full_name,
                        "ns_prefix": ".".join(ns_stack),
                        "short_name": name.split(".")[-1],
                        "sig_after_name": sig_after_name,
                        "norm_sig": norm_sig,
                        "norm_body": norm_body,
                        "raw_body": body_part.strip(),
                        "code_lines": sum(1 for ln in blk_lines if ln.strip()),
                    }
                )
            i = j
        else:
            i += 1
    return blocks


def collapse_tactic_micro_patterns(text: str) -> tuple[str, int]:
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

    text = ("\n".join(out) + "\n") if out else ""
    text, n_by_exact = re.subn(r":= by exact ([A-Za-z0-9_.']+)$", r":= \1", text, flags=re.MULTILINE)
    changes += n_by_exact
    return text, changes


def apply_stage2_deep_on_chapter(
    text: str,
    global_ident_counts: collections.Counter[str],
    is_protected_file: bool = False,
) -> tuple[str, dict[str, int]]:
    """Run deep Stage 2 passes on a single consolidated chapter:
    - Micro tactic collapses
    - Pass A: Exact duplicate statement dedup within same namespace
    - Pass B: Safe thin-wrapper elimination (dead or zero-arg alias)
    - Pass C: Single-use local theorem folding into `have` or dead removal
    """
    if is_protected_file:
        return text, {
            "micro_collapses": 0,
            "dup_decls_removed": 0,
            "thin_wrappers_removed": 0,
            "single_use_folded": 0,
            "dead_thms_removed": 0,
        }

    text, micro_cnt = collapse_tactic_micro_patterns(text)
    lines = text.splitlines()
    blocks = parse_theorem_blocks(lines)

    local_ident_counts = collections.Counter(IDENT_RE.findall(text))

    seen_sigs: dict[tuple[str, str], str] = {}
    to_delete: list[tuple[int, int]] = []
    rewrites: list[tuple[str, str]] = []
    # Map (caller_block_idx) -> list of `(thm_block)` to fold as `have`
    fold_into: dict[int, list[dict]] = collections.defaultdict(list)

    dup_removed = 0
    thin_removed = 0
    single_use_folded = 0
    dead_removed = 0

    for b_idx, b in enumerate(blocks):
        if b["has_attr"] or b["is_protected"]:
            continue

        sig_key = (b["ns_prefix"], b["norm_sig"])
        # Pass A: Exact duplicate statement within same namespace in chapter
        if b["norm_sig"] and sig_key in seen_sigs:
            canon = seen_sigs[sig_key]
            if canon != b["name"] and "." not in b["name"] and "." not in canon:
                # Safe to delete if short_name is only used in this chapter or globally unambiguous
                g_occ = global_ident_counts.get(b["short_name"], 0)
                l_occ = local_ident_counts.get(b["short_name"], 0)
                if g_occ == l_occ:
                    to_delete.append((b["start"], b["end"]))
                    rewrites.append((b["name"], canon))
                    dup_removed += 1
                    continue
        else:
            if b["norm_sig"]:
                seen_sigs[sig_key] = b["name"]

        g_occ = global_ident_counts.get(b["short_name"], 0)
        l_occ = local_ident_counts.get(b["short_name"], 0)

        # Dead theorem (0 call sites across entire repo)
        if g_occ <= 1 and l_occ <= 1:
            to_delete.append((b["start"], b["end"]))
            dead_removed += 1
            continue

        # Pass B: Thin-wrapper collapse (`:= target` or `:= by exact target`)
        m_alias = re.fullmatch(r"(?:by\s+exact\s+)?([A-Za-z0-9_.']+)", b["norm_body"])
        if m_alias and "." not in b["name"] and b["code_lines"] <= 3:
            target = m_alias.group(1)
            if target != b["name"] and g_occ == l_occ and l_occ <= 2:
                to_delete.append((b["start"], b["end"]))
                rewrites.append((b["name"], target))
                thin_removed += 1
                continue

        # Pass C: Single-use theorem folding into sole caller in same chapter (`g_occ == 2`, `l_occ == 2`)
        if (
            g_occ == 2
            and l_occ == 2
            and "." not in b["name"]
            and b["code_lines"] >= 2
            and "sorry" not in b["norm_body"]
            and not any(u in b["norm_sig"] for u in ("Type*", "Type _", "Sort*", "Sort _", ".{"))
            and ".{" not in b["name"]
        ):
            # Find sole caller block after b_idx in same namespace
            caller_idx = None
            pat = re.compile(r"\b" + re.escape(b["short_name"]) + r"\b")
            for c_idx in range(b_idx + 1, len(blocks)):
                c = blocks[c_idx]
                c_text = "\n".join(lines[c["start"] : c["end"]])
                if pat.search(c_text):
                    if (
                        c["ns_prefix"] == b["ns_prefix"]
                        and "by" in c["raw_body"]
                        and ".{" not in c["name"]
                    ):
                        caller_idx = c_idx
                    break
            if caller_idx is not None:
                # Only fold if no `variable`/`universe`/`open` lies between b and caller
                between = "\n".join(lines[b["end"] : blocks[caller_idx]["start"]])
                if not any(
                    kw in between
                    for kw in ("open ", "variable ", "universe ")
                ):
                    fold_into[caller_idx].append(b)
                    to_delete.append((b["start"], b["end"]))
                    single_use_folded += 1

    # Apply folds into callers (from bottom to top so line indices stay valid)
    # Build new lines list
    delete_mask = [False] * len(lines)
    for s, e in to_delete:
        for k in range(s, e):
            delete_mask[k] = True

    insertions: dict[int, list[str]] = {}
    for c_idx, thms in fold_into.items():
        c = blocks[c_idx]
        # Find line with `:= by` in caller
        for k in range(c["start"], c["end"]):
            ln = lines[k]
            m_by = re.match(r"^(.*\:=\s*by)\s*(.*)$", ln)
            if m_by:
                have_lines: list[str] = []
                for tb in thms:
                    sig_s = " ".join(tb["sig_after_name"].split())
                    body_s = tb["raw_body"]
                    if "\n" not in body_s:
                        have_lines.append(f"  have {tb['name']} {sig_s} := {body_s}")
                    else:
                        b_lns = body_s.splitlines()
                        have_lines.append(f"  have {tb['name']} {sig_s} := {b_lns[0]}")
                        for bl in b_lns[1:]:
                            have_lines.append("  " + bl)
                insertions[k] = have_lines
                break

    out_lines: list[str] = []
    for idx, ln in enumerate(lines):
        if delete_mask[idx]:
            continue
        if idx in insertions:
            m_by = re.match(r"^(.*\:=\s*by)\s*(.*)$", ln)
            if m_by and m_by.group(2).strip():
                out_lines.append(m_by.group(1))
                out_lines.extend(insertions[idx])
                out_lines.append("  " + m_by.group(2).strip())
            else:
                out_lines.append(ln)
                out_lines.extend(insertions[idx])
        else:
            out_lines.append(ln)

    out_text = "\n".join(out_lines) + "\n"
    for old_name, new_name in rewrites:
        out_text = re.sub(r"\b" + re.escape(old_name) + r"\b", new_name, out_text)

    out_text = strip_lean_comments_and_blanks(out_text)
    return out_text, {
        "micro_collapses": micro_cnt,
        "dup_decls_removed": dup_removed,
        "thin_wrappers_removed": thin_removed,
        "single_use_folded": single_use_folded,
        "dead_thms_removed": dead_removed,
    }


def run_rh_audit(repo_dir: Path, out_json: Path) -> dict:
    cmd = [str(SBIR_SPINE_EXE), "rh-audit", str(repo_dir), "--out-json", str(out_json)]
    if RH_SPINE_REPORT.exists():
        cmd.extend(["--spine-report", str(RH_SPINE_REPORT)])
    proc = subprocess.run(cmd, capture_output=True, text=True, check=True)
    data = json.loads(out_json.read_text(encoding="utf-8"))
    data["_stdout"] = proc.stdout.strip()
    return data


def consolidate_repo_deep(repo_dir: Path) -> dict:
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
    all_texts: dict[str, str] = {}
    for rel in rel_to_mod:
        txt = (repo_dir / rel).read_text(encoding="utf-8", errors="ignore")
        all_texts[rel] = txt
        for ln in txt.splitlines():
            m = IMPORT_RE.match(ln)
            if m and m.group(2) in mod_to_rel:
                edges[rel].add(mod_to_rel[m.group(2)])

    # Global identifier counts across repo for safe Stage 2 decisions
    global_ident_counts: collections.Counter[str] = collections.Counter()
    for txt in all_texts.values():
        global_ident_counts.update(IDENT_RE.findall(txt))

    # Step 3: Hierarchical subtree chapter merging (level-3 bucket, then greedy small-chapter merge)
    def chapter_bucket(rel: str) -> str:
        parts = PurePosixPath(rel).parts
        if len(parts) >= 3:
            return "/".join(parts[:3])
        return "/".join(parts[:2])

    by_bucket: dict[str, list[str]] = collections.defaultdict(list)
    for rel in sorted(rel_to_mod):
        if rel in KEEP_MODULE_PATH_REL:
            continue
        by_bucket[chapter_bucket(rel)].append(rel)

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

    def try_merge_groups(ga: str, gb: str) -> bool:
        if ga == gb:
            return False
        cycle = any(v != gb and can_reach(v, gb) for v in adj[ga]) or any(
            v != ga and can_reach(v, ga) for v in adj[gb]
        )
        if cycle:
            return False
        members[ga].extend(members[gb])
        del members[gb]
        for m in members[ga]:
            rep[m] = ga
        adj[ga] = (adj[ga] | adj[gb]) - {ga, gb}
        del adj[gb]
        for u in adj:
            if gb in adj[u]:
                adj[u].discard(gb)
                if u != ga:
                    adj[u].add(ga)
        return True

    merges_count = 0
    for _, files in sorted(by_bucket.items()):
        if len(files) < 2:
            continue
        groups = list(files)
        i = 0
        while i < len(groups):
            gi = rep[groups[i]]
            j = i + 1
            while j < len(groups):
                gj = rep[groups[j]]
                if try_merge_groups(gi, gj):
                    merges_count += 1
                    groups.pop(j)
                else:
                    j += 1
            i += 1

    # Second pass: merge tiny sibling chapters (< 5 files) under same level-2 parent (`src/Lib` or `src/New`)
    # targeting ~40-60 total chapters
    by_l2: dict[str, list[str]] = collections.defaultdict(list)
    for gid in sorted(members):
        if gid in KEEP_MODULE_PATH_REL:
            continue
        parts = PurePosixPath(gid).parts
        l2 = "/".join(parts[:2]) if len(parts) >= 2 else parts[0]
        by_l2[l2].append(gid)

    for _, gids in sorted(by_l2.items()):
        small = [g for g in gids if g in members and len(members[g]) < 8]
        i = 0
        while i < len(small):
            gi = rep.get(small[i], small[i])
            if gi not in members:
                i += 1
                continue
            j = i + 1
            while j < len(small):
                gj = rep.get(small[j], small[j])
                if gj not in members:
                    j += 1
                    continue
                if len(members[gi]) + len(members[gj]) <= 40 and try_merge_groups(gi, gj):
                    merges_count += 1
                    small.pop(j)
                else:
                    j += 1
            i += 1

    import_rewrite: dict[str, str] = {}
    for gid, mems in members.items():
        if len(mems) > 1:
            target_mod = rel_to_mod[gid]
            for m in mems:
                import_rewrite[rel_to_mod[m]] = target_mod

    stage1_stats = {
        "deleted_dead_files": deleted_dead_rel,
        "module_merges": merges_count,
        "consolidated_chapters": 0,
        "raw_imports_in_merged": 0,
        "dedup_imports_in_merged": 0,
        "sections_added": 0,
        "common_opens_hoisted": 0,
    }
    stage2_totals = collections.Counter()

    for gid, mems in sorted(members.items()):
        if gid in PROTECTED_FILES_REL:
            continue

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

        member_entries = [(rel_to_mod[m], all_texts[m]) for m in topo_mems]
        internal_mods = {rel_to_mod[m] for m in mems}
        merged_text, m_stats = merge_module_texts(member_entries, internal_mods, import_rewrite)

        if len(mems) > 1:
            stage1_stats["consolidated_chapters"] += 1
            stage1_stats["raw_imports_in_merged"] += m_stats["raw_imports"]
            stage1_stats["dedup_imports_in_merged"] += m_stats["dedup_imports"]
            stage1_stats["sections_added"] += m_stats["sections_added"]
            stage1_stats["common_opens_hoisted"] += m_stats["common_opens_hoisted"]

        final_text, s2_stats = apply_stage2_deep_on_chapter(
            merged_text,
            global_ident_counts,
            is_protected_file=(gid in KEEP_MODULE_PATH_REL),
        )
        for k, v in s2_stats.items():
            stage2_totals[k] += v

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
    print("=== Experiment 1: Deep Stages 1+2+4 on grh-compact ===")
    if GRH_COMPACT_DEEP.exists():
        shutil.rmtree(GRH_COMPACT_DEEP)

    t0 = time.perf_counter()
    shutil.copytree(
        GRH_COMPACT_SRC,
        GRH_COMPACT_DEEP,
        ignore=shutil.ignore_patterns(".lake", ".git"),
    )
    copy_sec = time.perf_counter() - t0
    print(f"Copied grh-compact -> {GRH_COMPACT_DEEP} in {copy_sec:.2f}s")

    protected_before = {rel: sha256_file(GRH_COMPACT_SRC / rel) for rel in PROTECTED_FILES_REL}

    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        before_audit = run_rh_audit(GRH_COMPACT_DEEP, tmp / "before.json")
        t1 = time.perf_counter()
        collapse_stats = consolidate_repo_deep(GRH_COMPACT_DEEP)
        collapse_sec = time.perf_counter() - t1

        protected_ok = all(
            sha256_file(GRH_COMPACT_DEEP / rel) == h for rel, h in protected_before.items()
        )
        if not protected_ok:
            raise RuntimeError("Protected file SHA-256 mismatch!")

        after_audit = run_rh_audit(GRH_COMPACT_DEEP, tmp / "after.json")

    print(
        f"Exp 1 done ({collapse_sec:.2f}s): files {before_audit['total_files']} -> {after_audit['total_files']}, "
        f"lines {before_audit['total_lines']} -> {after_audit['total_lines']}, "
        f"code {before_audit['code_lines']} -> {after_audit['code_lines']}, "
        f"bytes {before_audit['total_bytes']} -> {after_audit['total_bytes']}, "
        f"imports {before_audit['import_lines']} -> {after_audit['import_lines']}"
    )
    return {
        "source_dir": str(GRH_COMPACT_SRC),
        "staging_dir": str(GRH_COMPACT_DEEP),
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
            name = m.group(3).rstrip(".")
            full = ".".join(ns_parts + [name]) if ns_parts and "." not in name else name
            thms.append(full)

    if not thms:
        return True, [], {}

    seen: set[str] = set()
    unique_thms = [t for t in thms if not (t in seen or seen.add(t))][:30]
    probe_lines = [text, ""] + [f"#print axioms {t}" for t in unique_thms]

    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", dir=STAGE12_DEEP_LIVE_DIR, delete=False, encoding="utf-8"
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
    print("=== Experiment 2: Live Stock Lean v4.37.0-rc1 Verification (14 modules -> 5 chapters) ===")
    STAGE12_DEEP_LIVE_DIR.mkdir(parents=True, exist_ok=True)
    env, lean_ver = get_community_lean_env()
    print(f"Lean version: {lean_ver}")

    before_files_info = []
    after_chapters_info = []

    for chapter_name, rel_list in COMMUNITY_RH_CHAPTERS:
        member_entries: list[tuple[str, str]] = []
        chapter_idents: collections.Counter[str] = collections.Counter()
        for rel in rel_list:
            p = COMMUNITY_RH_SRC / rel
            txt = p.read_text(encoding="utf-8", errors="replace")
            chapter_idents.update(IDENT_RE.findall(txt))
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
        final_text, s2_stats = apply_stage2_deep_on_chapter(merged_text, chapter_idents, False)

        out_path = STAGE12_DEEP_LIVE_DIR / chapter_name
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
        "experiment_1_grh_compact_deep": exp1,
        "experiment_2_community_rh_live": exp2,
    }
    REPORT_JSON.parent.mkdir(parents=True, exist_ok=True)
    REPORT_JSON.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"Saved report to {REPORT_JSON}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
