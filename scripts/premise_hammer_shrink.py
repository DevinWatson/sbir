#!/usr/bin/env python3
r"""
Stage 3: Premise-Guided `silicon-hammer-shrink` v2
Live benchmark on all 14 compiled `community-rh` modules using stock Lean
`v4.37.0-rc1` + `sbir-cas.exe hash-sbih` early-cutoff verification.

STRICT SAFETY:
- NEVER modifies `<COMMUNITY_RH_ROOT>\` or `<GRH_ROOT>\`.
- Writes outputs ONLY to `spine_bench/premise_shrink_bench/`.
"""

from __future__ import annotations

import concurrent.futures
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

WORKSPACE_ROOT = Path(__file__).resolve().parent.parent
COMMUNITY_RH_SRC = Path(os.environ.get("COMMUNITY_RH_DIR", "../community-rh"))
SBIR_CAS_EXE = WORKSPACE_ROOT / "tools" / "sbir-cas" / "target" / "release" / "sbir-cas.exe"
OUT_DIR = WORKSPACE_ROOT / "spine_bench" / "premise_shrink_bench"
REPORT_JSON = OUT_DIR / "premise_shrink_report.json"

COMMUNITY_RH_MODULES = [
    r"src\Lemmata\CharpolySmul.lean",
    r"src\Lemmata\ComplementLifts\ComplLift.lean",
    r"src\Lemmata\PosDefOfRealQuadratic\QuadFormRealSmul.lean",
    r"src\Lemmata\MultivariateIntegrals\IntegralMv.lean",
    r"src\Formalism\SharedLemmas\PrecompleteFinite.lean",
    r"src\Formalism\SharedLemmas\CocycleFiniteIndex.lean",
    r"src\Formalism\ZeroFreeRegion\PerronKernelBounds.lean",
    r"src\GroundTheory\HeightsAndTheta\Heights\ComplexAnalyticSets\PSimpleRootBranch.lean",
    r"src\ReciprocityTheory\ReductiveGroups\ArithmeticGeometry\ArithmeticIntersection\CardQuotEqNatAbsNorm.lean",
    r"src\ReciprocityTheory\ReductiveGroups\ArithmeticGeometry\ArakelovVolumes\TrdegPf.lean",
    r"src\CompanionTheory\SpectralGeometry\LocalGlobalProofs\AdelicAnalysis\HaarMeasureProdOfAddGroups.lean",
    r"src\CompanionTheory\SpectralGeometry\LocalGlobalProofs\AdelicAnalysis\ContinuousDensitiesEqOfIntegralsOnCompacts.lean",
    r"src\CompanionTheory\SpectralGeometry\LocalGlobalProofs\AdelicAnalysis\InfiniteProductMultipliable.lean",
    r"src\PositivityTheory\AutomorphicForms\PublishedInputs\BorelInjectivity\EquivariantProjections\ExistsEquivariantProjOfLeSumIrreducible.lean",
]

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_PATTERNS = ("sorry", "ofReduceBool", "native_decide")

IMPORT_RE = re.compile(r"^\s*(?:public\s+|meta\s+)?import\s+([A-Za-z0-9_.]+)")
TOP_DECL_RE = re.compile(
    r"^(\s*)(?:(?:private|protected|noncomputable|scoped|local)\s+|@\[[^\]]+\]\s*)*(theorem|lemma)\s+([A-Za-z0-9_.']+)"
)
TOP_BOUNDARY_RE = re.compile(
    r"^(?:private\s+|protected\s+|noncomputable\s+|scoped\s+|local\s+|@\[|theorem\s|lemma\s|def\s|abbrev\s|instance\s|structure\s|class\s|inductive\s|section\b|end\b|namespace\b|variable\s|open\s|#|/--|/-!|axiom\s|opaque\s|macro\b|syntax\b|elab\b|attribute\b|universe\b|omit\b|include\b)"
)

PLUMBING_EXACT = {
    "Eq", "Eq.refl", "Eq.symm", "Eq.trans", "Eq.mp", "Eq.mpr", "Eq.ndrec", "Eq.rec",
    "HEq", "HEq.refl", "HEq.symm", "HEq.trans", "cast", "congrArg", "congrFun", "congr",
    "propext", "Classical.choice", "Classical.propDecidable", "Quot.sound", "Quot.lift",
    "funext", "id", "Function.comp", "And", "And.intro", "And.left", "And.right",
    "Or", "Or.inl", "Or.inr", "Or.elim", "Not", "True", "True.intro", "False", "False.elim",
    "absurd", "Iff", "Iff.intro", "Iff.mp", "Iff.mpr", "Exists", "Exists.intro",
    "Subtype", "Subtype.mk", "Subtype.val", "Sigma", "Sigma.mk", "Prod", "Prod.mk",
    "Prod.fst", "Prod.snd", "Sum", "Option", "Option.some", "Option.none",
    "Bool", "Bool.true", "Bool.false", "Nat", "Nat.zero", "Nat.succ", "Int",
    "OfNat", "OfNat.ofNat", "OfScientific", "OfScientific.ofScientific",
    "ite", "dite", "cond", "decide", "Decidable.decide", "autoParam", "optParam", "outParam",
    "LE.le", "LT.lt", "GE.ge", "GT.gt", "Ne", "HAdd.hAdd", "HSub.hSub", "HMul.hMul",
    "HDiv.hDiv", "HPow.hPow", "Neg.neg", "Inv.inv", "Coe.coe", "CoeTC.coe", "CoeHTCT.coe",
    "rfl", "simp", "sorryAx",
}
PLUMBING_PREFIXES = (
    "Lean.", "Init.", "Std.", "inst", "Batteries.",
)

MAX_WORKERS = min(6, max(2, (os.cpu_count() or 4) // 2))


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


def compile_lean_file(lean_path: Path, env: dict[str, str], timeout_s: int = 120) -> tuple[int, float, str]:
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            ["lean", str(lean_path)],
            cwd=COMMUNITY_RH_SRC,
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
        ms = (time.perf_counter() - t0) * 1000.0
        output = (proc.stdout + "\n" + proc.stderr).strip()
        return proc.returncode, ms, output
    except subprocess.TimeoutExpired:
        ms = (time.perf_counter() - t0) * 1000.0
        return -1, ms, "TIMEOUT"


def compile_lean_text(text: str, scratch_dir: Path, env: dict[str, str], timeout_s: int = 120) -> tuple[int, float, str]:
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", dir=scratch_dir, delete=False, encoding="utf-8", newline="\n"
    ) as tf:
        tf.write(text)
        tmp_path = Path(tf.name)
    try:
        return compile_lean_file(tmp_path, env, timeout_s=timeout_s)
    finally:
        tmp_path.unlink(missing_ok=True)


def hash_sbih(lean_path: Path) -> dict:
    proc = subprocess.run(
        [str(SBIR_CAS_EXE), "hash-sbih", str(lean_path)],
        capture_output=True,
        text=True,
        check=True,
    )
    return json.loads(proc.stdout)


def count_metrics(text: str) -> dict:
    lines = text.splitlines()
    total_lines = len(lines)
    nonblank_lines = sum(1 for ln in lines if ln.strip())
    code_lines = sum(
        1 for ln in lines
        if ln.strip() and not ln.lstrip().startswith("--")
    )
    byte_count = len(text.encode("utf-8"))
    return {
        "lines": total_lines,
        "nonblank_lines": nonblank_lines,
        "code_lines": code_lines,
        "bytes": byte_count,
    }


def parse_theorems(text: str) -> list[dict]:
    """Parse theorem/lemma blocks with namespace tracking."""
    lines = text.splitlines()
    ns_parts: list[str] = []
    blocks: list[dict] = []
    i = 0
    while i < len(lines):
        s = lines[i].strip()
        if s.startswith("namespace "):
            parts = s.split()
            if len(parts) >= 2:
                ns_parts.append(parts[1])
            i += 1
            continue
        elif s.startswith("end "):
            parts = s.split()
            if len(parts) >= 2 and ns_parts and ns_parts[-1] == parts[1]:
                ns_parts.pop()
            i += 1
            continue

        m = TOP_DECL_RE.match(lines[i])
        if m:
            indent = m.group(1)
            kind = m.group(2)
            short_name = m.group(3)
            full_name = ".".join(ns_parts + [short_name]) if ns_parts and "." not in short_name else short_name
            j = i + 1
            while j < len(lines):
                ln = lines[j]
                if ln.strip() and len(indent) == 0 and TOP_BOUNDARY_RE.match(ln):
                    break
                if ln.strip() and len(indent) > 0:
                    ln_indent = len(ln) - len(ln.lstrip())
                    if ln_indent <= len(indent) and TOP_BOUNDARY_RE.match(ln.lstrip()):
                        break
                j += 1
            blocks.append({
                "start": i,
                "end": j,
                "kind": kind,
                "short_name": short_name,
                "full_name": full_name,
                "indent": indent,
            })
            i = j
        else:
            i += 1
    return blocks


def find_top_level_assign(block_text: str) -> int:
    """Find index of `:=` at paren/bracket/brace depth 0 outside strings/comments."""
    n = len(block_text)
    i = 0
    depth = 0
    in_string = False
    block_comment = 0
    while i < n:
        ch = block_text[i]
        nxt = block_text[i + 1] if i + 1 < n else ""
        if block_comment > 0:
            if ch == "/" and nxt == "-":
                block_comment += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_comment -= 1
                i += 2
            else:
                i += 1
            continue
        if in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                i += 1
            continue
        if ch == '"':
            in_string = True
            i += 1
            continue
        if ch == "/" and nxt == "-":
            block_comment = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and block_text[i] != "\n":
                i += 1
            continue
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":" and nxt == "=":
            return i
        i += 1
    return -1


def filter_premise_name(raw: str) -> str | None:
    if not raw or raw in PLUMBING_EXACT:
        return None
    for pref in PLUMBING_PREFIXES:
        if raw.startswith(pref):
            return None
    if (
        "._proof_" in raw
        or "._match_" in raw
        or ".match_" in raw
        or ".proof_" in raw
        or ".eq_" in raw
        or "._simp_" in raw
        or ".inst" in raw
        or raw.startswith("Mathlib.Tactic.")
        or re.search(r"\.to[A-Z]", raw)
    ):
        return None
    if raw.startswith("_private."):
        idx = raw.find(".0.")
        if idx >= 0:
            raw = raw[idx + 3:]
        else:
            return None
    if raw.startswith("_") or "«" in raw:
        return None
    if raw in PLUMBING_EXACT or raw in {"of_eq_true", "eq_self", "congrFun'", "HSMul.hSMul", "DFunLike.coe", "Subsingleton", "Nontrivial"}:
        return None
    return raw


def extract_premises_lean(text: str, scratch_dir: Path, env: dict[str, str]) -> dict[str, list[str]]:
    """Run a Lean 4 CoreM probe to extract Expr.getUsedConstants for all theorems declared in this file."""
    lines = text.splitlines()
    if lines and lines[0].strip() == "module":
        prefixed = "module\nmeta import Lean\n" + "\n".join(lines[1:])
    else:
        prefixed = "import Lean\n" + text

    probe = """
section PremiseProbe
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for (name, ci) in env.constants.map₂.toList do
    let valOpt : Option Lean.Expr := match ci with
      | .thmInfo v => some v.value
      | .defnInfo v => some v.value
      | _ => none
    if let some val := valOpt then
      let s := name.toString
      if !s.endsWith "._proof_1" then
        let used := val.getUsedConstants.toList.map Lean.Name.toString
        IO.println ("PREMISE_ITEM|" ++ s ++ "|" ++ String.intercalate "," used)
end PremiseProbe
"""
    rc, _, out = compile_lean_text(prefixed + "\n" + probe, scratch_dir, env, timeout_s=120)
    premises_by_const: dict[str, list[str]] = {}
    if rc != 0:
        print(f"  [WARN] Premise probe failed (rc={rc}): {out[:250]}")
        return premises_by_const

    for line in out.splitlines():
        if line.startswith("PREMISE_ITEM|"):
            parts = line.split("|", 2)
            if len(parts) == 3:
                cname, raw_list = parts[1].strip(), parts[2].strip()
                cleaned: list[str] = []
                seen: set[str] = set()
                for item in raw_list.split(","):
                    f = filter_premise_name(item.strip())
                    if f and f != cname and f not in seen:
                        seen.add(f)
                        cleaned.append(f)
                premises_by_const[cname] = cleaned
    return premises_by_const


def match_premises_for_theorem(thm_info: dict, premises_by_const: dict[str, list[str]]) -> list[str]:
    full = thm_info["full_name"]
    short = thm_info["short_name"]
    if full in premises_by_const:
        return premises_by_const[full]
    if short in premises_by_const:
        return premises_by_const[short]
    for k, v in premises_by_const.items():
        if k.endswith("." + full) or k.endswith("." + short):
            return v
    return []


def build_pass_a_candidates(premises: list[str]) -> list[str]:
    """Generate ordered candidate 1-line proof bodies seeded by kernel premises."""
    cands: list[str] = [
        "by rfl",
        "by trivial",
        "by simp",
        "by grind",
        "by ring",
        "by positivity",
        "by fun_prop",
        "by linarith",
        "by nlinarith",
        "by omega",
        "by field_simp; ring",
    ]
    if premises:
        # Prioritize lowercase-tail lemma/theorem names over capitalized Type/Class names
        lemma_premises = [p for p in premises if p.split(".")[-1][:1].islower()]
        ordered = lemma_premises + [p for p in premises if p not in lemma_premises]
        p_full = ordered[:10]
        p_lemmas = lemma_premises[:10] if lemma_premises else p_full
        p_short = []
        seen = set()
        for p in p_lemmas:
            tail = p.split(".")[-1]
            if tail not in seen:
                seen.add(tail)
                p_short.append(tail)

        for plist in ([p_lemmas, p_short, p_full] if p_short != p_lemmas else [p_lemmas, p_full]):
            p_str = ", ".join(plist)
            cands.append(f"by simpa [{p_str}]")
            cands.append(f"by simp [{p_str}]")
            cands.append(f"by grind [{p_str}]")
            cands.append(f"by norm_num [{p_str}]")
            cands.append(f"by aesop (add safe [{p_str}])")
            if len(plist) > 4:
                p4 = ", ".join(plist[:4])
                cands.append(f"by simpa [{p4}]")
                cands.append(f"by simp [{p4}]")
                cands.append(f"by grind [{p4}]")

        if len(p_full) == 1:
            cands.append(f"by exact {p_full[0]}")
            cands.append(f"by simpa using {p_full[0]}")
        else:
            cands.append(f"by simpa using {p_full[0]}")
            cands.append(f"by exact {p_full[0]}")

    # Deduplicate preserving order
    out: list[str] = []
    seen_c: set[str] = set()
    for c in cands:
        if c not in seen_c:
            seen_c.add(c)
            out.append(c)
    return out


def test_candidates_parallel(
    current_lines: list[str],
    start: int,
    end: int,
    header: str,
    orig_block_text: str,
    candidates: list[str],
    scratch_dir: Path,
    env: dict[str, str],
) -> tuple[str | None, list[str] | None]:
    orig_lines = end - start
    orig_bytes = len(orig_block_text.encode("utf-8"))

    # Filter to strictly shorter candidates
    viable: list[tuple[str, list[str]]] = []
    for tac in candidates:
        cand_block_text = f"{header} := {tac}"
        cand_lines = cand_block_text.splitlines()
        if len(cand_lines) < orig_lines or len(cand_block_text.encode("utf-8")) < orig_bytes:
            viable.append((tac, cand_lines))

    if not viable:
        return None, None

    def _check(item: tuple[str, list[str]]) -> tuple[str, list[str], int]:
        tac, cand_lines = item
        full_text = "\n".join(current_lines[:start] + cand_lines + current_lines[end:]) + "\n"
        rc, _, _ = compile_lean_text(full_text, scratch_dir, env, timeout_s=60)
        return tac, cand_lines, rc

    # Test in batches of MAX_WORKERS so we stop early as soon as one passes
    with concurrent.futures.ThreadPoolExecutor(max_workers=MAX_WORKERS) as ex:
        for idx in range(0, len(viable), MAX_WORKERS):
            batch = viable[idx : idx + MAX_WORKERS]
            results = list(ex.map(_check, batch))
            passing = [(tac, cl) for tac, cl, rc in results if rc == 0]
            if passing:
                # Pick shortest by lines then bytes
                passing.sort(key=lambda x: (len(x[1]), sum(len(l) for l in x[1])))
                return passing[0]
    return None, None


def try_pass_b_delta_debug(
    current_lines: list[str],
    start: int,
    end: int,
    scratch_dir: Path,
    env: dict[str, str],
) -> tuple[list[str], list[str]]:
    """Apply compiler-gated tactic-block delta debugging & fusion on a multi-line theorem."""
    block_lines = list(current_lines[start:end])
    edits: list[str] = []

    def _compiles(cand_block: list[str]) -> bool:
        full_text = "\n".join(current_lines[:start] + cand_block + current_lines[end:]) + "\n"
        rc, _, _ = compile_lean_text(full_text, scratch_dir, env, timeout_s=60)
        return rc == 0

    # B1: Fuse consecutive `rw [...]` lines at same indentation
    changed = True
    while changed:
        changed = False
        for k in range(len(block_lines) - 1):
            l1 = block_lines[k]
            l2 = block_lines[k + 1]
            ind1 = len(l1) - len(l1.lstrip())
            ind2 = len(l2) - len(l2.lstrip())
            s1 = l1.strip()
            s2 = l2.strip()
            if ind1 == ind2 and s1.startswith("rw [") and s1.endswith("]") and s2.startswith("rw [") and s2.endswith("]"):
                inner1 = s1[4:-1].strip()
                inner2 = s2[4:-1].strip()
                if inner1 and inner2:
                    fused = (" " * ind1) + f"rw [{inner1}, {inner2}]"
                    cand = block_lines[:k] + [fused] + block_lines[k + 2 :]
                    if _compiles(cand):
                        block_lines = cand
                        edits.append("rw_fuse")
                        changed = True
                        break

    # B2: `have h := expr` + `exact h` -> `exact expr` and `simp [...]` + `exact x` -> `simpa [...] using x`
    changed = True
    while changed:
        changed = False
        for k in range(len(block_lines) - 1):
            l1 = block_lines[k]
            l2 = block_lines[k + 1]
            ind1 = len(l1) - len(l1.lstrip())
            ind2 = len(l2) - len(l2.lstrip())
            s1 = l1.strip()
            s2 = l2.strip()
            if ind1 != ind2:
                continue
            m_have = re.match(r"^have\s+([A-Za-z0-9_']+)\s*:=\s*(.+)$", s1)
            if m_have and s2 == f"exact {m_have.group(1)}":
                cand = block_lines[:k] + [(" " * ind1) + f"exact {m_have.group(2)}"] + block_lines[k + 2 :]
                if _compiles(cand):
                    block_lines = cand
                    edits.append("have_exact_collapse")
                    changed = True
                    break
            m_simp = re.match(r"^simp(\s+\[[^\]]+\])?$", s1)
            m_exact = re.match(r"^exact\s+(.+)$", s2)
            if m_simp and m_exact:
                arg = m_simp.group(1) or ""
                cand = block_lines[:k] + [(" " * ind1) + f"simpa{arg} using {m_exact.group(1)}"] + block_lines[k + 2 :]
                if _compiles(cand):
                    block_lines = cand
                    edits.append("simp_exact_to_simpa")
                    changed = True
                    break

    # B3: Dead-step elimination (drop unused intermediate have/let/show/change/simp/rw lines)
    # Cap attempts per theorem to keep runtime bounded
    dead_prefixes = ("have ", "let ", "show ", "change ", "simp", "rw ")
    idx = 1
    attempts = 0
    while idx < len(block_lines) - 1 and attempts < 18:
        s = block_lines[idx].strip()
        if any(s.startswith(p) for p in dead_prefixes) and not s.endswith(":= by"):
            attempts += 1
            cand = block_lines[:idx] + block_lines[idx + 1 :]
            if _compiles(cand):
                block_lines = cand
                edits.append("dead_step_drop")
                continue
        idx += 1

    return block_lines, edits


def strip_comments_syntax_safe(text: str) -> str:
    """Strip Lean comments outside strings, preserving docstrings or layout if needed, and collapse blanks."""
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

    cleaned: list[str] = []
    prev_blank = True
    for raw in "".join(out).splitlines():
        st = raw.rstrip()
        if not st.strip():
            if not prev_blank:
                cleaned.append("")
                prev_blank = True
        else:
            cleaned.append(st)
            prev_blank = False
    while cleaned and not cleaned[-1].strip():
        cleaned.pop()
    return "\n".join(cleaned) + "\n"


def safe_comment_and_blank_cleanup(
    text: str, scratch_dir: Path, env: dict[str, str]
) -> str:
    """Try full comment+blank strip; if Lean rejects, fall back to safe line-by-line cleanup."""
    full_stripped = strip_comments_syntax_safe(text)
    if full_stripped != text:
        rc, _, _ = compile_lean_text(full_stripped, scratch_dir, env, timeout_s=120)
        if rc == 0:
            return full_stripped

    # Fallback: strip comment-only lines, trailing whitespace, and collapse blank lines
    cleaned: list[str] = []
    prev_blank = True
    for raw in text.splitlines():
        st = raw.rstrip()
        if st.lstrip().startswith("--"):
            continue
        if not st.strip():
            if not prev_blank:
                cleaned.append("")
                prev_blank = True
        else:
            cleaned.append(st)
            prev_blank = False
    while cleaned and not cleaned[-1].strip():
        cleaned.pop()
    fallback = "\n".join(cleaned) + "\n"
    if fallback != text:
        rc, _, _ = compile_lean_text(fallback, scratch_dir, env, timeout_s=120)
        if rc == 0:
            return fallback
    return text


def prune_unused_imports(text: str, scratch_dir: Path, env: dict[str, str]) -> tuple[str, list[str]]:
    lines = text.splitlines()
    pruned: list[str] = []
    i = 0
    while i < len(lines):
        m = IMPORT_RE.match(lines[i])
        if m:
            imp_name = m.group(1)
            cand = lines[:i] + lines[i + 1 :]
            cand_text = "\n".join(cand) + "\n"
            rc, _, _ = compile_lean_text(cand_text, scratch_dir, env, timeout_s=120)
            if rc == 0:
                lines = cand
                pruned.append(imp_name)
                continue
        i += 1
    return "\n".join(lines) + "\n", pruned


def check_axioms(lean_path: Path, env: dict[str, str]) -> tuple[bool, list[str]]:
    text = lean_path.read_text(encoding="utf-8", errors="replace")
    blocks = parse_theorems(text)
    thms = []
    seen = set()
    for b in blocks:
        fn = b["full_name"]
        if fn not in seen:
            seen.add(fn)
            thms.append(fn)
    thms = thms[:30]
    if not thms:
        return True, []

    probe = text + "\n" + "\n".join(f"#print axioms {t}" for t in thms) + "\n"
    rc, _, out = compile_lean_text(probe, lean_path.parent, env, timeout_s=120)
    if rc != 0:
        return False, ["probe_compile_error"]

    non_std: list[str] = []
    for line in out.splitlines():
        if "depends on axioms:" in line:
            _, right = line.split("depends on axioms:", 1)
            axs = [a.strip() for a in right.strip().strip("[]").split(",") if a.strip()]
            for a in axs:
                if a not in STANDARD_AXIOMS and a not in non_std:
                    non_std.append(a)
    return len(non_std) == 0, non_std


def process_module(rel_str: str, env: dict[str, str]) -> dict:
    src_path = COMMUNITY_RH_SRC / rel_str
    dst_path = OUT_DIR / rel_str
    dst_path.parent.mkdir(parents=True, exist_ok=True)

    orig_text = src_path.read_text(encoding="utf-8", errors="replace")
    dst_path.write_text(orig_text, encoding="utf-8", newline="\n")

    rc_orig, ms_orig, err_orig = compile_lean_file(dst_path, env, timeout_s=180)
    if rc_orig != 0:
        raise RuntimeError(f"Baseline compile failed for {rel_str}: {err_orig[:300]}")

    orig_metrics = count_metrics(orig_text)
    orig_sbih = hash_sbih(dst_path)

    # 1. Kernel Premise Extraction
    premises_by_const = extract_premises_lean(orig_text, dst_path.parent, env)
    blocks = parse_theorems(orig_text)
    total_premises_extracted = sum(
        len(match_premises_for_theorem(b, premises_by_const)) for b in blocks
    )

    # 2. Pass A & Pass B on theorems
    current_lines = orig_text.splitlines()
    offset = 0
    pass_a_shrunk = 0
    pass_b_shrunk = 0
    pass_a_details: list[dict] = []
    pass_b_details: list[dict] = []

    for b in blocks:
        start = b["start"] + offset
        end = b["end"] + offset
        block_text = "\n".join(current_lines[start:end])
        assign_pos = find_top_level_assign(block_text)
        if assign_pos < 0:
            continue

        header = block_text[:assign_pos].rstrip()
        orig_block_lines = end - start
        premises = match_premises_for_theorem(b, premises_by_const)

        # Pass A: Premise-seeded 1-liners
        cands = build_pass_a_candidates(premises)
        best_tac, cand_lines = test_candidates_parallel(
            current_lines, start, end, header, block_text, cands, dst_path.parent, env
        )
        if best_tac is not None and cand_lines is not None:
            current_lines = current_lines[:start] + cand_lines + current_lines[end:]
            offset += len(cand_lines) - orig_block_lines
            pass_a_shrunk += 1
            pass_a_details.append({
                "theorem": b["full_name"],
                "tactic": best_tac,
                "premises_count": len(premises),
                "orig_lines": orig_block_lines,
                "new_lines": len(cand_lines),
            })
            continue

        # Pass B: Delta debugging & fusion for multi-line `:= by` blocks
        if orig_block_lines >= 3 and ":= by" in block_text:
            new_block, edits = try_pass_b_delta_debug(
                current_lines, start, end, dst_path.parent, env
            )
            if edits and (len(new_block) < orig_block_lines or len("\n".join(new_block)) < len(block_text)):
                current_lines = current_lines[:start] + new_block + current_lines[end:]
                offset += len(new_block) - orig_block_lines
                pass_b_shrunk += 1
                pass_b_details.append({
                    "theorem": b["full_name"],
                    "edits": edits,
                    "orig_lines": orig_block_lines,
                    "new_lines": len(new_block),
                })

    proof_edited_text = "\n".join(current_lines) + "\n"

    # Syntax-safe comment/blank cleanup (preserves .sbih interface tokens!)
    proof_edited_text = safe_comment_and_blank_cleanup(proof_edited_text, dst_path.parent, env)
    dst_path.write_text(proof_edited_text, encoding="utf-8", newline="\n")

    proof_sbih = hash_sbih(dst_path)
    sbih_preserved_proof_edits = (proof_sbih["sbih_hash"] == orig_sbih["sbih_hash"])

    # Pass C: Unused import pruning
    final_text, pruned_imports = prune_unused_imports(proof_edited_text, dst_path.parent, env)

    # Ensure strictly no bloat vs orig
    final_metrics_cand = count_metrics(final_text)
    if (
        final_metrics_cand["nonblank_lines"] > orig_metrics["nonblank_lines"]
        and final_metrics_cand["bytes"] > orig_metrics["bytes"]
    ):
        final_text = orig_text
        pruned_imports = []

    dst_path.write_text(final_text, encoding="utf-8", newline="\n")
    rc_final, ms_final, err_final = compile_lean_file(dst_path, env, timeout_s=180)
    if rc_final != 0:
        raise RuntimeError(f"Final compile failed for {rel_str}: {err_final[:300]}")

    final_sbih = hash_sbih(dst_path)
    final_metrics = count_metrics(final_text)
    axioms_ok, non_std_axioms = check_axioms(dst_path, env)
    forbidden_hits = [pat for pat in FORBIDDEN_PATTERNS if pat in final_text]

    return {
        "module": rel_str.replace("\\", "/"),
        "shrunk_path": str(dst_path),
        "orig_exit_code": rc_orig,
        "final_exit_code": rc_final,
        "orig": orig_metrics,
        "shrunk": final_metrics,
        "orig_compile_ms": round(ms_orig, 1),
        "shrunk_compile_ms": round(ms_final, 1),
        "line_reduction_pct": round((1.0 - final_metrics["lines"] / max(1, orig_metrics["lines"])) * 100.0, 2),
        "nonblank_reduction_pct": round((1.0 - final_metrics["nonblank_lines"] / max(1, orig_metrics["nonblank_lines"])) * 100.0, 2),
        "byte_reduction_pct": round((1.0 - final_metrics["bytes"] / max(1, orig_metrics["bytes"])) * 100.0, 2),
        "theorems_total": len(blocks),
        "premises_extracted": total_premises_extracted,
        "theorems_shrunk_pass_a": pass_a_shrunk,
        "theorems_shrunk_pass_b": pass_b_shrunk,
        "pass_a_details": pass_a_details,
        "pass_b_details": pass_b_details,
        "pruned_imports": pruned_imports,
        "orig_sbih_hash": orig_sbih["sbih_hash"],
        "proof_edit_sbih_hash": proof_sbih["sbih_hash"],
        "final_sbih_hash": final_sbih["sbih_hash"],
        "sbih_preserved_on_proof_edits": sbih_preserved_proof_edits,
        "axioms_standard_only": axioms_ok,
        "non_standard_axioms": non_std_axioms,
        "forbidden_patterns_found": forbidden_hits,
    }


def main() -> int:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    env, lean_ver = get_community_lean_env()
    print(f"Lean version: {lean_ver}")
    print(f"Max parallel workers: {MAX_WORKERS}")

    results: list[dict] = []
    t_start = time.perf_counter()

    for rel_str in COMMUNITY_RH_MODULES:
        rec = process_module(rel_str, env)
        results.append(rec)
        print(
            f"[PASS] {rec['module']}: "
            f"lines {rec['orig']['lines']}->{rec['shrunk']['lines']} (-{rec['line_reduction_pct']}%), "
            f"nonblank {rec['orig']['nonblank_lines']}->{rec['shrunk']['nonblank_lines']} (-{rec['nonblank_reduction_pct']}%), "
            f"bytes {rec['orig']['bytes']}->{rec['shrunk']['bytes']} (-{rec['byte_reduction_pct']}%), "
            f"PassA={rec['theorems_shrunk_pass_a']}, PassB={rec['theorems_shrunk_pass_b']}, "
            f"pruned_imports={len(rec['pruned_imports'])}, sbih_ok={rec['sbih_preserved_on_proof_edits']}, "
            f"axioms_ok={rec['axioms_standard_only']}",
            flush=True,
        )

    total_wall_s = round(time.perf_counter() - t_start, 2)

    agg_orig_lines = sum(r["orig"]["lines"] for r in results)
    agg_shrunk_lines = sum(r["shrunk"]["lines"] for r in results)
    agg_orig_nonblank = sum(r["orig"]["nonblank_lines"] for r in results)
    agg_shrunk_nonblank = sum(r["shrunk"]["nonblank_lines"] for r in results)
    agg_orig_code = sum(r["orig"]["code_lines"] for r in results)
    agg_shrunk_code = sum(r["shrunk"]["code_lines"] for r in results)
    agg_orig_bytes = sum(r["orig"]["bytes"] for r in results)
    agg_shrunk_bytes = sum(r["shrunk"]["bytes"] for r in results)
    agg_orig_ms = sum(r["orig_compile_ms"] for r in results)
    agg_shrunk_ms = sum(r["shrunk_compile_ms"] for r in results)
    agg_thms = sum(r["theorems_total"] for r in results)
    agg_premises = sum(r["premises_extracted"] for r in results)
    agg_pass_a = sum(r["theorems_shrunk_pass_a"] for r in results)
    agg_pass_b = sum(r["theorems_shrunk_pass_b"] for r in results)
    agg_pruned_imports = sum(len(r["pruned_imports"]) for r in results)
    sbih_preserved_count = sum(1 for r in results if r["sbih_preserved_on_proof_edits"])

    report = {
        "lean_version": lean_ver,
        "modules_count": len(results),
        "all_compiled": all(r["final_exit_code"] == 0 for r in results),
        "all_axioms_standard": all(r["axioms_standard_only"] for r in results),
        "all_zero_forbidden": all(len(r["forbidden_patterns_found"]) == 0 for r in results),
        "sbih_preserved_on_proof_edits_count": sbih_preserved_count,
        "sbih_preservation_rate_pct": round((sbih_preserved_count / max(1, len(results))) * 100.0, 2),
        "total_wall_seconds": total_wall_s,
        "aggregate": {
            "orig_lines": agg_orig_lines,
            "shrunk_lines": agg_shrunk_lines,
            "line_reduction_pct": round((1.0 - agg_shrunk_lines / max(1, agg_orig_lines)) * 100.0, 2),
            "orig_nonblank_lines": agg_orig_nonblank,
            "shrunk_nonblank_lines": agg_shrunk_nonblank,
            "nonblank_reduction_pct": round((1.0 - agg_shrunk_nonblank / max(1, agg_orig_nonblank)) * 100.0, 2),
            "orig_code_lines": agg_orig_code,
            "shrunk_code_lines": agg_shrunk_code,
            "code_reduction_pct": round((1.0 - agg_shrunk_code / max(1, agg_orig_code)) * 100.0, 2),
            "orig_bytes": agg_orig_bytes,
            "shrunk_bytes": agg_shrunk_bytes,
            "byte_reduction_pct": round((1.0 - agg_shrunk_bytes / max(1, agg_orig_bytes)) * 100.0, 2),
            "orig_compile_ms": round(agg_orig_ms, 1),
            "shrunk_compile_ms": round(agg_shrunk_ms, 1),
            "theorems_total": agg_thms,
            "premises_extracted": agg_premises,
            "theorems_shrunk_pass_a": agg_pass_a,
            "theorems_shrunk_pass_b": agg_pass_b,
            "pruned_imports": agg_pruned_imports,
        },
        "modules": results,
    }

    REPORT_JSON.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print("\n=== AGGREGATE ===")
    print(json.dumps(report["aggregate"], indent=2))
    print(f"sbih_preserved: {sbih_preserved_count}/{len(results)} ({report['sbih_preservation_rate_pct']}%)")
    print(f"Report written to {REPORT_JSON}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
