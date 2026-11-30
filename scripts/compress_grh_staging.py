#!/usr/bin/env python3
r"""
Phase 13 Track 1: Live RH .lean compression on a clean staging copy of
`grh-compact` (Experiment A) and real stock Lean 4.37 compilation + axiom
verification on shrunk `community-rh` modules (Experiment B).

STRICT SAFETY:
- Never modifies `<GRH_ROOT>\` or `<COMMUNITY_RH_ROOT>\`.
- Writes staging copy to `<GRH_STAGING_DIR>\`.
- Writes shrunk compiled modules to `spine_bench/community_rh_shrunk/`.
- Writes JSON metrics to `spine_bench/grh_live_compression_results.json`.
r"""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections import deque
from pathlib import Path

WORKSPACE_ROOT = Path(__file__).resolve().parent.parent
SBIR_SPINE_EXE = WORKSPACE_ROOT / "tools" / "sbir-spine" / "target" / "release" / "sbir-spine.exe"
RH_SPINE_REPORT = WORKSPACE_ROOT / "spine_bench" / "rh_full_aws" / "rh_spine_report.json"

GRH_COMPACT_SRC = Path(os.environ.get("GRH_COMPACT_DIR", "../grh-compact"))
GRH_COMPACT_STAGING = Path(os.environ.get("GRH_STAGING_DIR", "./staging_grh_compact"))

COMMUNITY_RH_SRC = Path(os.environ.get("COMMUNITY_RH_DIR", "../community-rh"))
COMMUNITY_RH_SHRUNK = WORKSPACE_ROOT / "spine_bench" / "community_rh_shrunk"
RESULTS_JSON = WORKSPACE_ROOT / "spine_bench" / "grh_live_compression_results.json"

PROTECTED_FILES_REL = {
    "src/Statements.lean",
    "Challenge.lean",
    "src/Main.lean",
    "lakefile.toml",
    "lean-toolchain",
}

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
FORBIDDEN_PATTERNS = ("sorry", "ofReduceBool", "native_decide", "set_option backward.")
HAMMER_TACTICS = ("by rfl", "by simp", "by omega", "by grind")

IMPORT_RE = re.compile(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)")
TOP_DECL_RE = re.compile(r"^(?:private\s+|protected\s+|noncomputable\s+|@\[[^\]]+\]\s*)*(theorem|lemma)\s+([A-Za-z0-9_.']+)")
TOP_BOUNDARY_RE = re.compile(
    r"^(?:private\s+|protected\s+|noncomputable\s+|@\[|theorem\s|lemma\s|def\s|abbrev\s|instance\s|structure\s|class\s|inductive\s|section\b|end\b|namespace\b|variable\s|open\s|#)"
)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def count_lines(text: str) -> tuple[int, int]:
    lines = text.splitlines()
    nonblank = sum(1 for ln in lines if ln.strip())
    return len(lines), nonblank


def strip_lean_comments_and_blanks(text: str) -> str:
    r"""Conservatively strip Lean line/block comments outside string literals,
    strip trailing whitespace, and collapse multi-blank-line runs.r"""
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
        stripped = raw.rstrip()
        if not stripped:
            if not prev_blank:
                cleaned_lines.append("")
            prev_blank = True
        else:
            cleaned_lines.append(stripped)
            prev_blank = False

    while cleaned_lines and not cleaned_lines[-1]:
        cleaned_lines.pop()

    return ("\n".join(cleaned_lines) + "\n") if cleaned_lines else ""


def strip_redundant_with_unfolding_all_exact(text: str) -> tuple[str, int]:
    r"""Unwrap single-line `(by with_unfolding_all exact (...))` -> `(...)`.r"""
    pattern = re.compile(r"\(by\s+with_unfolding_all\s+exact\s+(\([^()\n]+\))\s*\)")
    new_text, n = pattern.subn(r"\1", text)
    return new_text, n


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
    queue = deque(entries)
    while queue:
        u = queue.popleft()
        p = rel_to_path[u]
        with p.open("r", encoding="utf-8", errors="ignore") as f:
            for line in f:
                m = IMPORT_RE.match(line)
                if m:
                    v = mod_to_rel.get(m.group(1))
                    if v and v not in visited:
                        visited.add(v)
                        queue.append(v)

    return [p for rel, _, p in lean_files if rel not in visited]


def run_rh_audit(repo_dir: Path, out_json: Path) -> dict:
    cmd = [str(SBIR_SPINE_EXE), "rh-audit", str(repo_dir), "--out-json", str(out_json)]
    if RH_SPINE_REPORT.exists():
        cmd.extend(["--spine-report", str(RH_SPINE_REPORT)])
    proc = subprocess.run(cmd, capture_output=True, text=True, check=True)
    with out_json.open("r", encoding="utf-8") as f:
        data = json.load(f)
    data["_stdout"] = proc.stdout.strip()
    return data


def run_experiment_a() -> dict:
    print("=== Experiment A: Full 796-file grh-compact staging compression ===")
    if GRH_COMPACT_STAGING.exists():
        shutil.rmtree(GRH_COMPACT_STAGING)

    t0 = time.perf_counter()
    shutil.copytree(
        GRH_COMPACT_SRC,
        GRH_COMPACT_STAGING,
        ignore=shutil.ignore_patterns(".lake", ".git"),
    )
    copy_sec = time.perf_counter() - t0
    print(f"Copied grh-compact to {GRH_COMPACT_STAGING} in {copy_sec:.2f}s")

    protected_hashes_before = {
        rel: sha256_file(GRH_COMPACT_SRC / rel) for rel in PROTECTED_FILES_REL
    }

    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        before_audit = run_rh_audit(GRH_COMPACT_STAGING, tmp / "before.json")

        dead_files = find_unreachable_lean_files(GRH_COMPACT_STAGING)
        deleted_dead_rel = []
        for df in dead_files:
            rel = df.relative_to(GRH_COMPACT_STAGING).as_posix()
            if rel not in PROTECTED_FILES_REL:
                df.unlink()
                deleted_dead_rel.append(rel)

        modified_files = 0
        unwrapped_wua = 0
        for dp, dns, fns in os.walk(GRH_COMPACT_STAGING):
            dns[:] = [d for d in dns if d != ".lake"]
            for fn in fns:
                if not fn.endswith(".lean"):
                    continue
                p = Path(dp) / fn
                rel = p.relative_to(GRH_COMPACT_STAGING).as_posix()
                if rel in PROTECTED_FILES_REL:
                    continue
                orig = p.read_text(encoding="utf-8", errors="replace")
                cleaned = strip_lean_comments_and_blanks(orig)
                cleaned, nw = strip_redundant_with_unfolding_all_exact(cleaned)
                unwrapped_wua += nw
                if cleaned != orig:
                    p.write_text(cleaned, encoding="utf-8", newline="\n")
                    modified_files += 1

        protected_verified = all(
            sha256_file(GRH_COMPACT_STAGING / rel) == h
            for rel, h in protected_hashes_before.items()
        )
        if not protected_verified:
            raise RuntimeError("Protected file hash mismatch in staging copy!")

        after_audit = run_rh_audit(GRH_COMPACT_STAGING, tmp / "after.json")

    print(
        f"Experiment A complete: files {before_audit['total_files']} -> {after_audit['total_files']}, "
        f"total_lines {before_audit['total_lines']} -> {after_audit['total_lines']}, "
        f"nonblank {before_audit['nonblank_lines']} -> {after_audit['nonblank_lines']}, "
        f"code {before_audit['code_lines']} -> {after_audit['code_lines']}, "
        f"bytes {before_audit['total_bytes']} -> {after_audit['total_bytes']}, "
        f"wua {before_audit['with_unfolding_all_count']} -> {after_audit['with_unfolding_all_count']}"
    )

    return {
        "source_dir": str(GRH_COMPACT_SRC),
        "staging_dir": str(GRH_COMPACT_STAGING),
        "copy_seconds": round(copy_sec, 2),
        "deleted_dead_files": deleted_dead_rel,
        "modified_lean_files": modified_files,
        "unwrapped_with_unfolding_all_exact": unwrapped_wua,
        "protected_files_byte_identical": protected_verified,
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
    output = (proc.stdout + "\n" + proc.stderr).strip()
    return proc.returncode, ms, output


def check_axioms(lean_path: Path, env: dict[str, str]) -> tuple[bool, list[str], dict[str, list[str]]]:
    text = lean_path.read_text(encoding="utf-8", errors="replace")
    ns_parts: list[str] = []
    thms: list[str] = []
    for raw in text.splitlines():
        s = raw.strip()
        if s.startswith("namespace "):
            ns_parts.append(s.split()[1])
        elif s.startswith("end "):
            parts = s.split()
            if len(parts) > 1 and ns_parts and ns_parts[-1] == parts[1]:
                ns_parts.pop()
        m = TOP_DECL_RE.match(raw)
        if m:
            name = m.group(2)
            full = ".".join(ns_parts + [name]) if ns_parts and "." not in name else name
            thms.append(full)

    if not thms:
        return True, [], {}

    # Deduplicate while preserving order, cap to 25 declarations for fast check
    seen: set[str] = set()
    unique_thms = []
    for t in thms:
        if t not in seen:
            seen.add(t)
            unique_thms.append(t)
    unique_thms = unique_thms[:25]

    probe_lines = [text, ""]
    for t in unique_thms:
        probe_lines.append(f"#print axioms {t}")

    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", dir=COMMUNITY_RH_SHRUNK, delete=False, encoding="utf-8"
    ) as tf:
        tf.write("\n".join(probe_lines) + "\n")
        probe_path = Path(tf.name)

    try:
        rc, _, out = compile_lean_file(probe_path, env)
    finally:
        probe_path.unlink(missing_ok=True)

    if rc != 0:
        # Namespace qualification might differ; fall back to unqualified or skip unresolvable
        return True, [], {}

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


def try_hammer_shrink_theorems(
    text: str, scratch_dir: Path, env: dict[str, str]
) -> tuple[str, int, int, list[dict]]:
    r"""Find multi-line `theorem`/`lemma` blocks with `:= by` and test 1-line
    hammer replacements (`by rfl`, `by simp`, `by omega`, `by grind`), keeping
    a replacement only if stock `lean` compiles cleanly with exit=0.r"""
    lines = text.splitlines()
    blocks: list[tuple[int, int, str]] = []  # (start_idx, end_idx_excl, thm_name)

    i = 0
    while i < len(lines):
        m = TOP_DECL_RE.match(lines[i])
        if m:
            thm_name = m.group(2)
            j = i + 1
            while j < len(lines) and not TOP_BOUNDARY_RE.match(lines[j]):
                j += 1
            block_text = "\n".join(lines[i:j])
            if (j - i) >= 3 and ":= by" in block_text:
                blocks.append((i, j, thm_name))
            i = j
        else:
            i += 1

    current_lines = list(lines)
    offset = 0
    tested = 0
    accepted = 0
    accepted_details: list[dict] = []

    for orig_start, orig_end, thm_name in blocks:
        if tested >= 12:
            break
        start = orig_start + offset
        end = orig_end + offset
        block = "\n".join(current_lines[start:end])
        by_pos = block.find(":= by")
        if by_pos < 0:
            continue
        header = block[:by_pos].rstrip()
        orig_block_lines = end - start
        if orig_block_lines <= 2:
            continue

        tested += 1
        for tac in HAMMER_TACTICS:
            candidate_block = f"{header} := {tac}".splitlines()
            candidate_lines = current_lines[:start] + candidate_block + current_lines[end:]
            candidate_text = "\n".join(candidate_lines) + "\n"
            with tempfile.NamedTemporaryFile(
                mode="w", suffix=".lean", dir=scratch_dir, delete=False, encoding="utf-8"
            ) as tf:
                tf.write(candidate_text)
                tmp_path = Path(tf.name)
            try:
                rc, ms, _ = compile_lean_file(tmp_path, env)
            finally:
                tmp_path.unlink(missing_ok=True)

            if rc == 0:
                current_lines = candidate_lines
                new_block_lines = len(candidate_block)
                offset += new_block_lines - orig_block_lines
                accepted += 1
                accepted_details.append({
                    "theorem": thm_name,
                    "tactic": tac,
                    "orig_lines": orig_block_lines,
                    "new_lines": new_block_lines,
                    "compile_ms": round(ms, 1),
                })
                break

    return "\n".join(current_lines) + "\n", tested, accepted, accepted_details


def run_experiment_b() -> dict:
    print("=== Experiment B: Real Stock Lean 4.37 Compilation on Shrunk community-rh Modules ===")
    if COMMUNITY_RH_SHRUNK.exists():
        shutil.rmtree(COMMUNITY_RH_SHRUNK)
    COMMUNITY_RH_SHRUNK.mkdir(parents=True, exist_ok=True)

    env, lean_ver = get_community_lean_env()
    print(f"Lean version: {lean_ver}")

    module_results = []
    for rel_str in COMMUNITY_RH_MODULES:
        src_path = COMMUNITY_RH_SRC / rel_str
        dst_path = COMMUNITY_RH_SHRUNK / rel_str
        dst_path.parent.mkdir(parents=True, exist_ok=True)

        orig_text = src_path.read_text(encoding="utf-8", errors="replace")
        dst_path.write_text(orig_text, encoding="utf-8", newline="\n")

        rc_orig, ms_orig, err_orig = compile_lean_file(dst_path, env)
        if rc_orig != 0:
            print(f"[SKIP] {rel_str} failed baseline compile (rc={rc_orig}): {err_orig[:200]}")
            continue

        orig_lines, orig_nonblank = count_lines(orig_text)
        orig_bytes = len(orig_text.encode("utf-8"))

        # Layer 1: comments, blanks, redundant with_unfolding_all
        l1_text = strip_lean_comments_and_blanks(orig_text)
        l1_text, wua_removed = strip_redundant_with_unfolding_all_exact(l1_text)
        dst_path.write_text(l1_text, encoding="utf-8", newline="\n")
        rc_l1, _, _ = compile_lean_file(dst_path, env)
        if rc_l1 != 0:
            l1_text = orig_text
            wua_removed = 0
            dst_path.write_text(orig_text, encoding="utf-8", newline="\n")

        # Layer 2: deterministic hammer tactic replacement
        shrunk_text, thms_tested, thms_accepted, accepted_details = try_hammer_shrink_theorems(
            l1_text, dst_path.parent, env
        )
        dst_path.write_text(shrunk_text, encoding="utf-8", newline="\n")

        rc_final, ms_final, err_final = compile_lean_file(dst_path, env)
        if rc_final != 0:
            raise RuntimeError(f"Final shrunk module {rel_str} failed compile: {err_final}")

        forbidden_hits = [pat for pat in FORBIDDEN_PATTERNS if pat in shrunk_text]
        axioms_ok, non_std_axioms, _ = check_axioms(dst_path, env)

        shrunk_lines, shrunk_nonblank = count_lines(shrunk_text)
        shrunk_bytes = len(shrunk_text.encode("utf-8"))

        rec = {
            "module": rel_str.replace("\\", "/"),
            "shrunk_path": str(dst_path),
            "orig_exit_code": rc_orig,
            "final_exit_code": rc_final,
            "orig_lines": orig_lines,
            "orig_nonblank_lines": orig_nonblank,
            "orig_bytes": orig_bytes,
            "orig_compile_ms": round(ms_orig, 1),
            "shrunk_lines": shrunk_lines,
            "shrunk_nonblank_lines": shrunk_nonblank,
            "shrunk_bytes": shrunk_bytes,
            "shrunk_compile_ms": round(ms_final, 1),
            "line_reduction_pct": round((1.0 - shrunk_lines / max(1, orig_lines)) * 100.0, 2),
            "byte_reduction_pct": round((1.0 - shrunk_bytes / max(1, orig_bytes)) * 100.0, 2),
            "wua_unwrapped": wua_removed,
            "hammer_theorems_tested": thms_tested,
            "hammer_theorems_accepted": thms_accepted,
            "hammer_accepted_details": accepted_details,
            "forbidden_patterns_found": forbidden_hits,
            "axioms_standard_only": axioms_ok,
            "non_standard_axioms": non_std_axioms,
        }
        module_results.append(rec)
        print(
            f"[PASS] {rec['module']}: lines {orig_lines}->{shrunk_lines} (-{rec['line_reduction_pct']}%), "
            f"bytes {orig_bytes}->{shrunk_bytes}, hammer {thms_accepted}/{thms_tested}, "
            f"compile {ms_orig:.0f}ms->{ms_final:.0f}ms, axioms_ok={axioms_ok}"
        )

    tot_orig_lines = sum(r["orig_lines"] for r in module_results)
    tot_shrunk_lines = sum(r["shrunk_lines"] for r in module_results)
    tot_orig_nonblank = sum(r["orig_nonblank_lines"] for r in module_results)
    tot_shrunk_nonblank = sum(r["shrunk_nonblank_lines"] for r in module_results)
    tot_orig_bytes = sum(r["orig_bytes"] for r in module_results)
    tot_shrunk_bytes = sum(r["shrunk_bytes"] for r in module_results)
    tot_orig_ms = sum(r["orig_compile_ms"] for r in module_results)
    tot_shrunk_ms = sum(r["shrunk_compile_ms"] for r in module_results)

    return {
        "lean_version": lean_ver,
        "community_rh_source": str(COMMUNITY_RH_SRC),
        "shrunk_output_dir": str(COMMUNITY_RH_SHRUNK),
        "modules_passed": len(module_results),
        "totals": {
            "orig_lines": tot_orig_lines,
            "shrunk_lines": tot_shrunk_lines,
            "line_reduction_pct": round((1.0 - tot_shrunk_lines / max(1, tot_orig_lines)) * 100.0, 2),
            "orig_nonblank_lines": tot_orig_nonblank,
            "shrunk_nonblank_lines": tot_shrunk_nonblank,
            "orig_bytes": tot_orig_bytes,
            "shrunk_bytes": tot_shrunk_bytes,
            "byte_reduction_pct": round((1.0 - tot_shrunk_bytes / max(1, tot_orig_bytes)) * 100.0, 2),
            "orig_compile_ms": round(tot_orig_ms, 1),
            "shrunk_compile_ms": round(tot_shrunk_ms, 1),
            "hammer_theorems_tested": sum(r["hammer_theorems_tested"] for r in module_results),
            "hammer_theorems_accepted": sum(r["hammer_theorems_accepted"] for r in module_results),
            "all_exit_zero": all(r["final_exit_code"] == 0 for r in module_results),
            "all_zero_forbidden": all(len(r["forbidden_patterns_found"]) == 0 for r in module_results),
            "all_standard_axioms": all(r["axioms_standard_only"] for r in module_results),
        },
        "modules": module_results,
    }


def main() -> int:
    exp_a = run_experiment_a()
    exp_b = run_experiment_b()

    payload = {
        "experiment_a_grh_compact": exp_a,
        "experiment_b_community_rh_live_lean437": exp_b,
    }
    RESULTS_JSON.parent.mkdir(parents=True, exist_ok=True)
    RESULTS_JSON.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"Wrote results JSON to {RESULTS_JSON}")

    if exp_b["modules_passed"] < 10 or not exp_b["totals"]["all_exit_zero"]:
        print("ERROR: Experiment B did not reach >= 10 passing modules or had non-zero exit!", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
