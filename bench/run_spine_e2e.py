#!/usr/bin/env python3
"""
End-to-End Proof-Spine Collapse Benchmark & Stock Lean 4.37 Verification Suite.

Runs and verifies three benchmarks:
  - Benchmark A: AiSlopDemo.lean (1,000+ lines of compiling AI slop -> minimal Lean 4.37 spine)
  - Benchmark B: 150 real Lean 4.37 Init .sbir certificates (init_corpus_out/*.sbir)
  - Benchmark C: 10,000-line synthetic AI-slop NDJSON stress test -> minimal Lean 4.37 spine

Outputs machine-readable results to spine_bench/e2e_results.json.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
SPINE_BIN = REPO_ROOT / "tools" / "sbir-spine" / "target" / "release" / "sbir-spine.exe"
SBIR_CLI = REPO_ROOT / "checker" / "target" / "release" / "sbir-cli.exe"
SBIR_C99 = REPO_ROOT / "checker" / "sbir-c99" / "build" / "sbir_micro_gcc.exe"
AI_SLOP_LEAN = REPO_ROOT / "lean" / "SiliconIR" / "Examples" / "AiSlopDemo.lean"
SPINE_BENCH_DIR = REPO_ROOT / "spine_bench"
INIT_CORPUS_DIR = REPO_ROOT / "init_corpus_out"
GPU_RESULTS_JSON = REPO_ROOT / "bench" / "spine_gpu_results.json"

FORBIDDEN_AXIOMS = (
    "sorryAx",
    "Lean.ofReduceBool",
    "ofReduceBool",
    "Lean.trustCompiler",
    "trustCompiler",
    "native_decide",
)

DECL_RE = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(?:theorem|def|lemma|axiom|inductive|structure|abbrev)\s+"
)


def run_cmd(
    cmd: list[str],
    cwd: Path = REPO_ROOT,
    timeout: int = 300,
) -> tuple[int, str, str, float]:
    t0 = time.perf_counter()
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
    )
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    return proc.returncode, proc.stdout, proc.stderr, elapsed_ms


def count_lean_metrics(path: Path) -> dict[str, int]:
    text = path.read_text(encoding="utf-8")
    lines = text.splitlines()
    decls = sum(1 for line in lines if DECL_RE.match(line))
    return {
        "lines": len(lines),
        "bytes": path.stat().st_size,
        "decls": decls,
    }


def check_lean_axioms(lean_file: Path, theorem_name: str, audit_file: Path) -> dict[str, Any]:
    src = lean_file.read_text(encoding="utf-8")
    audit_src = f"{src}\n\n#print axioms {theorem_name}\n"
    audit_file.write_text(audit_src, encoding="utf-8")
    rc, out, err, ms = run_cmd(["lake", "env", "lean", str(audit_file)])
    combined = out + "\n" + err
    found_forbidden = [ax for ax in FORBIDDEN_AXIOMS if ax in combined]
    return {
        "exit_code": rc,
        "elapsed_ms": round(ms, 2),
        "forbidden_axioms_found": found_forbidden,
        "passed": rc == 0 and len(found_forbidden) == 0,
        "output": combined.strip(),
    }


def check_lean_type_identity(
    collapsed_lean: Path,
    orig_module: str,
    theorem_name: str,
    typecheck_file: Path,
) -> dict[str, Any]:
    lines = collapsed_lean.read_text(encoding="utf-8").splitlines()
    body_lines = [ln for ln in lines if not ln.strip().startswith("import ")]
    body = "\n".join(body_lines)
    check_src = (
        f"import {orig_module}\n\n"
        f"namespace CollapsedTypeAudit\n"
        f"{body}\n"
        f"end CollapsedTypeAudit\n\n"
        f"private def _sbirSameType {{α : Sort u}} (_ : α) (_ : α) : PUnit := PUnit.unit\n"
        f"#check _sbirSameType (@{theorem_name}) (@CollapsedTypeAudit.{theorem_name})\n"
    )
    typecheck_file.write_text(check_src, encoding="utf-8")
    rc, out, err, ms = run_cmd(["lake", "env", "lean", str(typecheck_file)])
    return {
        "exit_code": rc,
        "elapsed_ms": round(ms, 2),
        "passed": rc == 0,
        "output": (out + "\n" + err).strip(),
    }


def run_benchmark_a() -> dict[str, Any]:
    print("[Benchmark A] AiSlopDemo.lean -> sbir-spine collapse -> stock Lean 4.37")
    ai_slop_ndjson = SPINE_BENCH_DIR / "ai_slop.ndjson"
    if not AI_SLOP_LEAN.exists():
        raise FileNotFoundError(f"Missing {AI_SLOP_LEAN}")
    if not ai_slop_ndjson.exists():
        raise FileNotFoundError(f"Missing {ai_slop_ndjson}")

    before_metrics = count_lean_metrics(AI_SLOP_LEAN)
    rc_orig, out_orig, err_orig, orig_lean_ms = run_cmd(
        ["lake", "env", "lean", str(AI_SLOP_LEAN)]
    )
    if rc_orig != 0:
        raise RuntimeError(f"Original AiSlopDemo.lean failed:\n{out_orig}\n{err_orig}")

    out_lean = SPINE_BENCH_DIR / "AiSlopCollapsed.lean"
    out_plan = SPINE_BENCH_DIR / "ai_slop_plan.json"
    out_report = SPINE_BENCH_DIR / "ai_slop_report.json"
    out_sbir = SPINE_BENCH_DIR / "ai_slop_collapsed.sbir"

    root_name = "SiliconIR.Examples.AiSlop.headline_theorem"
    cmd = [
        str(SPINE_BIN),
        "collapse",
        str(ai_slop_ndjson),
        "--roots",
        root_name,
        "--out-lean",
        str(out_lean),
        "--out-plan",
        str(out_plan),
        "--report",
        str(out_report),
    ]
    # Include --out-sbir if supported by sbir-spine CLI
    rc_help, help_out, _, _ = run_cmd([str(SPINE_BIN), "collapse", "--help"])
    if rc_help == 0 and "--out-sbir" in help_out:
        cmd.extend(["--out-sbir", str(out_sbir)])

    rc_col, out_col, err_col, collapse_ms = run_cmd(cmd)
    if rc_col != 0:
        raise RuntimeError(f"sbir-spine collapse failed:\n{out_col}\n{err_col}")

    after_metrics = count_lean_metrics(out_lean)
    rc_after, out_after, err_after, collapsed_lean_ms = run_cmd(
        ["lake", "env", "lean", str(out_lean)]
    )
    if rc_after != 0:
        raise RuntimeError(
            f"Collapsed AiSlopCollapsed.lean failed stock Lean 4.37:\n{out_after}\n{err_after}"
        )

    axiom_audit = check_lean_axioms(
        out_lean, root_name, SPINE_BENCH_DIR / "AiSlopAxiomAudit.lean"
    )
    type_audit = check_lean_type_identity(
        out_lean,
        "SiliconIR.Examples.AiSlopDemo",
        root_name,
        SPINE_BENCH_DIR / "AiSlopTypeAudit.lean",
    )

    report_data = json.loads(out_report.read_text(encoding="utf-8")) if out_report.exists() else {}

    passed = axiom_audit["passed"] and type_audit["passed"]
    result = {
        "passed": passed,
        "before": {
            **before_metrics,
            "ndjson_lines": len(ai_slop_ndjson.read_text(encoding="utf-8").splitlines()),
            "ndjson_bytes": ai_slop_ndjson.stat().st_size,
            "lean_check_ms": round(orig_lean_ms, 2),
        },
        "after": {
            **after_metrics,
            "lean_check_ms": round(collapsed_lean_ms, 2),
        },
        "collapse_wall_ms": round(collapse_ms, 2),
        "report": report_data,
        "axiom_audit": axiom_audit,
        "type_identity_audit": type_audit,
    }
    print(
        f"  [Benchmark A] lines: {before_metrics['lines']} -> {after_metrics['lines']}, "
        f"bytes: {before_metrics['bytes']} -> {after_metrics['bytes']}, "
        f"decls: {before_metrics['decls']} -> {after_metrics['decls']}, "
        f"collapse: {collapse_ms:.1f} ms, passed={passed}"
    )
    return result


def run_benchmark_b() -> dict[str, Any]:
    print("[Benchmark B] 150 Lean 4.37 Init .sbir certificates -> collapse & re-verify")
    sbir_files = sorted(INIT_CORPUS_DIR.glob("*.sbir"))
    if len(sbir_files) != 150:
        raise RuntimeError(f"Expected 150 .sbir files in {INIT_CORPUS_DIR}, found {len(sbir_files)}")

    out_dir = SPINE_BENCH_DIR / "init_collapsed"
    out_dir.mkdir(parents=True, exist_ok=True)

    bytes_before = 0
    bytes_after = 0
    collapse_ms_total = 0.0
    cli_pass = 0
    c99_pass = 0
    failures: list[dict[str, Any]] = []

    for f in sbir_files:
        bytes_before += f.stat().st_size
        out_f = out_dir / f.name
        rc, out, err, ms = run_cmd(
            [str(SPINE_BIN), "collapse", str(f), "--out-sbir", str(out_f)]
        )
        collapse_ms_total += ms
        if rc != 0 or not out_f.exists():
            failures.append({"file": f.name, "stage": "collapse", "rc": rc, "err": err.strip()})
            continue

        bytes_after += out_f.stat().st_size

        rc_cli, _, err_cli, _ = run_cmd([str(SBIR_CLI), "verify", str(out_f)])
        if rc_cli == 0:
            cli_pass += 1
        else:
            failures.append({"file": f.name, "stage": "sbir-cli", "rc": rc_cli, "err": err_cli.strip()})

        if SBIR_C99.exists():
            rc_c99, _, err_c99, _ = run_cmd([str(SBIR_C99), str(out_f)])
            if rc_c99 == 0:
                c99_pass += 1
            else:
                failures.append({"file": f.name, "stage": "sbir_micro_gcc", "rc": rc_c99, "err": err_c99.strip()})

    certs_per_sec = (len(sbir_files) / (collapse_ms_total / 1000.0)) if collapse_ms_total > 0 else 0.0
    reduction_pct = ((bytes_before - bytes_after) / bytes_before * 100.0) if bytes_before > 0 else 0.0
    passed = len(failures) == 0 and cli_pass == 150 and (not SBIR_C99.exists() or c99_pass == 150)

    result = {
        "passed": passed,
        "total_certs": len(sbir_files),
        "bytes_before": bytes_before,
        "bytes_after": bytes_after,
        "bytes_saved": bytes_before - bytes_after,
        "reduction_pct": round(reduction_pct, 2),
        "collapse_total_ms": round(collapse_ms_total, 2),
        "certs_per_sec": round(certs_per_sec, 2),
        "sbir_cli_accept": cli_pass,
        "sbir_c99_accept": c99_pass if SBIR_C99.exists() else None,
        "failures": failures,
    }
    print(
        f"  [Benchmark B] {bytes_before} B -> {bytes_after} B ({reduction_pct:.2f}% saved), "
        f"{certs_per_sec:.1f} certs/s, sbir-cli={cli_pass}/150, c99={c99_pass}/150"
    )
    return result


def generate_slop_10k_ndjson(out_path: Path) -> dict[str, int]:
    """Generate a >= 10,000-line synthetic AI-slop NDJSON proof with all 5 pathologies."""
    lines: list[str] = [json.dumps({"meta": {"format": "lean4export", "version": "3.1.0"}})]

    next_in = 1
    next_il = 1
    next_ie = 1
    names: dict[str, int] = {}

    def intern_name(full: str) -> int:
        nonlocal next_in
        if full in names:
            return names[full]
        parts = full.split(".")
        pre = 0
        for p in parts:
            key = f"{pre}:{p}"
            if key not in names:
                nid = next_in
                next_in += 1
                lines.append(json.dumps({"in": nid, "str": {"pre": pre, "str": p}}))
                names[key] = nid
            pre = names[key]
        names[full] = pre
        return pre

    def add_il(obj: dict[str, Any]) -> int:
        nonlocal next_il
        lid = next_il
        next_il += 1
        lines.append(json.dumps({"il": lid, **obj}))
        return lid

    def add_ie(obj: dict[str, Any]) -> int:
        nonlocal next_ie
        eid = next_ie
        next_ie += 1
        lines.append(json.dumps({"ie": eid, **obj}))
        return eid

    # Level 0 (implicit) and Level param u
    u_name = intern_name("u")
    u_lvl = add_il({"param": u_name})

    # Built-in Init names & expressions
    n_eq = intern_name("Eq")
    n_eq_refl = intern_name("Eq.refl")
    n_eq_symm = intern_name("Eq.symm")
    n_eq_trans = intern_name("Eq.trans")
    n_id = intern_name("id")
    n_p = intern_name("P")
    n_q = intern_name("Q")
    n_a = intern_name("a")
    n_x = intern_name("x")
    n_h1 = intern_name("h1")
    n_h2 = intern_name("h2")
    n_hx = intern_name("hx")

    sort_prop = add_ie({"sort": 0})
    sort_u = add_ie({"sort": u_lvl})
    bvar0 = add_ie({"bvar": 0})
    bvar1 = add_ie({"bvar": 1})
    bvar2 = add_ie({"bvar": 2})

    # Poly id target: ∀ {P : Prop}, P → P
    imp_p_p = add_ie({"forallE": {"name": n_h1, "type": bvar0, "body": bvar1, "binderInfo": "default"}})
    prop_id_ty = add_ie({"forallE": {"name": n_p, "type": sort_prop, "body": imp_p_p, "binderInfo": "implicit"}})
    lam_p_id = add_ie({"lam": {"name": n_h1, "type": bvar0, "body": bvar0, "binderInfo": "default"}})
    prop_id_val = add_ie({"lam": {"name": n_p, "type": sort_prop, "body": lam_p_id, "binderInfo": "implicit"}})

    # Two-hyp target: ∀ (P Q : Prop), P → Q → P
    ty_pq_p_1 = add_ie({"forallE": {"name": n_h2, "type": bvar1, "body": bvar1, "binderInfo": "default"}})
    ty_pq_p_2 = add_ie({"forallE": {"name": n_h1, "type": bvar1, "body": ty_pq_p_1, "binderInfo": "default"}})
    ty_pq_p_3 = add_ie({"forallE": {"name": n_q, "type": sort_prop, "body": ty_pq_p_2, "binderInfo": "default"}})
    ty_pq_p = add_ie({"forallE": {"name": n_p, "type": sort_prop, "body": ty_pq_p_3, "binderInfo": "default"}})

    val_pq_p_1 = add_ie({"lam": {"name": n_h2, "type": bvar1, "body": bvar1, "binderInfo": "default"}})
    val_pq_p_2 = add_ie({"lam": {"name": n_h1, "type": bvar1, "body": val_pq_p_1, "binderInfo": "default"}})
    val_pq_p_3 = add_ie({"lam": {"name": n_q, "type": sort_prop, "body": val_pq_p_2, "binderInfo": "default"}})
    val_pq_p = add_ie({"lam": {"name": n_p, "type": sort_prop, "body": val_pq_p_3, "binderInfo": "default"}})

    # Swapped hyp target: ∀ (P Q : Prop), Q → P → P
    ty_qp_p_1 = add_ie({"forallE": {"name": n_h1, "type": bvar2, "body": bvar2, "binderInfo": "default"}})
    ty_qp_p_2 = add_ie({"forallE": {"name": n_h2, "type": bvar0, "body": ty_qp_p_1, "binderInfo": "default"}})
    ty_qp_p_3 = add_ie({"forallE": {"name": n_q, "type": sort_prop, "body": ty_qp_p_2, "binderInfo": "default"}})
    ty_qp_p = add_ie({"forallE": {"name": n_p, "type": sort_prop, "body": ty_qp_p_3, "binderInfo": "default"}})

    val_qp_p_1 = add_ie({"lam": {"name": n_h1, "type": bvar2, "body": bvar0, "binderInfo": "default"}})
    val_qp_p_2 = add_ie({"lam": {"name": n_h2, "type": bvar0, "body": val_qp_p_1, "binderInfo": "default"}})
    val_qp_p_3 = add_ie({"lam": {"name": n_q, "type": sort_prop, "body": val_qp_p_2, "binderInfo": "default"}})
    val_qp_p = add_ie({"lam": {"name": n_p, "type": sort_prop, "body": val_qp_p_3, "binderInfo": "default"}})

    id_const = add_ie({"const": {"name": n_id, "levelParams": [0]}})

    decl_count = 0

    # 1. Dead unreachable cone (1,200 dead theorems with bloated id chains)
    for i in range(1200):
        dn = intern_name(f"Slop10k.dead_lemma_{i:04d}")
        cur_val = bvar0
        # Add 3 id wrappers per dead lemma to pad expressions & lines
        for _ in range(3):
            app1 = add_ie({"app": {"fn": id_const, "arg": bvar1}})
            cur_val = add_ie({"app": {"fn": app1, "arg": cur_val}})
        lam1 = add_ie({"lam": {"name": n_h1, "type": bvar0, "body": cur_val, "binderInfo": "default"}})
        lam2 = add_ie({"lam": {"name": n_p, "type": sort_prop, "body": lam1, "binderInfo": "implicit"}})
        lines.append(json.dumps({"thm": {"name": dn, "levelParams": [], "type": prop_id_ty, "value": lam2}}))
        decl_count += 1

    # 2. Cross-name semantic duplicates + hyp-perm duplicates (400 theorems)
    for i in range(200):
        dn_a = intern_name(f"Slop10k.dup_canon_{i:04d}")
        lines.append(json.dumps({"thm": {"name": dn_a, "levelParams": [], "type": ty_pq_p, "value": val_pq_p}}))
        dn_b = intern_name(f"Slop10k.dup_perm_{i:04d}")
        lines.append(json.dumps({"thm": {"name": dn_b, "levelParams": [], "type": ty_qp_p, "value": val_qp_p}}))
        decl_count += 2

    # 3. Single-use glue chain (400 sequential steps -> slop_10k_root)
    prev_name = None
    for i in range(400):
        step_name = f"Slop10k.glue_step_{i:04d}" if i < 399 else "Slop10k.slop_10k_root"
        sn = intern_name(step_name)
        if prev_name is None:
            # Base step: ∀ (P : Prop), P → P with id-wrapped proof
            cur = bvar0
            for _ in range(4):
                app1 = add_ie({"app": {"fn": id_const, "arg": bvar1}})
                cur = add_ie({"app": {"fn": app1, "arg": cur}})
            lam1 = add_ie({"lam": {"name": n_h1, "type": bvar0, "body": cur, "binderInfo": "default"}})
            lam2 = add_ie({"lam": {"name": n_p, "type": sort_prop, "body": lam1, "binderInfo": "implicit"}})
            lines.append(json.dumps({"thm": {"name": sn, "levelParams": [], "type": prop_id_ty, "value": lam2}}))
        else:
            pn = intern_name(prev_name)
            pconst = add_ie({"const": {"name": pn, "levelParams": []}})
            papp1 = add_ie({"app": {"fn": pconst, "arg": bvar1}})
            papp2 = add_ie({"app": {"fn": papp1, "arg": bvar0}})
            # Wrap with id
            id1 = add_ie({"app": {"fn": id_const, "arg": bvar1}})
            id2 = add_ie({"app": {"fn": id1, "arg": papp2}})
            lam1 = add_ie({"lam": {"name": n_h1, "type": bvar0, "body": id2, "binderInfo": "default"}})
            lam2 = add_ie({"lam": {"name": n_p, "type": sort_prop, "body": lam1, "binderInfo": "implicit"}})
            lines.append(json.dumps({"thm": {"name": sn, "levelParams": [], "type": prop_id_ty, "value": lam2}}))
        prev_name = step_name
        decl_count += 1

    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return {
        "lines": len(lines),
        "bytes": out_path.stat().st_size,
        "decls": decl_count,
    }


def run_benchmark_c() -> dict[str, Any]:
    print("[Benchmark C] 10,000-line synthetic AI-slop NDJSON stress test")
    slop_ndjson = SPINE_BENCH_DIR / "slop_10k.ndjson"
    before_ndjson = generate_slop_10k_ndjson(slop_ndjson)
    if before_ndjson["lines"] < 10000:
        raise RuntimeError(f"Expected >= 10,000 lines, got {before_ndjson['lines']}")

    out_lean = SPINE_BENCH_DIR / "Slop10kCollapsed.lean"
    out_plan = SPINE_BENCH_DIR / "slop_10k_plan.json"
    out_report = SPINE_BENCH_DIR / "slop_10k_report.json"
    root_name = "Slop10k.slop_10k_root"

    rc_col, out_col, err_col, collapse_ms = run_cmd([
        str(SPINE_BIN),
        "collapse",
        str(slop_ndjson),
        "--roots",
        root_name,
        "--out-lean",
        str(out_lean),
        "--out-plan",
        str(out_plan),
        "--report",
        str(out_report),
    ])
    if rc_col != 0:
        raise RuntimeError(f"sbir-spine collapse failed on slop_10k.ndjson:\n{out_col}\n{err_col}")

    after_metrics = count_lean_metrics(out_lean)
    rc_lean, out_lean_stdout, err_lean_stderr, lean_ms = run_cmd(
        ["lake", "env", "lean", str(out_lean)]
    )
    if rc_lean != 0:
        raise RuntimeError(f"Slop10kCollapsed.lean failed stock Lean 4.37:\n{out_lean_stdout}\n{err_lean_stderr}")

    axiom_audit = check_lean_axioms(
        out_lean, root_name, SPINE_BENCH_DIR / "Slop10kAxiomAudit.lean"
    )
    report_data = json.loads(out_report.read_text(encoding="utf-8")) if out_report.exists() else {}
    passed = axiom_audit["passed"]

    result = {
        "passed": passed,
        "before": before_ndjson,
        "after": {
            **after_metrics,
            "lean_check_ms": round(lean_ms, 2),
        },
        "collapse_wall_ms": round(collapse_ms, 2),
        "report": report_data,
        "axiom_audit": axiom_audit,
    }
    print(
        f"  [Benchmark C] NDJSON {before_ndjson['lines']} lines ({before_ndjson['decls']} decls) "
        f"-> Lean {after_metrics['lines']} lines ({after_metrics['decls']} decls), "
        f"collapse: {collapse_ms:.1f} ms, Lean check: {lean_ms:.1f} ms, passed={passed}"
    )
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description="End-to-end SBIR proof-spine benchmark")
    parser.add_argument("--only", choices=["a", "b", "c"], help="Run a single benchmark")
    args = parser.parse_args()

    SPINE_BENCH_DIR.mkdir(parents=True, exist_ok=True)
    if not SPINE_BIN.exists():
        print(f"ERROR: Missing {SPINE_BIN}", file=sys.stderr)
        return 2
    if not SBIR_CLI.exists():
        print(f"ERROR: Missing {SBIR_CLI}", file=sys.stderr)
        return 2

    results: dict[str, Any] = {
        "schema_version": 1,
        "benchmarks": {},
    }

    all_passed = True
    if args.only in (None, "a"):
        res_a = run_benchmark_a()
        results["benchmarks"]["A_ai_slop_demo"] = res_a
        all_passed = all_passed and res_a["passed"]

    if args.only in (None, "b"):
        res_b = run_benchmark_b()
        results["benchmarks"]["B_init_150_sbir"] = res_b
        all_passed = all_passed and res_b["passed"]

    if args.only in (None, "c"):
        res_c = run_benchmark_c()
        results["benchmarks"]["C_synthetic_10k_slop"] = res_c
        all_passed = all_passed and res_c["passed"]

    if GPU_RESULTS_JSON.exists():
        results["gpu_spine_results"] = json.loads(GPU_RESULTS_JSON.read_text(encoding="utf-8"))

    results["all_passed"] = all_passed
    out_json = SPINE_BENCH_DIR / "e2e_results.json"
    out_json.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_json} (all_passed={all_passed})")
    return 0 if all_passed else 1


if __name__ == "__main__":
    sys.exit(main())
