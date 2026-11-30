#!/usr/bin/env python3
"""
End-to-End Hammer Shrink Benchmark & Stock Lean 4.37 Verification Suite.

Runs `silicon-hammer-shrink.exe` on:
  (a) SiliconIR.Examples.HammerSlopDemo -> spine_bench/HammerSlopShrunk.lean
  (b) SiliconIR.Verify.LevelSoundness   -> spine_bench/LevelSoundnessShrunk.lean

For BOTH outputs, runs three independent checks:
  1. Stock Lean 4.37 compilation (`lake env lean <file>`) — before vs. after compile time.
  2. Axiom & Policy Audit (`#print axioms` for every theorem) — asserts zero
     `sorryAx`, `ofReduceBool`, `native_decide`, `trustCompiler`.
  3. Definitional Type-Identity Check — elaborates `<shrunk.lean>` via `Elab.runFrontend`
     and verifies `levelParams ==` and `Meta.isDefEq` against the original compiled module
     for every theorem.

Outputs machine-readable results to `spine_bench/hammer_e2e_results.json`.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
HAMMER_BIN = REPO_ROOT / ".lake" / "build" / "bin" / "silicon-hammer-shrink.exe"
SPINE_BENCH_DIR = REPO_ROOT / "spine_bench"

FORBIDDEN_AXIOMS = (
    "sorryAx",
    "Lean.ofReduceBool",
    "ofReduceBool",
    "Lean.trustCompiler",
    "trustCompiler",
    "native_decide",
)

AXIOM_LINE_RE = re.compile(
    r"'([^']+)' depends on axioms: \[([^\]]*)\]|'([^']+)' does not depend on any axioms"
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
    non_blank = sum(1 for ln in lines if ln.strip())
    return {
        "lines": len(lines),
        "non_blank_lines": non_blank,
        "bytes": path.stat().st_size,
    }


def check_axiom_audit(
    shrunk_lean: Path,
    theorem_names: list[str],
    audit_file: Path,
) -> dict[str, Any]:
    src = shrunk_lean.read_text(encoding="utf-8")
    prints = "\n".join(f"#print axioms {name}" for name in theorem_names)
    audit_src = f"{src}\n\n{prints}\n"
    audit_file.write_text(audit_src, encoding="utf-8")

    rc, out, err, ms = run_cmd(["lake", "env", "lean", str(audit_file)])
    combined = out + "\n" + err
    found_forbidden = [ax for ax in FORBIDDEN_AXIOMS if ax in combined]

    observed_axioms: set[str] = set()
    parsed_count = 0
    for m in AXIOM_LINE_RE.finditer(combined):
        parsed_count += 1
        if m.group(2) is not None:
            for ax in m.group(2).split(","):
                ax_s = ax.strip()
                if ax_s:
                    observed_axioms.add(ax_s)

    passed = (
        rc == 0
        and len(found_forbidden) == 0
        and parsed_count == len(theorem_names)
    )
    return {
        "exit_code": rc,
        "elapsed_ms": round(ms, 2),
        "theorems_audited": len(theorem_names),
        "axioms_lines_parsed": parsed_count,
        "observed_axioms": sorted(observed_axioms),
        "forbidden_axioms_found": found_forbidden,
        "passed": passed,
        "audit_file": str(audit_file.relative_to(REPO_ROOT)).replace("\\", "/"),
    }


def check_definitional_type_identity(
    shrunk_lean: Path,
    orig_module: str,
    theorem_names: list[str],
    type_audit_file: Path,
) -> dict[str, Any]:
    shrunk_path_str = str(shrunk_lean).replace("\\", "/")
    thm_list_lit = ", ".join(f"`{name}" for name in theorem_names)
    audit_src = f"""import Lean
import {orig_module}

open Lean Elab Command Meta

private def renameTheoremDecl (stx : Syntax) (newShort : Name) : Syntax :=
  let decl := stx[1]
  let declId := decl[1]
  let newIdent := mkIdentFrom declId[0] newShort
  let newDeclId := declId.setArg 0 newIdent
  let newDecl := decl.setArg 1 newDeclId
  stx.setArg 1 newDecl

private partial def checkShrunkTypes : CommandElabM Unit := do
  let envOrig ← getEnv
  let shrunkSrc ← IO.FS.readFile "{shrunk_path_str}"
  let inputCtx := Parser.mkInputContext shrunkSrc "{shrunk_path_str}"
  let (_, mps, msgs) ← Parser.parseHeader inputCtx
  if msgs.hasErrors then
    throwError "Failed to parse header of {shrunk_path_str}"
  let mut parserState := mps
  let mut checked : List Name := []
  let mut done := false
  while !done do
    let scope ← getScope
    let pmctx : Parser.ParserModuleContext := {{
      env := ← getEnv
      options := scope.opts
      currNamespace := scope.currNamespace
      openDecls := scope.openDecls
    }}
    let (stx, newPs, newMsgs) := Parser.parseCommand inputCtx pmctx parserState MessageLog.empty
    parserState := newPs
    if newMsgs.hasErrors then
      for m in newMsgs.toList do
        if m.severity == .error then
          logError (← m.toString)
      throwError "Parse error in {shrunk_path_str}"
    if Parser.isTerminalCommand stx then
      done := true
    else if stx.getKind == ``Lean.Parser.Command.declaration then
      let decl := stx[1]
      if decl.getKind == ``Lean.Parser.Command.theorem then
        let shortName := decl[1][0].getId
        let fullName := (← getCurrNamespace) ++ shortName
        let auditShort := Name.mkSimple ("_audit_" ++ shortName.toString)
        let auditFull := (← getCurrNamespace) ++ auditShort
        let renamed := renameTheoremDecl stx auditShort
        elabCommand renamed
        let envNow ← getEnv
        let some ciOrig := envOrig.find? fullName
          | throwError "Missing in original env: {{fullName}}"
        let some ciShrunk := envNow.find? auditFull
          | throwError "Missing elaborated shrunk theorem: {{auditFull}}"
        if ciOrig.levelParams != ciShrunk.levelParams then
          throwError "Level params mismatch on {{fullName}}"
        let eqOk ← liftTermElabM <| Meta.isDefEq ciOrig.type ciShrunk.type
        if !eqOk then
          throwError "Type mismatch (not defEq) on {{fullName}}"
        checked := fullName :: checked
      else
        -- Elaborate `private` helper defs (not exported by `import orig_module`)
        -- while skipping public `def`/`inductive`/`structure` already in `envOrig`.
        if ((stx[0].reprint.getD "").splitOn "private").length > 1 then
          elabCommand stx
        else
          pure ()
    else
      elabCommand stx
  let expected : List Name := [{thm_list_lit}]
  for thm in expected do
    if !checked.contains thm then
      throwError "Expected theorem not checked: {{thm}}"
  IO.println s!"TYPE_AUDIT_OK {{expected.length}}"

#eval checkShrunkTypes
"""
    type_audit_file.write_text(audit_src, encoding="utf-8")
    rc, out, err, ms = run_cmd(["lake", "env", "lean", str(type_audit_file)])
    combined = (out + "\n" + err).strip()
    expected_marker = f"TYPE_AUDIT_OK {len(theorem_names)}"
    passed = rc == 0 and expected_marker in combined
    return {
        "exit_code": rc,
        "elapsed_ms": round(ms, 2),
        "theorems_checked": len(theorem_names),
        "passed": passed,
        "output": combined,
        "audit_file": str(type_audit_file.relative_to(REPO_ROOT)).replace("\\", "/"),
    }


def run_target(
    label: str,
    module_name: str,
    source_rel: str,
    out_lean_name: str,
    out_report_name: str,
    audit_prefix: str,
) -> dict[str, Any]:
    print(f"[{label}] {module_name} ({source_rel})")
    source_path = REPO_ROOT / source_rel
    out_lean = SPINE_BENCH_DIR / out_lean_name
    out_report = SPINE_BENCH_DIR / out_report_name

    if not source_path.exists():
        raise FileNotFoundError(f"Missing {source_path}")

    before_metrics = count_lean_metrics(source_path)
    rc_orig, out_orig, err_orig, orig_lean_ms = run_cmd(
        ["lake", "env", "lean", str(source_path)]
    )
    if rc_orig != 0:
        raise RuntimeError(f"Original {source_rel} failed stock Lean:\n{out_orig}\n{err_orig}")

    rc_shrink, out_shrink, err_shrink, shrink_ms = run_cmd([
        "lake",
        "env",
        str(HAMMER_BIN),
        module_name,
        str(source_path),
        "--out-lean",
        str(out_lean),
        "--report",
        str(out_report),
    ])
    if rc_shrink != 0:
        raise RuntimeError(
            f"silicon-hammer-shrink failed on {module_name}:\n{out_shrink}\n{err_shrink}"
        )

    after_metrics = count_lean_metrics(out_lean)
    rc_after, out_after, err_after, shrunk_lean_ms = run_cmd(
        ["lake", "env", "lean", str(out_lean)]
    )
    if rc_after != 0:
        raise RuntimeError(
            f"Shrunk {out_lean_name} failed stock Lean 4.37:\n{out_after}\n{err_after}"
        )

    report_data = json.loads(out_report.read_text(encoding="utf-8"))
    theorem_names = [t["name"] for t in report_data.get("theorems", [])]
    if not theorem_names:
        raise RuntimeError(f"No theorems found in {out_report}")

    axiom_audit = check_axiom_audit(
        out_lean,
        theorem_names,
        SPINE_BENCH_DIR / f"{audit_prefix}AxiomAudit.lean",
    )
    type_audit = check_definitional_type_identity(
        out_lean,
        module_name,
        theorem_names,
        SPINE_BENCH_DIR / f"{audit_prefix}TypeAudit.lean",
    )

    lines_saved = before_metrics["lines"] - after_metrics["lines"]
    bytes_saved = before_metrics["bytes"] - after_metrics["bytes"]
    pct_lines_saved = (
        round(lines_saved / before_metrics["lines"] * 100.0, 2)
        if before_metrics["lines"] > 0
        else 0.0
    )
    pct_bytes_saved = (
        round(bytes_saved / before_metrics["bytes"] * 100.0, 2)
        if before_metrics["bytes"] > 0
        else 0.0
    )

    passed = (
        rc_orig == 0
        and rc_shrink == 0
        and rc_after == 0
        and axiom_audit["passed"]
        and type_audit["passed"]
    )

    result = {
        "passed": passed,
        "module": module_name,
        "source_path": source_rel,
        "out_lean": str(out_lean.relative_to(REPO_ROOT)).replace("\\", "/"),
        "out_report": str(out_report.relative_to(REPO_ROOT)).replace("\\", "/"),
        "before": {
            **before_metrics,
            "lean_check_ms": round(orig_lean_ms, 2),
        },
        "after": {
            **after_metrics,
            "lean_check_ms": round(shrunk_lean_ms, 2),
        },
        "delta": {
            "lines_saved": lines_saved,
            "pct_lines_saved": pct_lines_saved,
            "bytes_saved": bytes_saved,
            "pct_bytes_saved": pct_bytes_saved,
        },
        "shrink_wall_ms": round(shrink_ms, 2),
        "shrink_report_summary": {
            "total_theorems": report_data.get("total_theorems"),
            "shrunk_theorems": report_data.get("shrunk_theorems"),
            "kept_theorems": report_data.get("kept_theorems"),
            "tactic_wins": report_data.get("tactic_wins", {}),
        },
        "stock_lean_check": {
            "original_exit_code": rc_orig,
            "shrunk_exit_code": rc_after,
            "passed": rc_orig == 0 and rc_after == 0,
        },
        "axiom_audit": axiom_audit,
        "type_identity_audit": type_audit,
    }

    print(
        f"  [{label}] lines: {before_metrics['lines']} -> {after_metrics['lines']} "
        f"(-{lines_saved}, -{pct_lines_saved}%), "
        f"bytes: {before_metrics['bytes']} -> {after_metrics['bytes']} (-{pct_bytes_saved}%), "
        f"compile: {orig_lean_ms:.1f}ms -> {shrunk_lean_ms:.1f}ms, "
        f"axioms_ok={axiom_audit['passed']}, type_id_ok={type_audit['passed']}, passed={passed}"
    )
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description="End-to-end silicon-hammer-shrink verification")
    parser.add_argument(
        "--only",
        choices=["demo", "level"],
        help="Run only one target",
    )
    args = parser.parse_args()

    SPINE_BENCH_DIR.mkdir(parents=True, exist_ok=True)
    if not HAMMER_BIN.exists():
        print(f"ERROR: Missing {HAMMER_BIN}", file=sys.stderr)
        return 2

    results: dict[str, Any] = {
        "schema_version": 1,
        "targets": {},
    }

    all_passed = True
    if args.only in (None, "demo"):
        res_demo = run_target(
            label="HammerSlopDemo",
            module_name="SiliconIR.Examples.HammerSlopDemo",
            source_rel="lean/SiliconIR/Examples/HammerSlopDemo.lean",
            out_lean_name="HammerSlopShrunk.lean",
            out_report_name="hammer_shrink_report.json",
            audit_prefix="HammerSlop",
        )
        results["targets"]["HammerSlopDemo"] = res_demo
        all_passed = all_passed and res_demo["passed"]

    if args.only in (None, "level"):
        res_level = run_target(
            label="LevelSoundness",
            module_name="SiliconIR.Verify.LevelSoundness",
            source_rel="lean/SiliconIR/Verify/LevelSoundness.lean",
            out_lean_name="LevelSoundnessShrunk.lean",
            out_report_name="level_soundness_shrink_report.json",
            audit_prefix="LevelSoundness",
        )
        results["targets"]["LevelSoundness"] = res_level
        all_passed = all_passed and res_level["passed"]

    results["all_passed"] = all_passed
    out_json = SPINE_BENCH_DIR / "hammer_e2e_results.json"
    out_json.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_json} (all_passed={all_passed})")
    return 0 if all_passed else 1


if __name__ == "__main__":
    sys.exit(main())
