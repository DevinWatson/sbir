#!/usr/bin/env python3
"""
Strict Layer-5 Kernel Verifier for rewritten community-rh Lean 4.37 modules.

Closes every verification blind spot identified in adv-cas-surface-lean:
1. Exact `public import` preservation (zero deleted `public import` lines).
2. Clean stock Lean v4.37.0-rc1 compilation (exit=0, 0 forbidden tokens,
   0 unused-tactic / unnecessarySeqFocus linter warnings).
3. Lean 4.37 meta probe comparing EVERY public declaration (all namespaces)
   against the original module's .olean loaded via `importModules`:
   - ConstantInfo kind match (defnInfo, thmInfo, opaqueInfo, inductInfo, ctorInfo, recInfo, etc.)
   - Exact `levelParams` list match
   - `Meta.isDefEq` type equality AND structural `Expr` equality on `cinfo.type`
   - Structural `Expr` equality on `cinfo.value` for `defnInfo` (catches `haveI -> letI`)
   - Exact `@[simp]` (`Meta.simpExtension`), `instance` (`Meta.instanceExtension`),
     and `protected` (`Lean.isProtected`) preservation
   - `Lean.collectAxioms` strictly subset of `{propext, Classical.choice, Quot.sound}`
   - Zero missing and zero extra public declarations
4. `sbir-cas.exe hash-sbih` extracting `["sbih_hash"]` cleanly.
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

REPO_ROOT = Path(__file__).resolve().parent.parent
COMMUNITY_RH = Path(
    os.environ.get(
        "COMMUNITY_RH_DIR",
        str(REPO_ROOT.parent / "grh-simplify" / "community-rh"),
    )
)
PARETO_REPORT = REPO_ROOT / "spine_bench" / "pareto_pilot" / "pareto_pilot_report.json"
SBIR_CAS = REPO_ROOT / "tools" / "sbir-cas" / "target" / "release" / (
    "sbir-cas.exe" if os.name == "nt" else "sbir-cas"
)

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_TOKENS = ["sorry", "admit", "ofReduceBool", "native_decide"]
UNUSED_TACTIC_PATTERNS = [
    "unused tactic",
    "unusedtactic",
    "unnecessaryseqfocus",
]

LEAN_PROBE_CODE = r"""
section __StrictLayer5Verify
open Lean in
#eval show Meta.MetaM Unit from do
  let rec exprStrictEq : Expr → Expr → Bool
    | .bvar i, .bvar j => i == j
    | .fvar i, .fvar j => i == j
    | .mvar i, .mvar j => i == j
    | .sort u, .sort v => u == v
    | .const n1 l1, .const n2 l2 => n1 == n2 && l1 == l2
    | .app f1 a1, .app f2 a2 => exprStrictEq f1 f2 && exprStrictEq a1 a2
    | .lam _ t1 b1 bi1, .lam _ t2 b2 bi2 => bi1 == bi2 && exprStrictEq t1 t2 && exprStrictEq b1 b2
    | .forallE _ t1 b1 bi1, .forallE _ t2 b2 bi2 => bi1 == bi2 && exprStrictEq t1 t2 && exprStrictEq b1 b2
    | .letE _ t1 v1 b1 nd1, .letE _ t2 v2 b2 nd2 =>
        nd1 == nd2 && exprStrictEq t1 t2 && exprStrictEq v1 v2 && exprStrictEq b1 b2
    | .lit l1, .lit l2 => l1 == l2
    | .mdata m1 e1, .mdata m2 e2 => m1 == m2 && exprStrictEq e1 e2
    | .proj n1 i1 s1, .proj n2 i2 s2 => n1 == n2 && i1 == i2 && exprStrictEq s1 s2
    | _, _ => false

  let isInternalDecl (n : Name) : Bool :=
    if Lean.isPrivateName n then true
    else
      let s := n.toString
      (s.splitOn "._").length > 1 ||
      s.endsWith ".eq_1" || s.endsWith ".eq_2" || s.endsWith ".eq_3" ||
      s.endsWith ".congr_simp" || s.endsWith ".match_1" || s.endsWith ".match_2" ||
      s.endsWith ".inj" || s.endsWith ".injEq" || s.endsWith ".sizeOf_spec" ||
      s.endsWith ".mk.inj" || s.endsWith ".mk.injEq" ||
      s.endsWith ".casesOn" || s.endsWith ".recOn" || s.endsWith ".brecOn" ||
      s.endsWith ".binductionOn" || s.endsWith ".below" || s.endsWith ".ibelow" ||
      s.endsWith ".noConfusion" || s.endsWith ".noConfusionType"

  let cinfoKind : ConstantInfo → String
    | .axiomInfo _ => "axiomInfo"
    | .defnInfo _ => "defnInfo"
    | .thmInfo _ => "thmInfo"
    | .opaqueInfo _ => "opaqueInfo"
    | .quotInfo _ => "quotInfo"
    | .inductInfo _ => "inductInfo"
    | .ctorInfo _ => "ctorInfo"
    | .recInfo _ => "recInfo"

  let newEnv ← getEnv
  let modName := `__ORIG_MOD_NAME__
  unsafe Lean.enableInitializersExecution
  let origEnv ← importModules #[{ module := modName }] {} (loadExts := true)
  let some idx := origEnv.getModuleIdx? modName
    | throwError s!"Original module {modName} not found in importModules env"
  let modData := origEnv.header.moduleData[idx]!
  let origSimp := Meta.simpExtension.getState origEnv
  let newSimp := Meta.simpExtension.getState newEnv
  let origInst := (Meta.instanceExtension.getState origEnv).instanceNames
  let newInst := (Meta.instanceExtension.getState newEnv).instanceNames

  let mut origChecked : Std.HashSet Name := {}
  let mut checkedCount := 0
  let mut allAxioms : Std.HashSet Name := {}
  let mut mismatches : Array String := #[]
  let mut pubDecls : Array String := #[]

  for name in modData.constNames do
    if !isInternalDecl name then
      if let some origC := origEnv.find? name then
        origChecked := origChecked.insert name
        checkedCount := checkedCount + 1
        pubDecls := pubDecls.push name.toString
        match newEnv.find? name with
        | none =>
          mismatches := mismatches.push s!"MISSING|{name}"
        | some newC =>
          if newEnv.getModuleIdxFor? name != none then
            mismatches := mismatches.push s!"NOT_LOCAL|{name}"
          if cinfoKind origC != cinfoKind newC then
            mismatches := mismatches.push s!"KIND|{name}|{cinfoKind origC}!={cinfoKind newC}"
          if origC.levelParams != newC.levelParams then
            mismatches := mismatches.push s!"LEVELS|{name}"
          if !exprStrictEq origC.type newC.type then
            mismatches := mismatches.push s!"TYPE_EXPR|{name}"
          if !(← Meta.isDefEq origC.type newC.type) then
            mismatches := mismatches.push s!"TYPE_DEFEQ|{name}"
          match origC, newC with
          | .defnInfo d1, .defnInfo d2 =>
            if !exprStrictEq d1.value d2.value then
              mismatches := mismatches.push s!"DEF_VALUE|{name}"
          | _, _ => pure ()
          let os := origSimp.lemmaNames.contains (.decl name)
          let ns := newSimp.lemmaNames.contains (.decl name)
          if os != ns then
            mismatches := mismatches.push s!"SIMP|{name}|orig={os}|new={ns}"
          let oi := origInst.contains name
          let ni := newInst.contains name
          if oi != ni then
            mismatches := mismatches.push s!"INSTANCE|{name}|orig={oi}|new={ni}"
          let op := Lean.isProtected origEnv name
          let np := Lean.isProtected newEnv name
          if op != np then
            mismatches := mismatches.push s!"PROTECTED|{name}|orig={op}|new={np}"
          let axs ← collectAxioms name
          for a in axs do
            allAxioms := allAxioms.insert a

  for (name, _) in newEnv.constants.map₂.toList do
    if !isInternalDecl name && !origChecked.contains name then
      mismatches := mismatches.push s!"EXTRA|{name}"

  IO.println s!"STRICT_CHECKED|{checkedCount}"
  let axStr := ",".intercalate ((allAxioms.toList.map Name.toString).mergeSort (· < ·))
  IO.println s!"STRICT_AXIOMS|{axStr}"
  let declStr := ",".intercalate (pubDecls.toList.mergeSort (· < ·))
  IO.println s!"STRICT_DECLS|{declStr}"
  for m in mismatches do
    IO.println s!"STRICT_MISMATCH|{m}"
end __StrictLayer5Verify
"""


def get_lean_env() -> tuple[str, dict[str, str]]:
    """Query `lake env` once to get lean.exe path and LEAN_PATH."""
    res = subprocess.run(
        ["lake", "env", "cmd", "/c", "where lean & echo __LP__=%LEAN_PATH%"],
        cwd=str(COMMUNITY_RH),
        capture_output=True,
        text=True,
        check=True,
    )
    lean_exe = None
    lean_path = None
    for line in res.stdout.splitlines():
        s = line.strip()
        if s.startswith("__LP__="):
            lean_path = s[len("__LP__="):]
        elif s.lower().endswith("lean.exe") and lean_exe is None:
            lean_exe = s
    if not lean_exe or not lean_path:
        raise RuntimeError(f"Failed to resolve lean.exe / LEAN_PATH from lake env:\n{res.stdout}")
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    return lean_exe, env


def count_metrics(path: Path) -> dict:
    raw = path.read_bytes()
    text = raw.decode("utf-8")
    lines = text.splitlines()
    non_blank = [l for l in lines if l.strip()]
    code = [l for l in non_blank if not l.lstrip().startswith("--")]
    return {
        "lines": len(lines),
        "non_blank_lines": len(non_blank),
        "code_lines": len(code),
        "bytes": len(raw),
    }


def hash_sbih(path: Path) -> str:
    res = subprocess.run([str(SBIR_CAS), "hash-sbih", str(path)], capture_output=True, text=True, check=True)
    data = json.loads(res.stdout)
    return data["sbih_hash"]


def module_name_from_source(source_path: Path) -> str:
    rel = source_path.resolve().relative_to((COMMUNITY_RH / "src").resolve())
    return ".".join(rel.with_suffix("").parts)


def check_public_imports(orig_path: Path, new_path: Path) -> tuple[list[str], list[str]]:
    orig_pub = [l.strip() for l in orig_path.read_text(encoding="utf-8").splitlines() if l.strip().startswith("public import")]
    new_pub = [l.strip() for l in new_path.read_text(encoding="utf-8").splitlines() if l.strip().startswith("public import")]
    new_set = set(new_pub)
    orig_set = set(orig_pub)
    missing = [l for l in orig_pub if l not in new_set]
    extra = [l for l in new_pub if l not in orig_set]
    return missing, extra


def compile_lean_clean(lean_exe: str, env: dict[str, str], path: Path) -> tuple[bool, float, str, int]:
    t0 = time.perf_counter()
    res = subprocess.run(
        [lean_exe, str(path)],
        cwd=str(COMMUNITY_RH),
        env=env,
        capture_output=True,
        text=True,
    )
    dt_ms = round((time.perf_counter() - t0) * 1000.0, 2)
    out = (res.stdout + "\n" + res.stderr).strip()
    unused_cnt = sum(
        1 for line in out.splitlines()
        if any(pat in line.lower() for pat in UNUSED_TACTIC_PATTERNS)
    )
    return res.returncode == 0, dt_ms, out, unused_cnt


def inject_probe(src: str, mod_name: str) -> str:
    lines = src.splitlines()
    ins = 0
    for i, l in enumerate(lines):
        s = l.strip()
        if s == "module" or s.startswith("public import ") or s.startswith("import "):
            ins = i + 1
    if not any(l.strip() in ("import Lean.ImportingFlag", "public import Lean.ImportingFlag") for l in lines[:ins]):
        lines.insert(ins, "import Lean.ImportingFlag")
    probe = LEAN_PROBE_CODE.replace("__ORIG_MOD_NAME__", mod_name)
    return "\n".join(lines) + "\n" + probe


def run_strict_meta_probe(lean_exe: str, env: dict[str, str], orig_path: Path, new_path: Path) -> dict:
    mod_name = module_name_from_source(orig_path)
    src = new_path.read_text(encoding="utf-8")
    tmp = new_path.parent / f"_strict_probe_{new_path.name}"
    tmp.write_text(inject_probe(src, mod_name), encoding="utf-8")
    try:
        res = subprocess.run(
            [lean_exe, str(tmp)],
            cwd=str(COMMUNITY_RH),
            env=env,
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            raise RuntimeError(f"Strict meta probe failed on {new_path} (exit {res.returncode}):\n{res.stdout}\n{res.stderr}")
        checked = 0
        axioms: list[str] = []
        decls: list[str] = []
        mismatches: list[str] = []
        for line in res.stdout.splitlines():
            if line.startswith("STRICT_CHECKED|"):
                checked = int(line.split("|", 1)[1])
            elif line.startswith("STRICT_AXIOMS|"):
                raw = line.split("|", 1)[1]
                axioms = [a for a in raw.split(",") if a]
            elif line.startswith("STRICT_DECLS|"):
                raw = line.split("|", 1)[1]
                decls = [d for d in raw.split(",") if d]
            elif line.startswith("STRICT_MISMATCH|"):
                mismatches.append(line.split("|", 1)[1])
        bad_axioms = [a for a in axioms if a not in ALLOWED_AXIOMS]
        return {
            "checked_count": checked,
            "public_decls": decls,
            "axioms": axioms,
            "bad_axioms": bad_axioms,
            "axioms_clean": len(bad_axioms) == 0,
            "mismatches": mismatches,
            "ok": len(mismatches) == 0 and len(bad_axioms) == 0 and checked > 0,
        }
    finally:
        tmp.unlink(missing_ok=True)


def verify_module(lean_exe: str, env: dict[str, str], orig_path: Path, new_path: Path, p15_info: dict | None = None) -> dict:
    orig_m = count_metrics(orig_path)
    new_m = count_metrics(new_path)

    missing_pub, extra_pub = check_public_imports(orig_path, new_path)
    text_new = new_path.read_text(encoding="utf-8")
    forbidden_hits = [tok for tok in FORBIDDEN_TOKENS if re.search(rf"\b{tok}\b", text_new)]

    compile_ok, compile_ms, compile_out, unused_tactic_warnings = compile_lean_clean(lean_exe, env, new_path)
    if compile_ok:
        meta = run_strict_meta_probe(lean_exe, env, orig_path, new_path)
    else:
        meta = {
            "checked_count": 0,
            "public_decls": [],
            "axioms": [],
            "bad_axioms": [],
            "axioms_clean": False,
            "mismatches": ["COMPILE_FAILED"],
            "ok": False,
        }

    orig_sbih = hash_sbih(orig_path)
    new_sbih = hash_sbih(new_path)

    strict_pass = (
        compile_ok
        and len(forbidden_hits) == 0
        and unused_tactic_warnings == 0
        and len(missing_pub) == 0
        and meta["ok"]
    )

    rec = {
        "module": new_path.name,
        "source_path": str(orig_path),
        "output_path": str(new_path),
        "orig": orig_m,
        "new": new_m,
        "reduction_vs_orig": {
            "lines_delta": new_m["lines"] - orig_m["lines"],
            "lines_pct": round((1 - new_m["lines"] / orig_m["lines"]) * 100, 2),
            "code_lines_delta": new_m["code_lines"] - orig_m["code_lines"],
            "code_lines_pct": round((1 - new_m["code_lines"] / orig_m["code_lines"]) * 100, 2),
            "bytes_delta": new_m["bytes"] - orig_m["bytes"],
            "bytes_pct": round((1 - new_m["bytes"] / orig_m["bytes"]) * 100, 2),
        },
        "compile_exit_zero": compile_ok,
        "compile_ms": compile_ms,
        "compile_output": compile_out,
        "unused_tactic_warnings": unused_tactic_warnings,
        "forbidden_tokens": forbidden_hits,
        "missing_public_imports": missing_pub,
        "extra_public_imports": extra_pub,
        "public_imports_preserved": len(missing_pub) == 0,
        "public_decls_count": meta["checked_count"],
        "public_decls": meta["public_decls"],
        "axioms": meta["axioms"],
        "bad_axioms": meta["bad_axioms"],
        "axioms_clean": meta["axioms_clean"],
        "meta_mismatches": meta["mismatches"],
        "kernel_verified": meta["ok"],
        "orig_sbih": orig_sbih,
        "new_sbih": new_sbih,
        "sbih_match": orig_sbih == new_sbih,
        "strict_pass": strict_pass,
    }
    if p15_info:
        rec["phase15"] = p15_info["final"]
        rec["orig_compile_ms"] = p15_info["orig_compile_ms"]
        rec["phase15_compile_ms"] = p15_info["final_compile_ms"]
    return rec


def resolve_source_map(manifest_path: Path | None) -> dict[str, tuple[Path, dict | None]]:
    out: dict[str, tuple[Path, dict | None]] = {}
    if PARETO_REPORT.exists():
        pareto = json.loads(PARETO_REPORT.read_text(encoding="utf-8"))
        for m in pareto["modules"]:
            out[m["module"]] = (Path(m["source_path"]), m)
    if manifest_path and manifest_path.exists():
        man = json.loads(manifest_path.read_text(encoding="utf-8"))
        for item in man:
            p = Path(item["source_path"])
            out[p.name] = (p, None)
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description="Strict Layer-5 Kernel Verifier")
    ap.add_argument("--dir", type=Path, required=True, help="Directory of rewritten .lean files")
    ap.add_argument("--manifest", type=Path, default=None, help="Optional JSON list with {source_path} entries")
    ap.add_argument("--report", type=Path, default=None, help="Output JSON report path")
    ap.add_argument("--files", nargs="*", default=None, help="Optional subset of filenames in --dir")
    args = ap.parse_args()

    src_map = resolve_source_map(args.manifest)
    lean_exe, lean_env = get_lean_env()

    args_dir = args.dir.resolve()
    if args.files:
        targets = [(args_dir / f).resolve() for f in args.files]
    else:
        targets = sorted(p.resolve() for p in args_dir.glob("*.lean") if not p.name.startswith("_"))

    results = []
    agg = {
        "modules_count": len(targets),
        "strict_pass_count": 0,
        "orig_lines": 0,
        "orig_code_lines": 0,
        "orig_bytes": 0,
        "new_lines": 0,
        "new_code_lines": 0,
        "new_bytes": 0,
        "compile_ms": 0.0,
        "public_decls_checked": 0,
        "all_compile_exit_zero": True,
        "all_zero_forbidden": True,
        "all_zero_unused_tactic": True,
        "all_public_imports_preserved": True,
        "all_axioms_clean": True,
        "all_kernel_verified": True,
        "all_strict_pass": True,
    }

    for new_path in targets:
        if new_path.name not in src_map:
            raise KeyError(f"No original source_path found for {new_path.name}")
        orig_path, p15_info = src_map[new_path.name]
        rec = verify_module(lean_exe, lean_env, orig_path, new_path, p15_info)
        results.append(rec)

        agg["orig_lines"] += rec["orig"]["lines"]
        agg["orig_code_lines"] += rec["orig"]["code_lines"]
        agg["orig_bytes"] += rec["orig"]["bytes"]
        agg["new_lines"] += rec["new"]["lines"]
        agg["new_code_lines"] += rec["new"]["code_lines"]
        agg["new_bytes"] += rec["new"]["bytes"]
        agg["compile_ms"] = round(agg["compile_ms"] + rec["compile_ms"], 2)
        agg["public_decls_checked"] += rec["public_decls_count"]
        agg["all_compile_exit_zero"] &= rec["compile_exit_zero"]
        agg["all_zero_forbidden"] &= (len(rec["forbidden_tokens"]) == 0)
        agg["all_zero_unused_tactic"] &= (rec["unused_tactic_warnings"] == 0)
        agg["all_public_imports_preserved"] &= rec["public_imports_preserved"]
        agg["all_axioms_clean"] &= rec["axioms_clean"]
        agg["all_kernel_verified"] &= rec["kernel_verified"]
        agg["all_strict_pass"] &= rec["strict_pass"]
        if rec["strict_pass"]:
            agg["strict_pass_count"] += 1

        status = "STRICT_PASS" if rec["strict_pass"] else "FAIL"
        print(
            f"[{status}] {rec['module']}: lines {rec['orig']['lines']}->{rec['new']['lines']} "
            f"({rec['reduction_vs_orig']['lines_pct']}%), decls={rec['public_decls_count']}, "
            f"pubImp={rec['public_imports_preserved']}, unused={rec['unused_tactic_warnings']}, "
            f"mismatches={len(rec['meta_mismatches'])}, ms={rec['compile_ms']}"
        )
        if rec["meta_mismatches"]:
            print("  MISMATCHES:", rec["meta_mismatches"])
        if rec["missing_public_imports"]:
            print("  MISSING_PUB_IMPORTS:", rec["missing_public_imports"])

    agg["reduction_vs_orig"] = {
        "lines_pct": round((1 - agg["new_lines"] / agg["orig_lines"]) * 100, 2) if agg["orig_lines"] else 0.0,
        "code_lines_pct": round((1 - agg["new_code_lines"] / agg["orig_code_lines"]) * 100, 2) if agg["orig_code_lines"] else 0.0,
        "bytes_pct": round((1 - agg["new_bytes"] / agg["orig_bytes"]) * 100, 2) if agg["orig_bytes"] else 0.0,
    }

    report = {"aggregate": agg, "modules": results}
    if args.report:
        args.report.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print("\nAGGREGATE:", json.dumps(agg, indent=2))
    return 0 if agg["all_strict_pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
