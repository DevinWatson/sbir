#!/usr/bin/env python3
"""Speculative Binary-Bisect Merge Train (Guardrail #4) for lean-silicon-ir.

Pure Python 3 standard library only (zero third-party dependencies).
Adds 0 LoC to the trusted computing base (TCB).

Usage:
  python scripts/merge_train.py run <manifest.json> --out <report.json>
  python scripts/merge_train.py --self-test
"""

from __future__ import annotations

import argparse
import json
import os
import shlex
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable


def find_repo_root() -> Path:
    return Path(__file__).resolve().parent.parent


def resolve_tool(root: Path, candidates: list[str]) -> Path | None:
    for rel in candidates:
        p = root / rel
        if p.is_file():
            return p
    return None


@dataclass
class Shard:
    id: str
    old_sbih: str | None = None
    new_sbih: str | None = None
    old_sbprof: str | None = None
    new_sbprof: str | None = None
    sbir_files: list[str] = field(default_factory=list)
    gate0_cmd: str | None = None
    metadata: dict[str, Any] = field(default_factory=dict)

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> "Shard":
        return cls(
            id=str(d["id"]),
            old_sbih=d.get("old_sbih"),
            new_sbih=d.get("new_sbih"),
            old_sbprof=d.get("old_sbprof"),
            new_sbprof=d.get("new_sbprof"),
            sbir_files=list(d.get("sbir_files", [])),
            gate0_cmd=d.get("gate0_cmd"),
            metadata=dict(d.get("metadata", {})),
        )


def run_subprocess_cmd(cmd: list[str], cwd: Path, env: dict[str, str] | None = None) -> tuple[int, str, str]:
    merged_env = os.environ.copy()
    if env:
        merged_env.update(env)
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        env=merged_env,
        capture_output=True,
        text=True,
    )
    return proc.returncode, proc.stdout.strip(), proc.stderr.strip()


def run_gate0_contracts(
    shards: list[Shard],
    repo_root: Path,
    sbir_opt_bin: Path | None,
    pipeline_bin: Path | None,
    custom_gate0_fn: Callable[[Shard], tuple[bool, str]] | None = None,
) -> tuple[list[Shard], list[dict[str, Any]], list[dict[str, Any]]]:
    """Gate 0: Millisecond frozen interface (.sbih) and ambient profile (.sbprof) checks."""
    passed: list[Shard] = []
    ejected: list[dict[str, Any]] = []
    trace: list[dict[str, Any]] = []

    for shard in shards:
        t0 = time.perf_counter()
        ok = True
        reasons: list[str] = []

        if custom_gate0_fn is not None:
            hook_ok, hook_reason = custom_gate0_fn(shard)
            if not hook_ok:
                ok = False
                reasons.append(hook_reason)

        if ok and shard.old_sbih and shard.new_sbih:
            if sbir_opt_bin is None:
                ok = False
                reasons.append("sbir-opt binary not found for iface-diff")
            else:
                rc, out, err = run_subprocess_cmd(
                    [str(sbir_opt_bin), "iface-diff", shard.old_sbih, shard.new_sbih],
                    cwd=repo_root,
                )
                if rc != 0:
                    ok = False
                    reasons.append(f"sbir-opt iface-diff failed (rc={rc}): {out or err}")

        if ok and shard.old_sbprof and shard.new_sbprof:
            if pipeline_bin is None:
                ok = False
                reasons.append("silicon-pipeline binary not found for diff-prof")
            else:
                rc, out, err = run_subprocess_cmd(
                    [str(pipeline_bin), "diff-prof", shard.old_sbprof, shard.new_sbprof],
                    cwd=repo_root,
                )
                if rc != 0:
                    ok = False
                    reasons.append(f"silicon-pipeline diff-prof failed (rc={rc}): {out or err}")

        if ok and shard.gate0_cmd:
            rc, out, err = run_subprocess_cmd(shlex.split(shard.gate0_cmd), cwd=repo_root)
            if rc != 0:
                ok = False
                reasons.append(f"gate0_cmd failed (rc={rc}): {out or err}")

        elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 3)
        entry = {
            "gate": "gate0",
            "shard": shard.id,
            "result": "PASS" if ok else "EJECT",
            "elapsed_ms": elapsed_ms,
            "reason": "; ".join(reasons) if reasons else "contract intact",
        }
        trace.append(entry)

        if ok:
            passed.append(shard)
        else:
            ejected.append(
                {
                    "shard": shard.id,
                    "gate": "gate0",
                    "reason": entry["reason"],
                }
            )

    return passed, ejected, trace


def run_gate1_bisect(
    shards: list[Shard],
    batch_validator: Callable[[list[Shard]], tuple[bool, str]],
) -> tuple[list[Shard], list[dict[str, Any]], list[dict[str, Any]]]:
    """Gate 1: Speculative binary reduction tree N -> N/2 -> ... -> 1."""
    merged: list[Shard] = []
    ejected: list[dict[str, Any]] = []
    trace: list[dict[str, Any]] = []
    step_counter = 0

    def bisect(batch: list[Shard], depth: int) -> None:
        nonlocal step_counter
        if not batch:
            return
        step_counter += 1
        step_id = step_counter
        ids = [s.id for s in batch]

        t0 = time.perf_counter()
        ok, detail = batch_validator(batch)
        elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 3)

        if ok:
            trace.append(
                {
                    "step": step_id,
                    "gate": "gate1",
                    "depth": depth,
                    "batch": ids,
                    "size": len(batch),
                    "result": "MERGE_BATCH",
                    "elapsed_ms": elapsed_ms,
                    "detail": detail,
                }
            )
            merged.extend(batch)
            return

        if len(batch) == 1:
            trace.append(
                {
                    "step": step_id,
                    "gate": "gate1",
                    "depth": depth,
                    "batch": ids,
                    "size": 1,
                    "result": "EJECT_SHARD",
                    "elapsed_ms": elapsed_ms,
                    "detail": detail,
                }
            )
            ejected.append(
                {
                    "shard": batch[0].id,
                    "gate": "gate1",
                    "reason": detail,
                }
            )
            return

        mid = (len(batch) + 1) // 2
        left = batch[:mid]
        right = batch[mid:]
        trace.append(
            {
                "step": step_id,
                "gate": "gate1",
                "depth": depth,
                "batch": ids,
                "size": len(batch),
                "result": "BISECT",
                "split": [[s.id for s in left], [s.id for s in right]],
                "elapsed_ms": elapsed_ms,
                "detail": detail,
            }
        )
        bisect(left, depth + 1)
        bisect(right, depth + 1)

    bisect(shards, 0)
    return merged, ejected, trace


def run_gate2_quorum(
    merged_shards: list[Shard],
    repo_root: Path,
    quorum_script: Path,
    min_quorum: int = 3,
    with_hip_gpu: bool = False,
    receipts_dir: Path | None = None,
) -> tuple[list[Shard], list[dict[str, Any]], list[dict[str, Any]]]:
    """Gate 2: Multi-compiler cryptographic quorum commit gate via sbir_quorum.py."""
    shards_with_sbir = [s for s in merged_shards if s.sbir_files]
    if not shards_with_sbir:
        return merged_shards, [], [
            {
                "gate": "gate2",
                "result": "SKIPPED",
                "reason": "no .sbir outputs configured on merged shards",
            }
        ]

    final_merged: list[Shard] = []
    ejected: list[dict[str, Any]] = []
    trace: list[dict[str, Any]] = []

    with tempfile.TemporaryDirectory(prefix="sbir_train_quorum_") as tmpdir:
        out_dir = receipts_dir if receipts_dir is not None else Path(tmpdir)
        out_dir.mkdir(parents=True, exist_ok=True)

        for shard in merged_shards:
            if not shard.sbir_files:
                final_merged.append(shard)
                continue

            cmd = [
                sys.executable,
                str(quorum_script),
                "certify",
                *shard.sbir_files,
                "--out-dir",
                str(out_dir),
                "--min-quorum",
                str(min_quorum),
            ]
            if with_hip_gpu:
                cmd.append("--with-hip-gpu")

            t0 = time.perf_counter()
            rc, out, err = run_subprocess_cmd(cmd, cwd=repo_root)
            elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 3)

            if rc == 0:
                final_merged.append(shard)
                trace.append(
                    {
                        "gate": "gate2",
                        "shard": shard.id,
                        "result": "QUORUM_PASS",
                        "elapsed_ms": elapsed_ms,
                        "sbir_count": len(shard.sbir_files),
                    }
                )
            else:
                ejected.append(
                    {
                        "shard": shard.id,
                        "gate": "gate2",
                        "reason": f"sbir_quorum.py failed (rc={rc}): {err or out}",
                    }
                )
                trace.append(
                    {
                        "gate": "gate2",
                        "shard": shard.id,
                        "result": "QUORUM_EJECT",
                        "elapsed_ms": elapsed_ms,
                        "reason": err or out,
                    }
                )

    return final_merged, ejected, trace


def make_subprocess_batch_validator(batch_cmd: str, repo_root: Path) -> Callable[[list[Shard]], tuple[bool, str]]:
    def validate(batch: list[Shard]) -> tuple[bool, str]:
        shard_ids = ",".join(s.id for s in batch)
        formatted = batch_cmd.replace("{shards}", shard_ids)
        rc, out, err = run_subprocess_cmd(
            shlex.split(formatted),
            cwd=repo_root,
            env={"SBIR_TRAIN_SHARDS": shard_ids},
        )
        if rc == 0:
            return True, f"batch_cmd ok ({len(batch)} shard(s))"
        return False, f"batch_cmd failed (rc={rc}): {err or out}"

    return validate


def execute_train(
    shards: list[Shard],
    repo_root: Path,
    batch_validator: Callable[[list[Shard]], tuple[bool, str]],
    custom_gate0_fn: Callable[[Shard], tuple[bool, str]] | None = None,
    min_quorum: int = 3,
    with_hip_gpu: bool = False,
    receipts_dir: Path | None = None,
) -> dict[str, Any]:
    sbir_opt_bin = resolve_tool(
        repo_root,
        ["tools/sbir-opt/target/release/sbir-opt.exe", "tools/sbir-opt/target/release/sbir-opt"],
    )
    pipeline_bin = resolve_tool(
        repo_root,
        [".lake/build/bin/silicon-pipeline.exe", ".lake/build/bin/silicon-pipeline"],
    )
    quorum_script = repo_root / "quorum/sbir_quorum.py"

    g0_pass, g0_eject, g0_trace = run_gate0_contracts(
        shards, repo_root, sbir_opt_bin, pipeline_bin, custom_gate0_fn=custom_gate0_fn
    )
    g1_pass, g1_eject, g1_trace = run_gate1_bisect(g0_pass, batch_validator)
    g2_pass, g2_eject, g2_trace = run_gate2_quorum(
        g1_pass,
        repo_root,
        quorum_script,
        min_quorum=min_quorum,
        with_hip_gpu=with_hip_gpu,
        receipts_dir=receipts_dir,
    )

    all_ejected = g0_eject + g1_eject + g2_eject
    return {
        "input_shards": [s.id for s in shards],
        "merged_shards": [s.id for s in g2_pass],
        "ejected_shards": [e["shard"] for e in all_ejected],
        "ejection_details": all_ejected,
        "gate0_trace": g0_trace,
        "gate1_trace": g1_trace,
        "gate2_trace": g2_trace,
    }


def cmd_run(args: argparse.Namespace) -> int:
    repo_root = find_repo_root()
    manifest_path = Path(args.manifest)
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    shards = [Shard.from_dict(s) for s in manifest.get("shards", [])]
    batch_cmd = manifest.get("batch_cmd")
    if not batch_cmd:
        raise SystemExit("Manifest must define 'batch_cmd'")

    min_quorum = int(manifest.get("min_quorum", 3))
    with_hip_gpu = bool(manifest.get("with_hip_gpu", False))
    receipts_dir = Path(manifest["receipts_dir"]) if manifest.get("receipts_dir") else None

    report = execute_train(
        shards=shards,
        repo_root=repo_root,
        batch_validator=make_subprocess_batch_validator(batch_cmd, repo_root),
        min_quorum=min_quorum,
        with_hip_gpu=with_hip_gpu,
        receipts_dir=receipts_dir,
    )

    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(
        f"MERGE_TRAIN_OK merged={len(report['merged_shards'])} "
        f"ejected={len(report['ejected_shards'])} report={out_path}"
    )
    return 0


def run_self_test() -> int:
    repo_root = find_repo_root()
    shards = [Shard(id=f"shard-{i}") for i in range(1, 9)]

    def sim_gate0(shard: Shard) -> tuple[bool, str]:
        if shard.id == "shard-3":
            return False, "deleted exported @[simp] lemma `SiliconIR.Dyadic.norm_zero` (Gate 0 contract violation)"
        return True, "ok"

    def sim_gate1(batch: list[Shard]) -> tuple[bool, str]:
        if any(s.id == "shard-6" for s in batch):
            return False, "integration conflict: universe/type mismatch with trunk"
        return True, f"speculative batch ({len(batch)} shards) passed"

    report = execute_train(
        shards=shards,
        repo_root=repo_root,
        batch_validator=sim_gate1,
        custom_gate0_fn=sim_gate0,
    )

    expected_merged = ["shard-1", "shard-2", "shard-4", "shard-5", "shard-7", "shard-8"]
    expected_ejected = ["shard-3", "shard-6"]

    assert report["merged_shards"] == expected_merged, (
        f"Expected merged {expected_merged}, got {report['merged_shards']}"
    )
    assert report["ejected_shards"] == expected_ejected, (
        f"Expected ejected {expected_ejected}, got {report['ejected_shards']}"
    )
    assert report["ejection_details"][0]["gate"] == "gate0", "shard-3 must be caught at gate0"
    assert report["ejection_details"][1]["gate"] == "gate1", "shard-6 must be caught at gate1"

    bisect_steps = [t for t in report["gate1_trace"] if t["result"] == "BISECT"]
    assert len(bisect_steps) >= 2 and bisect_steps[0]["size"] == 7, (
        f"Expected initial 7-shard bisect step, got {bisect_steps}"
    )

    # Optionally exercise real sbir-opt iface / iface-diff if already built
    sbir_opt_bin = resolve_tool(
        repo_root,
        ["tools/sbir-opt/target/release/sbir-opt.exe", "tools/sbir-opt/target/release/sbir-opt"],
    )
    real_sbir_opt_checked = False
    if sbir_opt_bin is not None:
        a_sbir = repo_root / "lean_lower_out/propIdA.sbir"
        b_sbir = repo_root / "lean_lower_out/propIdB.sbir"
        if a_sbir.is_file() and b_sbir.is_file():
            with tempfile.TemporaryDirectory(prefix="sbir_opt_selftest_") as tmpdir:
                a_iface = Path(tmpdir) / "a.sbih.json"
                b_iface = Path(tmpdir) / "b.sbih.json"
                rc1, _, err1 = run_subprocess_cmd([str(sbir_opt_bin), "iface", str(a_sbir), str(a_iface)], repo_root)
                rc2, _, err2 = run_subprocess_cmd([str(sbir_opt_bin), "iface", str(b_sbir), str(b_iface)], repo_root)
                rc3, _, err3 = run_subprocess_cmd(
                    [str(sbir_opt_bin), "iface-diff", str(a_iface), str(b_iface)], repo_root
                )
                assert rc1 == 0 and rc2 == 0 and rc3 == 0, (
                    f"Real sbir-opt iface-diff check failed: rc=({rc1},{rc2},{rc3}) err=({err1},{err2},{err3})"
                )
                real_sbir_opt_checked = True

    summary = {
        "self_test": "PASS",
        "merged_shards": report["merged_shards"],
        "ejected_shards": report["ejected_shards"],
        "gate0_checks": len(report["gate0_trace"]),
        "gate1_steps": len(report["gate1_trace"]),
        "real_sbir_opt_iface_diff": real_sbir_opt_checked,
        "gate1_trace": report["gate1_trace"],
    }
    print(json.dumps(summary, indent=2))
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Speculative Binary-Bisect Merge Train (Guardrail #4)"
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run deterministic 8-shard simulation self-test",
    )
    sub = parser.add_subparsers(dest="cmd", required=False)

    p_run = sub.add_parser("run", help="Execute 3-gate speculative merge train on a manifest")
    p_run.add_argument("manifest", help="Path to train manifest JSON")
    p_run.add_argument("--out", required=True, help="Output report JSON path")
    p_run.set_defaults(func=cmd_run)

    args = parser.parse_args()
    if args.self_test:
        return run_self_test()
    if args.cmd == "run":
        return args.func(args)
    parser.print_help()
    return 1


if __name__ == "__main__":
    sys.exit(main())
