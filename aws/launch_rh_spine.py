#!/usr/bin/env python3
"""Safe On-Demand AWS Launcher for Full-RH Spine Collapse & Stock con-ron Verification.

Obeys workspace AGENTS.md:
  - Defaults to --dry-run (NEVER launches EC2 unless --confirm-launch is explicitly passed).
  - On-demand AMD EPYC ONLY in us-west-2:
      * Primary:  r7a.8xlarge (32 vCPUs, 256 GiB RAM, 400 GiB gp3) @ $2.45/hr
      * Fallback: r8a.8xlarge
  - Whole-run estimate (1.0 - 1.5h with S3 cached .zst): $2.50 - $3.50
  - Hard self-terminating watchdog: 180 min ($7.74 hard cap) via `shutdown -h +180`,
    `--instance-initiated-shutdown-behavior terminate`, and `trap cleanup EXIT -> shutdown -h now`.
  - Isolated S3 prefix: set via `SBIR_S3_PREFIX` (e.g. `s3://<your-bucket>/lean-silicon-ir/rh-full-v2/`)
  - NEVER touches any other instance or S3 prefix.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Tuple

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent
USER_DATA_SCRIPT = HERE / "run_rh_spine_aws.sh"
ACTIVE_STATE_FILE = HERE / os.environ.get("SBIR_ACTIVE_STATE_NAME", "active_rh_spine_v2.json")
LOCAL_OUT_DIR = REPO_ROOT / "spine_bench" / os.environ.get("SBIR_LOCAL_OUT_SUBDIR", "rh_full_aws_v2")

S3_PREFIX = os.environ.get("SBIR_S3_PREFIX", "s3://YOUR-STAGING-BUCKET/lean-silicon-ir/rh-full-v2")
S3_RAW_FALLBACK = os.environ.get("SBIR_S3_RAW_FALLBACK", "s3://YOUR-STAGING-BUCKET/lean-silicon-ir/rh-full/raw")
S3_BUNDLE_URI = f"{S3_PREFIX}/bundle/sbir_spine_src.tar.gz"

REGION = os.environ.get("SBIR_AWS_REGION", "us-west-2")
AMI_ID = os.environ.get("SBIR_AWS_AMI_ID", "ami-00000000000000000")
SG_ID = os.environ.get("SBIR_AWS_SG_ID", "sg-YOUR-SECURITY-GROUP")
IAM_PROFILE = os.environ.get("SBIR_AWS_IAM_PROFILE", "Name=YOUR-IAM-INSTANCE-PROFILE")
KEY_NAME = os.environ.get("SBIR_AWS_KEY_NAME") or None
CANDIDATE_TYPES = ["r7a.8xlarge", "r8a.8xlarge"]
INSTANCE_TAG_NAME = "lean-silicon-ir-rh-spine-v2-r7a8xl"
PROJECT_TAG = "lean-silicon-ir"

COST_ENVELOPE: Dict[str, Any] = {
    "instance_type": "r7a.8xlarge",
    "fallback_instance_type": "r8a.8xlarge",
    "region": REGION,
    "vcpus": 32,
    "ram_gib": 256,
    "ebs_gp3_gib": 400,
    "purchase_option": "on-demand",
    "hourly_rate_usd": 2.45,
    "estimated_wall_hours": "1.0 - 1.5",
    "estimated_total_usd": "2.50 - 3.50",
    "hard_watchdog_minutes": 180,
    "hard_cap_usd": 7.74,
    "s3_prefix": S3_PREFIX,
}

SKIP_DIRS = {"target", ".git", ".lake", "build", "__pycache__", "node_modules"}
SKIP_EXTS = (".exe", ".pdb", ".rlib", ".dll", ".so", ".a", ".lib", ".o", ".hsaco", ".sbir", ".ndjson", ".zst")


def collect_bundle_files() -> List[Tuple[Path, str]]:
    """Collect minimal pure-Rust source files for tools/sbir-spine + checker workspace."""
    files: List[Tuple[Path, str]] = []

    checker_root = REPO_ROOT / "checker"
    for root_file in ("Cargo.toml", "Cargo.lock"):
        p = checker_root / root_file
        if p.is_file():
            files.append((p, f"checker/{root_file}"))

    source_roots = [
        (REPO_ROOT / "tools" / "sbir-spine", "tools/sbir-spine"),
        (checker_root / "sbir-format", "checker/sbir-format"),
        (checker_root / "sbir-core", "checker/sbir-core"),
        (checker_root / "sbir-inductive", "checker/sbir-inductive"),
        (checker_root / "sbir-cli", "checker/sbir-cli"),
        (checker_root / "sbir-mutants", "checker/sbir-mutants"),
    ]

    for fs_root, arc_prefix in source_roots:
        if not fs_root.is_dir():
            raise FileNotFoundError(f"Required source directory missing: {fs_root}")
        for dirpath, dirnames, filenames in os.walk(fs_root):
            dirnames[:] = sorted(
                d for d in dirnames
                if d not in SKIP_DIRS and not d.startswith("target") and not d.startswith(".")
            )
            rel_dir = Path(dirpath).relative_to(fs_root).as_posix()
            for fn in sorted(filenames):
                if fn.endswith(SKIP_EXTS):
                    continue
                fp = Path(dirpath) / fn
                arc = f"{arc_prefix}/{fn}" if rel_dir == "." else f"{arc_prefix}/{rel_dir}/{fn}"
                files.append((fp, arc))

    return files


def build_source_tarball(out_tar: Path) -> Dict[str, Any]:
    """Pack tools/sbir-spine + checker workspace into a minimal tar.gz (zero target/ dirs)."""
    files = collect_bundle_files()
    raw_bytes = 0
    with tarfile.open(out_tar, "w:gz") as tf:
        for fp, arc in files:
            if "/target/" in arc or arc.startswith("target/"):
                raise RuntimeError(f"Refusing to pack target/ artifact: {arc}")
            raw_bytes += fp.stat().st_size
            tf.add(fp, arcname=arc)
    tar_bytes = out_tar.stat().st_size
    return {
        "file_count": len(files),
        "raw_bytes": raw_bytes,
        "tar_gz_bytes": tar_bytes,
        "has_target_dirs": False,
    }


def cmd_dry_run() -> int:
    print(json.dumps({"cost_envelope": COST_ENVELOPE}, indent=2))
    if not USER_DATA_SCRIPT.is_file():
        print(f"[ERROR] Missing user-data script: {USER_DATA_SCRIPT}", file=sys.stderr)
        return 1
    ud_raw = USER_DATA_SCRIPT.read_bytes()
    has_crlf = b"\r\n" in ud_raw
    with tempfile.NamedTemporaryFile(suffix=".tar.gz", delete=False) as tf:
        tmp_tar = Path(tf.name)
    try:
        pack_info = build_source_tarball(tmp_tar)
    finally:
        tmp_tar.unlink(missing_ok=True)
    print(json.dumps({
        "dry_run": True,
        "user_data_script": str(USER_DATA_SCRIPT),
        "user_data_lf_clean": not has_crlf,
        "tarball_validation": pack_info,
        "s3_bundle_target": S3_BUNDLE_URI,
    }, indent=2))
    print("[DRY-RUN] Validation passed. Pass --confirm-launch to upload bundle and launch EC2.")
    return 0


def cmd_confirm_launch() -> int:
    print(json.dumps({"cost_envelope": COST_ENVELOPE}, indent=2), flush=True)
    if not USER_DATA_SCRIPT.is_file():
        raise FileNotFoundError(f"Missing user-data script: {USER_DATA_SCRIPT}")

    with tempfile.NamedTemporaryFile(suffix=".tar.gz", delete=False) as tf:
        tmp_tar = Path(tf.name)
    try:
        pack_info = build_source_tarball(tmp_tar)
        print(f"[1/3] Packed {pack_info['file_count']} files ({pack_info['tar_gz_bytes']} bytes); uploading to {S3_BUNDLE_URI}...", flush=True)
        subprocess.run(
            ["aws", "s3", "cp", str(tmp_tar), S3_BUNDLE_URI, "--only-show-errors"],
            check=True,
        )
    finally:
        tmp_tar.unlink(missing_ok=True)

    ud_text = USER_DATA_SCRIPT.read_bytes().replace(b"\r\n", b"\n").decode("utf-8")
    env_inject = (
        f'export SBIR_S3_PREFIX="{S3_PREFIX}"\n'
        f'export SBIR_S3_RAW_FALLBACK="{S3_RAW_FALLBACK}"\n'
    )
    if ud_text.startswith("#!"):
        first_nl = ud_text.index("\n") + 1
        ud_text = ud_text[:first_nl] + env_inject + ud_text[first_nl:]
    else:
        ud_text = env_inject + ud_text
    ud_bytes = ud_text.encode("utf-8")
    with tempfile.NamedTemporaryFile(mode="wb", suffix=".sh", delete=False) as uf:
        uf.write(ud_bytes)
        tmp_ud = Path(uf.name)

    try:
        last_err = ""
        launched: Dict[str, Any] | None = None
        for itype in CANDIDATE_TYPES:
            print(f"[2/3] Launching on-demand {itype} in {REGION}...", flush=True)
            cmd = [
                "aws", "ec2", "run-instances",
                "--region", REGION,
                "--image-id", AMI_ID,
                "--instance-type", itype,
                "--instance-initiated-shutdown-behavior", "terminate",
                "--block-device-mappings",
                "DeviceName=/dev/sda1,Ebs={VolumeSize=400,VolumeType=gp3,Iops=16000,Throughput=1000,DeleteOnTermination=true}",
                "--user-data", f"file://{tmp_ud}",
                "--security-group-ids", SG_ID,
                "--iam-instance-profile", IAM_PROFILE,
                "--tag-specifications",
                f"ResourceType=instance,Tags=[{{Key=Name,Value={INSTANCE_TAG_NAME}}},{{Key=Project,Value={PROJECT_TAG}}}]",
                "--query", "Instances[0].InstanceId",
                "--output", "text",
            ]
            if KEY_NAME:
                cmd.extend(["--key-name", KEY_NAME])
            res = subprocess.run(cmd, capture_output=True, text=True)
            if res.returncode == 0:
                iid = res.stdout.strip()
                print(f"[3/3] Waiting for {iid} to enter running state...", flush=True)
                subprocess.run(
                    ["aws", "ec2", "wait", "instance-running", "--region", REGION, "--instance-ids", iid],
                    check=True,
                )
                ip = subprocess.check_output(
                    [
                        "aws", "ec2", "describe-instances",
                        "--region", REGION,
                        "--instance-ids", iid,
                        "--query", "Reservations[0].Instances[0].PublicIpAddress",
                        "--output", "text",
                    ],
                    text=True,
                ).strip()
                launched = {
                    "region": REGION,
                    "instance_id": iid,
                    "instance_type": itype,
                    "public_ip": ip,
                    "name": INSTANCE_TAG_NAME,
                    "project": PROJECT_TAG,
                    "s3_prefix": S3_PREFIX,
                    "cost_envelope": COST_ENVELOPE,
                }
                break
            last_err = res.stderr.strip()
            print(f"[WARN] {itype} failed: {last_err}", flush=True)

        if launched is None:
            raise RuntimeError(f"All candidate instance types failed in {REGION}: {last_err}")

        ACTIVE_STATE_FILE.write_text(json.dumps(launched, indent=2) + "\n", encoding="utf-8")
        print("LAUNCHED:", json.dumps(launched, indent=2))
        return 0
    finally:
        tmp_ud.unlink(missing_ok=True)


def cmd_status() -> int:
    if ACTIVE_STATE_FILE.is_file():
        meta = json.loads(ACTIVE_STATE_FILE.read_text(encoding="utf-8"))
        iid = meta["instance_id"]
        reg = meta.get("region", REGION)
        res = subprocess.run(
            [
                "aws", "ec2", "describe-instances",
                "--region", reg,
                "--instance-ids", iid,
                "--query", "Reservations[0].Instances[0].{InstanceId:InstanceId,Type:InstanceType,State:State.Name,PublicIp:PublicIpAddress,LaunchTime:LaunchTime}",
                "--output", "json",
            ],
            capture_output=True,
            text=True,
        )
        print("EC2 State:", res.stdout.strip() if res.returncode == 0 else res.stderr.strip())
    else:
        print(f"No {ACTIVE_STATE_FILE.name} found.")

    print(f"\n--- Tail of {S3_PREFIX}/run.log ---")
    log_res = subprocess.run(
        ["aws", "s3", "cp", f"{S3_PREFIX}/run.log", "-", "--only-show-errors"],
        capture_output=True,
        text=True,
    )
    if log_res.returncode == 0:
        lines = log_res.stdout.splitlines()
        for line in lines[-40:]:
            print(line)
    else:
        print("(run.log not yet uploaded to S3)")
    return 0


def cmd_sync_results() -> int:
    LOCAL_OUT_DIR.mkdir(parents=True, exist_ok=True)
    print(f"Syncing {S3_PREFIX}/out/ -> {LOCAL_OUT_DIR} ...", flush=True)
    subprocess.run(
        ["aws", "s3", "sync", f"{S3_PREFIX}/out", str(LOCAL_OUT_DIR), "--only-show-errors"],
        check=True,
    )
    sums_path = LOCAL_OUT_DIR / "SHA256SUMS.txt"
    if not sums_path.is_file():
        print(f"[ERROR] Missing {sums_path}", file=sys.stderr)
        return 1

    all_ok = True
    for raw_line in sums_path.read_text(encoding="utf-8").splitlines():
        line = raw_line.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        if len(parts) != 2:
            print(f"[ERROR] Malformed SHA256SUMS line: {line}", file=sys.stderr)
            all_ok = False
            continue
        expected_hex, rel_name = parts[0].lower(), parts[1].lstrip("*").strip()
        target = LOCAL_OUT_DIR / rel_name
        if not target.is_file():
            print(f"[FAIL] Missing file: {target}", file=sys.stderr)
            all_ok = False
            continue
        h = hashlib.sha256()
        with target.open("rb") as f:
            while chunk := f.read(1024 * 1024):
                h.update(chunk)
        actual_hex = h.hexdigest().lower()
        if actual_hex != expected_hex:
            print(f"[FAIL] SHA256 mismatch for {rel_name}: expected {expected_hex}, got {actual_hex}", file=sys.stderr)
            all_ok = False
        else:
            print(f"[OK] {rel_name}: {actual_hex}")

    return 0 if all_ok else 1


def cmd_terminate() -> int:
    if not ACTIVE_STATE_FILE.is_file():
        print(f"No {ACTIVE_STATE_FILE.name} found; nothing to terminate.")
        return 0
    meta = json.loads(ACTIVE_STATE_FILE.read_text(encoding="utf-8"))
    iid = meta["instance_id"]
    reg = meta.get("region", REGION)
    print(f"Terminating ONLY recorded instance {iid} in {reg}...")
    subprocess.run(
        ["aws", "ec2", "terminate-instances", "--region", reg, "--instance-ids", iid],
        check=True,
    )
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Safe AWS r7a.16xlarge launcher for lean-silicon-ir full-RH spine.")
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--confirm-launch", action="store_true", help="Pack source, upload to S3, and launch on-demand r7a.16xlarge.")
    mode.add_argument("--status", action="store_true", help="Check EC2 state and fetch tail of S3 run.log.")
    mode.add_argument("--sync-results", action="store_true", help="Download S3 out/ to spine_bench/rh_full_aws/ and verify SHA256SUMS.txt.")
    mode.add_argument("--terminate", action="store_true", help="Terminate ONLY the instance recorded in aws/active_rh_spine.json.")
    args = ap.parse_args()

    if args.confirm_launch:
        return cmd_confirm_launch()
    if args.status:
        return cmd_status()
    if args.sync_results:
        return cmd_sync_results()
    if args.terminate:
        return cmd_terminate()
    return cmd_dry_run()


if __name__ == "__main__":
    raise SystemExit(main())
