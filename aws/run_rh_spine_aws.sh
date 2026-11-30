#!/usr/bin/env bash
set -euo pipefail

# Hard 180-minute auto-terminate watchdog (on-demand r7a.8xlarge @ $2.45/hr; est $3.70-$6.45; hard cap $7.74)
sudo shutdown -h +180 "Hard 180m watchdog for lean-silicon-ir full RH spine run (cap \$7.74)" || true

export HOME=/root
export DEBIAN_FRONTEND=noninteractive

S3_PREFIX="${SBIR_S3_PREFIX:-s3://YOUR-STAGING-BUCKET/lean-silicon-ir/rh-full-v2}"
S3_RAW_FALLBACK="${SBIR_S3_RAW_FALLBACK:-s3://YOUR-STAGING-BUCKET/lean-silicon-ir/rh-full/raw}"
WORK="/mnt/work"
RAMWORK="/dev/shm/rh_work"
LOG="$WORK/run.log"

sudo mkdir -p "$WORK/raw" "$WORK/src" "$WORK/out" "$RAMWORK"
sudo chown -R ubuntu:ubuntu "$WORK" "$RAMWORK"
exec > >(tee -a "$LOG") 2>&1

sync_progress() {
  aws s3 cp "$LOG" "$S3_PREFIX/run.log" --only-show-errors >/dev/null 2>&1 || true
  if [ -d "$WORK/out" ]; then
    aws s3 sync "$WORK/out" "$S3_PREFIX/out" --only-show-errors >/dev/null 2>&1 || true
  fi
}

( while true; do sleep 60; sync_progress; done ) &
HEARTBEAT_PID=$!

cleanup() {
  local rc=$?
  set +e
  kill "$HEARTBEAT_PID" >/dev/null 2>&1 || true
  echo "=== [CLEANUP] Exiting with rc=$rc at $(date -u +%FT%TZ) ==="
  sync
  sleep 1
  aws s3 cp "$LOG" "$S3_PREFIX/run.log" --only-show-errors || true
  if [ -d "$WORK/out" ]; then
    aws s3 sync "$WORK/out" "$S3_PREFIX/out" --only-show-errors || true
  fi
  echo "=== [CLEANUP] Triggering self-termination (sudo shutdown -h now) ==="
  sudo shutdown -h now "lean-silicon-ir RH spine run finished (rc=$rc)" || true
}
trap cleanup EXIT

echo "=== [1/6] System & Toolchain Bootstrap ($(date -u +%FT%TZ)) ==="
echo "Cost envelope: r7a.8xlarge (32 vCPU, 256 GiB RAM, AMD EPYC, us-west-2) @ \$2.45/hr | est \$2.50-\$3.50 | hard cap \$7.74 (180m)"
nproc && free -h && df -h / /dev/shm

sudo apt-get update -qq
sudo apt-get install -y -qq build-essential curl git zstd jq unzip pkg-config libssl-dev

if ! command -v aws >/dev/null 2>&1; then
  curl -sSL "https://awscli.amazonaws.com/awscli-exe-linux-x86_64.zip" -o /tmp/awscliv2.zip
  unzip -q /tmp/awscliv2.zip -d /tmp
  /tmp/aws/install
  rm -rf /tmp/aws /tmp/awscliv2.zip
fi

if ! command -v cargo >/dev/null 2>&1; then
  curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --default-toolchain stable
fi
export PATH="/root/.cargo/bin:/usr/local/bin:$PATH"
rustc --version
cargo --version
sync_progress

echo "=== [2/6] Pull lean-silicon-ir source tarball & build sbir-spine + stock con-ron ($(date -u +%FT%TZ)) ==="
aws s3 cp "$S3_PREFIX/bundle/sbir_spine_src.tar.gz" "$WORK/sbir_spine_src.tar.gz" --only-show-errors
tar -xzf "$WORK/sbir_spine_src.tar.gz" -C "$WORK/src"

(cd "$WORK/src/tools/sbir-spine" && RUSTFLAGS="-C target-cpu=native" cargo build --release --offline)
SBIR_SPINE="$WORK/src/tools/sbir-spine/target/release/sbir-spine"
"$SBIR_SPINE" --help || true

if [ ! -d "$WORK/con-ron" ]; then
  git clone --depth 1 https://github.com/leanprover/con-ron.git "$WORK/con-ron"
fi
(cd "$WORK/con-ron" && RUSTFLAGS="-C target-cpu=native" cargo build --release)
CONRON="$WORK/con-ron/target/release/con-ron"
sync_progress

echo "=== [3/6] Download MIT RH export (solution.ndjson.zst + challenge.ndjson.zst) ($(date -u +%FT%TZ)) ==="
if aws s3 ls "$S3_PREFIX/raw/solution.ndjson.zst" >/dev/null 2>&1; then
  aws s3 cp "$S3_PREFIX/raw/solution.ndjson.zst" "$WORK/raw/solution.ndjson.zst" --only-show-errors
  aws s3 cp "$S3_PREFIX/raw/challenge.ndjson.zst" "$WORK/raw/challenge.ndjson.zst" --only-show-errors
elif aws s3 ls "$S3_RAW_FALLBACK/solution.ndjson.zst" >/dev/null 2>&1; then
  aws s3 cp "$S3_RAW_FALLBACK/solution.ndjson.zst" "$WORK/raw/solution.ndjson.zst" --only-show-errors
  aws s3 cp "$S3_RAW_FALLBACK/challenge.ndjson.zst" "$WORK/raw/challenge.ndjson.zst" --only-show-errors
else
  curl -fL --retry 3 -o "$WORK/raw/solution.ndjson.zst" "https://math.mit.edu/~drew/grh/solution.ndjson.zst"
  curl -fL --retry 3 -o "$WORK/raw/challenge.ndjson.zst" "https://math.mit.edu/~drew/grh/challenge.ndjson.zst"
  aws s3 cp "$WORK/raw/solution.ndjson.zst" "$S3_PREFIX/raw/solution.ndjson.zst" --only-show-errors || true
  aws s3 cp "$WORK/raw/challenge.ndjson.zst" "$S3_PREFIX/raw/challenge.ndjson.zst" --only-show-errors || true
fi
ls -lh "$WORK/raw/"

echo "Decompressing challenge.ndjson.zst to RAMDISK ($RAMWORK/challenge.ndjson)..."
zstd -dc --long=31 "$WORK/raw/challenge.ndjson.zst" > "$RAMWORK/challenge.ndjson"
ls -lh "$RAMWORK/challenge.ndjson"
df -h / /dev/shm
sync_progress

echo "=== [4/6] Run sbir-spine collapse-big v2 on full 1.065B-expr RH proof ($(date -u +%FT%TZ)) ==="
t0=$(date +%s)
zstd -dc --long=31 "$WORK/raw/solution.ndjson.zst" | RUST_MIN_STACK=268435456 "$SBIR_SPINE" collapse-big - \
  --challenge "$RAMWORK/challenge.ndjson" \
  --roots riemannHypothesis,riemannZeta_eq_zero_re,LFunction_ne_zero_of_half_lt_re,LFunction_eq_zero_re,LFunction_eq_zero_re_of_isPrimitive \
  --max-multi-uses 6 \
  --max-multi-size 96 \
  --inline-rounds 8 \
  --out-ndjson "$WORK/rh_spine.ndjson" \
  --report "$WORK/out/rh_spine_report.json" \
  --out-plan "$WORK/out/rh_spine_plan.json"
t1=$(date +%s)
echo "[collapse-big] Completed in $((t1 - t0))s"
ls -lh "$WORK/rh_spine.ndjson" "$WORK/out/rh_spine_report.json" "$WORK/out/rh_spine_plan.json"
rm -f "$WORK/raw/solution.ndjson.zst"
sync_progress

echo "=== [5/6] Verify collapsed full RH proof with stock unmodified con-ron ($(date -u +%FT%TZ)) ==="
t2=$(date +%s)
set +e
RUST_MIN_STACK=67108864 "$CONRON" --jobs=16 --verified --progress=15s \
  --compare "$RAMWORK/challenge.ndjson" "$WORK/rh_spine.ndjson" \
  > "$WORK/out/conron_rh_spine_verify.txt" 2>&1
conron_rc=$?
set -e
t3=$(date +%s)
echo "[con-ron] exited rc=$conron_rc in $((t3 - t2))s" | tee -a "$WORK/out/conron_rh_spine_verify.txt"
tail -n 40 "$WORK/out/conron_rh_spine_verify.txt" || true
rm -f "$RAMWORK/challenge.ndjson"
sync_progress

echo "=== [6/6] Compress rh_spine.ndjson, compute SHA256SUMS.txt, and sync to S3 ($(date -u +%FT%TZ)) ==="
zstd -T0 -9 -f "$WORK/rh_spine.ndjson" -o "$WORK/out/rh_spine.ndjson.zst"
rm -f "$WORK/rh_spine.ndjson"
(cd "$WORK/out" && sha256sum rh_spine.ndjson.zst rh_spine_report.json rh_spine_plan.json conron_rh_spine_verify.txt > SHA256SUMS.txt)
cat "$WORK/out/SHA256SUMS.txt"

if [ "$conron_rc" -ne 0 ]; then
  echo "[ERROR] con-ron verification failed with rc=$conron_rc"
  exit "$conron_rc"
fi

echo "=== [DONE] Full RH spine collapse & stock con-ron verification PASSED at $(date -u +%FT%TZ) ==="
