# Live AMD RX 7900 XTX 10,000+ Parallel SBIR v1 Certificate Benchmark
# Follows workspace GPU safety & coordination rules:
#   - Acquires Global\CodexThetaDisplayGPU-slots-v1 before loading amdhip64
#   - Logs start & stop rows to $env:SBIR_GPU_BOARD_PATH (append-only)
#   - Runs full deterministic CPU replay over all N certificates (cpu_gpu_mismatches == 0)
#   - Spot-checks 100 generated .sbir files against sbir-cli.exe (Rust) & sbir_micro_gcc.exe (C99)

param(
    [int]$Count = 10000,
    [int]$Seed = 20261126
)

$ErrorActionPreference = "Stop"
$Root = Split-Path -Parent $PSScriptRoot
$Board = "$env:SBIR_GPU_BOARD_PATH"
$RocmClang = "C:\Program Files\AMD\ROCm\6.4\bin\clang++.exe"

$PackPath = "$Root\bench\batch_10k.sbirpack"
$SpotDir = "$Root\bench\spot_check"
$OutJson = "$Root\bench\results_rx7900xtx.json"
$HsacoPath = "$Root\checker\sbir-gpu\build\sbir_batch_gfx1100.hsaco"
$BenchExe = "$Root\checker\sbir-gpu\build\sbir_hip_batch_bench.exe"
$CudaIrPath = "$Root\checker\sbir-gpu\build\sbir_batch_sm80.ll"

Write-Host "=== [1/4] Generating $Count distinct SBIR v1 certificates ==="
python "$Root\bench\gen_batch_certs.py" --count $Count --seed $Seed --out $PackPath --spot-dir $SpotDir --spot-count 100
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Host "=== [2/4] Spot-checking 100 .sbir files against sbir-cli.exe & sbir_micro_gcc.exe ==="
$spotMismatches = 0
Get-ChildItem "$SpotDir\*.sbir" | ForEach-Object {
    $f = $_.FullName
    $exp = if ($_.Name -match "_accept\.sbir$") { 0 } elseif ($_.Name -match "_reject\.sbir$") { 1 } else { 2 }
    & "$Root\checker\target\release\sbir-cli.exe" verify $f *> $null
    $r1 = $LASTEXITCODE
    & "$Root\checker\sbir-c99\build\sbir_micro_gcc.exe" $f *> $null
    $r2 = $LASTEXITCODE
    if ($r1 -ne $exp -or $r2 -ne $exp) {
        Write-Host "PARITY MISMATCH on $($_.Name): exp=$exp cli=$r1 c99=$r2"
        $spotMismatches++
    }
}
if ($spotMismatches -ne 0) { throw "Multi-checker spot parity failed with $spotMismatches mismatches!" }
Write-Host "100-file Rust/C99 parity check passed (0 mismatches)."

Write-Host "=== [3/4] Compiling HIP batch kernel (.hsaco), host bench, & CUDA sm_80 IR ==="
New-Item -ItemType Directory -Force "$Root\checker\sbir-gpu\build" | Out-Null
& $RocmClang -x hip --cuda-device-only --offload-arch=gfx1100 -nogpuinc -nogpulib -DSBIR_HIP_NOGPUINC -O3 -std=c++17 `
    "$Root\checker\sbir-gpu\kernels\sbir_hip_batch_kernel.hip" -o $HsacoPath
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

g++ -O3 -std=c++17 "$Root\checker\sbir-gpu\src\sbir_hip_batch_bench.cpp" -o $BenchExe
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

& $RocmClang -x cuda --cuda-device-only --cuda-gpu-arch=sm_80 -emit-llvm -S -nocudainc -nocudalib -DSBIR_CUDA_NOCUDAINC -O3 -std=c++17 `
    "$Root\checker\sbir-gpu\kernels\sbir_hip_batch_kernel.hip" -o $CudaIrPath
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

$fpHits = Select-String -Path $CudaIrPath -Pattern '\b(fadd|fsub|fmul|fdiv|frem|fcmp|float|double)\b'
if ($fpHits.Count -ne 0) { throw "Floating-point instructions found in CUDA sm_80 batch IR!" }
Write-Host "CUDA sm_80 batch IR verified: 0 floating-point instructions."

Write-Host "=== [4/4] Running Live AMD RX 7900 XTX Batch Benchmark ($Count certs) ==="
if (Test-Path $Board) {
    $tStart = (Get-Date).ToUniversalTime().ToString("yyyy-MM-ddTHH:mm:ssZ")
    Add-Content -Path $Board -Value "| $tStart (UTC) | requesting shared slot | lean-silicon-ir | SBIR v1 10k+ batch throughput benchmark ($Count distinct certs, gfx1100 + full CPU SDC replay); holding slot of Global\CodexThetaDisplayGPU-slots-v1; stop on HIP/runtime error or mismatch; no TDR/driver/display changes | lean-silicon-ir/bench/results_rx7900xtx.json |"
}

$sw = [System.Diagnostics.Stopwatch]::StartNew()
$rc = 1
try {
    & $BenchExe $HsacoPath $PackPath $OutJson
    $rc = $LASTEXITCODE
} finally {
    $sw.Stop()
    if (Test-Path $Board) {
        $tStop = (Get-Date).ToUniversalTime().ToString("yyyy-MM-ddTHH:mm:ssZ")
        Add-Content -Path $Board -Value "| $tStop (UTC) | stopped | lean-silicon-ir | SBIR v1 10k+ batch throughput benchmark ($Count distinct certs): rc=$rc wall_ms=$($sw.ElapsedMilliseconds); slot released; no TDR/driver/display changes | lean-silicon-ir/bench/results_rx7900xtx.json |"
    }
}
if ($rc -ne 0) { exit $rc }

$res = Get-Content $OutJson -Raw | ConvertFrom-Json
if ($res.cpu_gpu_mismatches -ne 0) {
    throw "FATAL: cpu_gpu_mismatches = $($res.cpu_gpu_mismatches) != 0"
}
Write-Host "Benchmark complete: $($res.num_certs) certs, cpu_gpu_mismatches=$($res.cpu_gpu_mismatches), speedup=$($res.speedup_gpu_vs_cpu_1t)x"
