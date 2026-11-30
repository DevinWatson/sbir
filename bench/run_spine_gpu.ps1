# Live AMD RX 7900 XTX SBIR Proof-Spine Optimizer Benchmark (Phase 9 Track 3)
# Follows workspace GPU safety & coordination rules:
#   - Acquires Global\CodexThetaDisplayGPU-slots-v1 before loading amdhip64
#   - Logs start & stop rows to $env:SBIR_GPU_BOARD_PATH (append-only)
#   - Verifies CUDA sm_80 LLVM IR has 0 floating-point instructions
#   - Runs full deterministic CPU replay (cpu_gpu_mismatches == 0)

$ErrorActionPreference = "Stop"
$Root = Split-Path -Parent $PSScriptRoot
$Board = "$env:SBIR_GPU_BOARD_PATH"
$RocmClang = "C:\Program Files\AMD\ROCm\6.4\bin\clang++.exe"

$OutJson = "$Root\bench\spine_gpu_results.json"
$BuildDir = "$Root\checker\sbir-gpu\build"
$HsacoPath = "$BuildDir\sbir_spine_gfx1100.hsaco"
$CudaIrPath = "$BuildDir\sbir_spine_sm80.ll"
$HostExe = "$BuildDir\sbir_spine_hip_host.exe"

New-Item -ItemType Directory -Force $BuildDir | Out-Null

Write-Host "=== [1/3] Compiling HIP .hsaco, CUDA sm_80 IR, and Host Runner ==="
& $RocmClang -x hip --cuda-device-only --offload-arch=gfx1100 -nogpuinc -nogpulib -DSBIR_HIP_NOGPUINC -O3 -std=c++17 `
    "$Root\checker\sbir-gpu\kernels\sbir_spine_gpu.hip" -o $HsacoPath
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

& $RocmClang -x cuda --cuda-device-only --cuda-gpu-arch=sm_80 -emit-llvm -S -nocudainc -nocudalib -DSBIR_CUDA_NOCUDAINC -O3 -std=c++17 `
    "$Root\checker\sbir-gpu\kernels\sbir_spine_cuda.cu" -o $CudaIrPath
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

$fpHits = Select-String -Path $CudaIrPath -Pattern '\b(fadd|fsub|fmul|fdiv|frem|fcmp|float|double)\b'
$fpCount = $fpHits.Count
if ($fpCount -ne 0) {
    throw "Floating-point instructions ($fpCount) found in CUDA sm_80 spine IR!"
}
Write-Host "CUDA sm_80 spine IR verified: 0 floating-point instructions."

g++ -O3 -std=c++17 "$Root\checker\sbir-gpu\src\sbir_spine_hip_host.cpp" -o $HostExe
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Host "=== [2/3] Running Live AMD RX 7900 XTX Proof-Spine Optimizer ==="
if (Test-Path $Board) {
    $tStart = (Get-Date).ToUniversalTime().ToString("yyyy-MM-ddTHH:mm:ssZ")
    Add-Content -Path $Board -Value "| $tStart (UTC) | requesting shared slot | lean-silicon-ir-spine | RX 7900 XTX gfx1100 SBIR Proof-Spine Optimizer (65536x64 Pareto inline search + 262144-node depth 3..8 clone miner, exact CPU replay); holding slot of Global\CodexThetaDisplayGPU-slots-v1; stop on HIP/runtime error or mismatch; no TDR/driver/display changes | lean-silicon-ir/bench/spine_gpu_results.json |"
}

$sw = [System.Diagnostics.Stopwatch]::StartNew()
$rc = 1
try {
    & $HostExe $HsacoPath $OutJson $fpCount
    $rc = $LASTEXITCODE
} finally {
    $sw.Stop()
    if (Test-Path $Board) {
        $tStop = (Get-Date).ToUniversalTime().ToString("yyyy-MM-ddTHH:mm:ssZ")
        $extra = ""
        if ($rc -eq 0 -and (Test-Path $OutJson)) {
            $r = Get-Content $OutJson -Raw | ConvertFrom-Json
            $extra = " pareto_evals=$($r.pareto_evals) best_expr_save=$($r.best_net_expr_save) cascades=$($r.best_cascade_count) clone_groups=$($r.clone_cross_decl_groups) mismatches=$($r.cpu_gpu_mismatches)"
        }
        Add-Content -Path $Board -Value "| $tStop (UTC) | stopped | lean-silicon-ir-spine | RX 7900 XTX gfx1100 SBIR Proof-Spine Optimizer: rc=$rc$extra wall_ms=$($sw.ElapsedMilliseconds); slot released; no TDR/driver/display changes | lean-silicon-ir/bench/spine_gpu_results.json |"
    }
}
if ($rc -ne 0) { exit $rc }

Write-Host "=== [3/3] Verifying Results ==="
$res = Get-Content $OutJson -Raw | ConvertFrom-Json
if ($res.cpu_gpu_mismatches -ne 0) {
    throw "FATAL: cpu_gpu_mismatches = $($res.cpu_gpu_mismatches) != 0"
}
if ($res.cuda_sm80_float_ops -ne 0) {
    throw "FATAL: cuda_sm80_float_ops = $($res.cuda_sm80_float_ops) != 0"
}
Write-Host "Spine GPU Benchmark PASSED: pareto_evals=$($res.pareto_evals), best_expr_save=$($res.best_net_expr_save), cascades=$($res.best_cascade_count), clone_cross_decl_groups=$($res.clone_cross_decl_groups), cpu_gpu_mismatches=$($res.cpu_gpu_mismatches), sm80_float_ops=$($res.cuda_sm80_float_ops)"
