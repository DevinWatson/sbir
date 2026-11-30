# Reproducible full-stack verification script for lean-silicon-ir (Tiers 1-5)
# Verifies:
#   1. Rust workspace tests (52+ incl. 42 paradox/soundness mutants) + pure `#![no_std]` + Miri
#   2. Lean 4.37 `lake build` (incl. SiliconIR.Verify 18 theorems) + `#print axioms` audit
#   3. Lean `silicon-emit` + `silicon-lower` (PolicyGate + alpha-invariance + inductives)
#   4. `leanprover/lean-kernel-arena` 10-case NDJSON suite (`verify` + `--arena` stdin)
#   5. Build Host C++, strict ISO C99 (GCC + Clang), AMD HIP `.hsaco`, NVIDIA CUDA `sm_80` IR (0 floats)
#   6. 1,000-case 4-way differential fuzzer + 5-way (or 6-way with `-RunHipGpu`) cryptographic quorum receipts

param(
    [switch]$RunHipGpu
)

$ErrorActionPreference = "Stop"
$Root = Split-Path -Parent $PSScriptRoot
Set-Location $Root

Write-Host "=== [1/7] Rust Checker Workspace Tests + pure no_std + Miri ==="
Push-Location "$Root\checker"
cargo test --workspace --offline
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
cargo check -p sbir-format --no-default-features --offline
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
cargo +nightly miri test -p sbir-format --offline
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
cargo build --release -p sbir-cli --offline
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
Pop-Location

Write-Host "=== [2/7] Lean 4.37 Build + Axiom Audit (Examples + SiliconIR.Verify) ==="
lake build
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
$axOut = lake env lean lean/SiliconIR/AxiomAudit.lean
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
$axOut | ForEach-Object { Write-Host $_ }
$verifyAxOut = lake env lean lean/SiliconIR/Verify.lean
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
$verifyAxOut | ForEach-Object { Write-Host $_ }
if ((($axOut + $verifyAxOut) | Out-String) -match "sorryAx|ofReduceBool|native_decide|trustCompiler") {
    throw "FORBIDDEN AXIOM DETECTED IN AXIOM AUDIT!"
}

Write-Host "=== [3/7] Emit & Lower SBIR Certificates ==="
.\checker\target\release\sbir-cli.exe emit-fixtures fixtures
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
.\.lake\build\bin\silicon-emit.exe lean_out
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
lake env .\.lake\build\bin\silicon-lower.exe lean_lower_out
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Host "=== [4/7] Lean Kernel Arena NDJSON Suite (CIC kernel; accept=0, invalid=1, decline=2) ==="
# Expected exit code comes from the file-name prefix: accept_* -> 0, invalid_* -> 1, decline_* -> 2.
foreach ($f in Get-ChildItem "arena\tests\*.ndjson") {
    if ($f.Name -like "accept_*") { $exp = 0 }
    elseif ($f.Name -like "invalid_*") { $exp = 1 }
    elseif ($f.Name -like "decline_*") { $exp = 2 }
    else { throw "Arena test $($f.Name) has no accept_/invalid_/decline_ prefix" }
    $prevEap = $ErrorActionPreference
    $ErrorActionPreference = "Continue"
    $vOut = .\checker\target\release\sbir-cli.exe verify $f.FullName 2>&1
    $vCode = $LASTEXITCODE
    $aOut = Get-Content $f.FullName -Raw | .\checker\target\release\sbir-cli.exe --arena 2>&1
    $aCode = $LASTEXITCODE
    $ErrorActionPreference = $prevEap
    Write-Host ("{0,-54} verify={1} arena={2} expected={3}" -f $f.Name, $vCode, $aCode, $exp)
    if ($vCode -ne $exp -or $aCode -ne $exp) { throw "Arena mismatch on $($f.Name)" }
}

Write-Host "=== [5/7] Build Host C++, Strict ISO C99 (GCC + Clang), HIP & CUDA IR ==="
New-Item -ItemType Directory -Force "$Root\checker\sbir-gpu\build" | Out-Null
New-Item -ItemType Directory -Force "$Root\checker\sbir-c99\build" | Out-Null

g++ -O3 -std=c++17 "$Root\checker\sbir-gpu\src\sbir_host_ref.cpp" -o "$Root\checker\sbir-gpu\build\sbir_host_ref.exe"
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

gcc -std=c99 -O2 -Wall -Wextra -Werror -pedantic "$Root\checker\sbir-c99\sbir_micro.c" "$Root\checker\sbir-c99\sbir_micro_cli.c" -o "$Root\checker\sbir-c99\build\sbir_micro_gcc.exe"
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

$rocmClangC = "C:\Program Files\AMD\ROCm\6.4\bin\clang.exe"
if (Test-Path $rocmClangC) {
    & $rocmClangC -std=c99 -O2 -Wall -Wextra -Werror -pedantic "$Root\checker\sbir-c99\sbir_micro.c" "$Root\checker\sbir-c99\sbir_micro_cli.c" -o "$Root\checker\sbir-c99\build\sbir_micro_clang.exe"
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}

$rocmClang = "C:\Program Files\AMD\ROCm\6.4\bin\clang++.exe"
$hasRocm = Test-Path $rocmClang
if ($hasRocm) {
    & $rocmClang -x hip --cuda-device-only --offload-arch=gfx1100 -nogpuinc -nogpulib -DSBIR_HIP_NOGPUINC -O3 -std=c++17 "$Root\checker\sbir-gpu\kernels\sbir_hip_kernel.hip" -o "$Root\checker\sbir-gpu\build\sbir_gfx1100.hsaco"
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    g++ -O3 -std=c++17 "$Root\checker\sbir-gpu\src\sbir_hip_host.cpp" -o "$Root\checker\sbir-gpu\build\sbir_hip_host.exe"
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    & $rocmClang -x cuda --cuda-device-only --cuda-gpu-arch=sm_80 -emit-llvm -S -nocudainc -nocudalib -DSBIR_CUDA_NOCUDAINC -O3 -std=c++17 "$Root\checker\sbir-gpu\kernels\sbir_cuda_kernel.cu" -o "$Root\checker\sbir-gpu\build\sbir_sm80.ll"
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    $fpHits = Select-String -Path "$Root\checker\sbir-gpu\build\sbir_sm80.ll" -Pattern '\b(fadd|fsub|fmul|fdiv|frem|fcmp|float|double)\b'
    if ($fpHits.Count -ne 0) { throw "Floating-point instructions found in CUDA sm_80 IR!" }
    Write-Host "CUDA sm_80 IR verified: 0 floating-point instructions."
}

Write-Host "=== [6/7] 1,000-Case 4-Way Differential Fuzzer ==="
python "$Root\fuzz\diff_fuzz.py" --seed 42 --cases 1000
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Host "=== [7/7] Multi-Compiler Cryptographic Quorum Certification ==="
$evalSbir = @(
    Get-ChildItem "$Root\receipts\inputs\accept_*.sbir", "$Root\receipts\inputs\reject_*.sbir", "$Root\receipts\inputs\lean_*.sbir"
) | ForEach-Object { $_.FullName }
$typingSbir = @(
    Get-ChildItem "$Root\receipts\inputs\MyAnd.sbir", "$Root\receipts\inputs\MyBool.sbir", "$Root\receipts\inputs\impTrans*.sbir", "$Root\receipts\inputs\polyId.sbir", "$Root\receipts\inputs\propId*.sbir"
) | ForEach-Object { $_.FullName }

if ($RunHipGpu -and $hasRocm) {
    $board = "$env:SBIR_GPU_BOARD_PATH"
    if (Test-Path $board) {
        $tStart = (Get-Date).ToUniversalTime().ToString("yyyy-MM-ddTHH:mm:ssZ")
        Add-Content -Path $board -Value "| $tStart (UTC) | requesting shared slot | lean-silicon-ir | verify_all 6-way quorum (13 certifiable .sbir files, hardened gfx1100 kernel + SDC check); holding slot of Global\CodexThetaDisplayGPU-slots-v1; stop on HIP/runtime error or mismatch; no TDR/driver/display changes | lean-silicon-ir/checker/sbir-gpu/build/sbir_gfx1100.hsaco |"
    }
    $sw = [System.Diagnostics.Stopwatch]::StartNew()
    python "$Root\quorum\sbir_quorum.py" certify @evalSbir --out-dir "$Root\receipts" --with-hip-gpu --min-quorum 3
    $qRc1 = $LASTEXITCODE
    python "$Root\quorum\sbir_quorum.py" certify @typingSbir --out-dir "$Root\receipts" --with-hip-gpu --min-quorum 2
    $qRc2 = $LASTEXITCODE
    $sw.Stop()
    if (Test-Path $board) {
        $tEnd = (Get-Date).ToUniversalTime().ToString("yyyy-MM-ddTHH:mm:ssZ")
        Add-Content -Path $board -Value "| $tEnd (UTC) | stopped | lean-silicon-ir | verify_all 6-way quorum (13 .sbir files): rc=$qRc1/$qRc2 wall_ms=$($sw.ElapsedMilliseconds); slot released; no TDR/driver/display changes | lean-silicon-ir/checker/sbir-gpu/build/sbir_gfx1100.hsaco |"
    }
    if ($qRc1 -ne 0 -or $qRc2 -ne 0) { exit 1 }
} else {
    $scratchReceipts = Join-Path $env:TEMP "sbir-verify-all-receipts"
    New-Item -ItemType Directory -Force $scratchReceipts | Out-Null
    python "$Root\quorum\sbir_quorum.py" certify @evalSbir --out-dir $scratchReceipts --min-quorum 3
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    python "$Root\quorum\sbir_quorum.py" certify @typingSbir --out-dir $scratchReceipts --min-quorum 2
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}

$allReceipts = Get-ChildItem "$Root\receipts\*.receipt.json" | ForEach-Object { $_.FullName }
python "$Root\quorum\sbir_quorum.py" verify-receipt @allReceipts
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Host "=== [8/8] Phase 7 Industrial Compiler Pipeline (sbir-opt, silicon-pipeline, merge_train) ==="
Push-Location "$Root\tools\sbir-opt"
cargo test --offline
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
cargo build --release --offline
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
Pop-Location
lake build silicon-pipeline
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
lake env .\.lake\build\bin\silicon-pipeline.exe self-test
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
python "$Root\scripts\merge_train.py" --self-test
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Host "ALL TIERS 1-5 + PHASE 7 CHECKS PASSED ($($allSbir.Count)/$($allSbir.Count) certificates verified with 0 disagreements)!"
