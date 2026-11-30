<#
.SYNOPSIS
    Exports a spotless standalone copy of lean-silicon-ir/ to E:\lean-silicon-ir-release\
    (excluding all build/generated clutter and .git) and verifies it cleanly.
#>
param(
    [string]$Destination = "E:\lean-silicon-ir-release",
    [switch]$SkipCargoTest
)

$ErrorActionPreference = "Stop"
$SourceRoot = Split-Path -Parent $PSScriptRoot

$ExcludedDirs = @(
    ".git",
    "target",
    ".lake",
    "build",
    "spine_bench",
    "init_corpus_out",
    "init_corpus_opt",
    "fixtures",
    "lean_out",
    "lean_lower_out",
    "spot_check",
    "__pycache__",
    ".pytest_cache",
    ".mypy_cache"
)

$ExcludedExtensions = @(
    ".exe", ".o", ".obj", ".a", ".so", ".dll", ".dylib",
    ".hsaco", ".olean", ".ilean", ".sbirpack", ".sbir", ".sbview",
    ".ll", ".ptx", ".pyc", ".pyo", ".pdb", ".lib",
    ".vo", ".vok", ".vos", ".glob", ".aux", ".cache"
)

$ExcludedFileNames = @(
    "HANDOFF.md",
    "active_rh_spine.json",
    "active_rh_spine_v2.json"
)

Write-Host "=== Exporting Standalone lean-silicon-ir ==="
Write-Host "Source:      $SourceRoot"
Write-Host "Destination: $Destination"

if (Test-Path $Destination) {
    Write-Host "Wiping existing destination..."
    Remove-Item -Path $Destination -Recurse -Force
}
[System.IO.Directory]::CreateDirectory($Destination) | Out-Null

$copiedFiles = 0
$copiedBytes = [long]0

function Copy-CleanTree {
    param(
        [string]$CurrentSrc,
        [string]$CurrentDst
    )
    $entries = Get-ChildItem -Path $CurrentSrc -Force
    foreach ($entry in $entries) {
        if ($entry.PSIsContainer) {
            if ($ExcludedDirs -contains $entry.Name) {
                continue
            }
            $nextDst = Join-Path $CurrentDst $entry.Name
            [System.IO.Directory]::CreateDirectory($nextDst) | Out-Null
            Copy-CleanTree -CurrentSrc $entry.FullName -CurrentDst $nextDst
        } else {
            if (($ExcludedFileNames -contains $entry.Name) -or ($entry.Name -like "active_rh_spine*.json")) {
                continue
            }
            $ext = $entry.Extension.ToLowerInvariant()
            # Receipt inputs ship with their receipts so that `verify-receipt`
            # can re-run the checkers on them (receipts/inputs/*.sbir).
            $isReceiptInput = ($ext -eq ".sbir") -and ((Split-Path -Leaf $CurrentSrc) -eq "inputs") -and ((Split-Path -Leaf (Split-Path -Parent $CurrentSrc)) -eq "receipts")
            if (($ExcludedExtensions -contains $ext) -and -not $isReceiptInput) {
                continue
            }
            $dstFile = Join-Path $CurrentDst $entry.Name
            [System.IO.File]::Copy($entry.FullName, $dstFile, $true)
            $script:copiedFiles++
            $script:copiedBytes += $entry.Length
        }
    }
}

Copy-CleanTree -CurrentSrc $SourceRoot -CurrentDst $Destination

$mb = [math]::Round($copiedBytes / 1MB, 3)
Write-Host ("Exported {0} files ({1:N0} bytes / {2} MiB)" -f $copiedFiles, $copiedBytes, $mb) -ForegroundColor Green

# Verification 1: 0 nested .git directories
$gitDirs = @(Get-ChildItem -Path $Destination -Force -Recurse -Directory -Filter ".git")
if ($gitDirs.Count -ne 0) {
    throw "Found unexpected .git directories in export: $($gitDirs.FullName -join ', ')"
}
Write-Host "[PASS] 0 nested .git directories" -ForegroundColor Green

# Verification 2: 0 binary blobs (.exe, .o, .hsaco, .olean, .sbirpack, .sbir outside receipts/inputs, .sbview)
$bannedExtCheck = @(".exe", ".o", ".hsaco", ".olean", ".sbirpack", ".sbir", ".sbview")
$badBlobs = @(Get-ChildItem -Path $Destination -Force -Recurse -File | Where-Object {
    $ext = $_.Extension.ToLowerInvariant()
    $isReceiptInput = ($ext -eq ".sbir") -and ($_.Directory.Name -eq "inputs") -and ($_.Directory.Parent.Name -eq "receipts")
    ($bannedExtCheck -contains $ext) -and (-not $isReceiptInput)
})
if ($badBlobs.Count -ne 0) {
    throw "Found unexpected binary blobs in export: $($badBlobs.FullName -join ', ')"
}
Write-Host "[PASS] 0 unexpected binary blobs (receipts/inputs/*.sbir allowed)" -ForegroundColor Green

# Verification 3: Release readiness audit inside exported repo
$readinessScript = Join-Path $Destination "scripts\check_release_readiness.ps1"
if (Test-Path $readinessScript) {
    Write-Host "Running check_release_readiness.ps1 in exported repo..."
    & powershell -ExecutionPolicy Bypass -File $readinessScript
    if ($LASTEXITCODE -ne 0) {
        throw "check_release_readiness.ps1 failed inside exported repo with exit code $LASTEXITCODE"
    }
}

# Verification 4: cargo test --workspace --offline using temp --target-dir
if (-not $SkipCargoTest) {
    $tempTarget = Join-Path $env:TEMP "sbir-release-check"
    $checkerDir = Join-Path $Destination "checker"
    Write-Host "Running cargo test --workspace --offline (target-dir: $tempTarget)..."
    Push-Location $checkerDir
    try {
        & cargo test --workspace --offline --target-dir $tempTarget
        if ($LASTEXITCODE -ne 0) {
            throw "cargo test --workspace --offline failed with exit code $LASTEXITCODE"
        }
    } finally {
        Pop-Location
    }
    Write-Host "[PASS] cargo test --workspace --offline passed in exported repo" -ForegroundColor Green

    # Double-check no target/ was created inside exported repo
    if (Test-Path (Join-Path $checkerDir "target")) {
        throw "Unexpected target/ directory created inside $checkerDir"
    }
}

Write-Host ""
Write-Host ("STANDALONE EXPORT READY: {0} ({1} files, {2:N0} bytes / {3} MiB)" -f $Destination, $copiedFiles, $copiedBytes, $mb) -ForegroundColor Green
exit 0
