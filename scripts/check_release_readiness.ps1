# Pure local release-readiness verification script for lean-silicon-ir.
# Checks community files, zero nested .git, zero external Cargo deps,
# Lean sorry/axiom hygiene, and JSON validity for arena & quorum receipts.

$ErrorActionPreference = "Stop"
$Root = Split-Path -Parent $PSScriptRoot
$failures = 0

function Report-Check {
    param(
        [string]$Name,
        [bool]$Passed,
        [string]$Detail = ""
    )
    if ($Passed) {
        Write-Host ("[PASS] {0}" -f $Name) -ForegroundColor Green
        if ($Detail) { Write-Host ("       {0}" -f $Detail) -ForegroundColor DarkGray }
    } else {
        Write-Host ("[FAIL] {0}" -f $Name) -ForegroundColor Red
        if ($Detail) { Write-Host ("       {0}" -f $Detail) -ForegroundColor Yellow }
        $script:failures++
    }
}

Write-Host "=== lean-silicon-ir Release Readiness Audit ==="

# 1. Required community and specification files
$requiredFiles = @(
    "README.md",
    "CONTRIBUTING.md",
    "CHANGELOG.md",
    "LICENSE-APACHE",
    "LICENSE-MIT",
    "lean-toolchain",
    "lakefile.toml",
    "arena\checker.json",
    "arena\Dockerfile",
    "arena\README.md",
    "docs\rfcs\RFC-001-kernel-elab-env-split.md",
    "docs\rfcs\RFC-002-kernel-conversion-trace.md",
    "docs\rfcs\RFC-003-deterministic-binary-eval-certs.md",
    "docs\rfcs\RFC-004-industrial-compiler-pipeline.md",
    "docs\HARDENING_AND_VERIFICATION.md",
    ".github\workflows\ci.yml"
)
$missingFiles = @()
foreach ($rel in $requiredFiles) {
    $full = Join-Path $Root $rel
    if (-not (Test-Path $full)) {
        $missingFiles += $rel
    }
}
Report-Check -Name "Required community, RFC, arena, and CI files present" `
    -Passed ($missingFiles.Count -eq 0) `
    -Detail ($(if ($missingFiles.Count -eq 0) { "$($requiredFiles.Count)/$($requiredFiles.Count) files found" } else { "Missing: $($missingFiles -join ', ')" }))

# 2. Zero nested .git directory inside lean-silicon-ir/
$nestedGit = Test-Path (Join-Path $Root ".git")
Report-Check -Name "Zero nested .git directory inside lean-silicon-ir/" `
    -Passed (-not $nestedGit) `
    -Detail ($(if ($nestedGit) { "Found unexpected .git directory in $Root" } else { "Clean (lives inside parent repository)" }))

# 3. Zero external Cargo dependencies in checker/ and tools/sbir-opt/
$cargoTomls = @(Get-ChildItem -Path (Join-Path $Root "checker") -Filter "Cargo.toml" -Recurse | ForEach-Object { $_.FullName })
$cargoTomls += (Join-Path $Root "tools\sbir-opt\Cargo.toml")

$extDeps = @()
foreach ($toml in $cargoTomls) {
    if (-not (Test-Path $toml)) {
        $extDeps += "Missing $toml"
        continue
    }
    $lines = Get-Content -Path $toml
    $inDeps = $false
    foreach ($rawLine in $lines) {
        $line = ($rawLine -replace '#.*$', '').Trim()
        if (-not $line) { continue }
        if ($line -match '^\[(.+)\]$') {
            $sec = $Matches[1].Trim()
            $inDeps = ($sec -eq 'dependencies' -or $sec -eq 'dev-dependencies' -or $sec -eq 'build-dependencies' -or $sec -eq 'workspace.dependencies')
            continue
        }
        if ($inDeps -and $line -match '^([A-Za-z0-9_\-]+)\s*=\s*(.+)$') {
            $depName = $Matches[1]
            $depSpec = $Matches[2]
            if ($depSpec -notmatch '\bpath\s*=') {
                $relToml = $toml.Substring($Root.Length + 1)
                $extDeps += "${relToml}: $depName = $depSpec"
            }
        }
    }
}
Report-Check -Name "Zero external crates.io dependencies in checker/ and tools/sbir-opt/" `
    -Passed ($extDeps.Count -eq 0) `
    -Detail ($(if ($extDeps.Count -eq 0) { "Checked $($cargoTomls.Count) Cargo.toml files (path-only)" } else { "External deps: $($extDeps -join '; ')" }))

function Strip-LeanCommentsAndStrings {
    param([string]$Text)
    # Remove block comments /- ... -/, line comments --..., and string literals "..."
    $noBlock = [regex]::Replace($Text, '/-[\s\S]*?-/', '')
    $noLine = [regex]::Replace($noBlock, '--[^\r\n]*', '')
    $noStr = [regex]::Replace($noLine, '"(?:\\.|[^"\\])*"', '""')
    return $noStr
}

# 4. Zero `sorry` in Lean Primitives, EvalVM, Verify, Examples (excluding HeaderStub.lean)
$leanDirs = @(
    "lean\SiliconIR\Primitives",
    "lean\SiliconIR\EvalVM",
    "lean\SiliconIR\Verify",
    "lean\SiliconIR\Examples"
)
$sorryHits = @()
foreach ($d in $leanDirs) {
    $dirPath = Join-Path $Root $d
    if (Test-Path $dirPath) {
        $files = Get-ChildItem -Path $dirPath -Filter "*.lean" -Recurse | Where-Object { $_.Name -ne "HeaderStub.lean" }
        foreach ($f in $files) {
            $raw = Get-Content -Path $f.FullName -Raw
            $code = Strip-LeanCommentsAndStrings $raw
            if ($code -match '\bsorry\b') {
                $relFile = $f.FullName.Substring($Root.Length + 1)
                $sorryHits += $relFile
            }
        }
    }
}
Report-Check -Name 'Zero `sorry` in Primitives/, EvalVM/, Verify/, Examples/' `
    -Passed ($sorryHits.Count -eq 0) `
    -Detail ($(if ($sorryHits.Count -eq 0) { "0 occurrences in code" } else { "Found: $($sorryHits -join ', ')" }))

# 5. Zero `ofReduceBool` / `native_decide` outside LowerTargets.lean (`badNativeDecide`) and PolicyGate.lean denylist
$allLeanFiles = Get-ChildItem -Path (Join-Path $Root "lean") -Filter "*.lean" -Recurse
$axiomHits = @()
foreach ($f in $allLeanFiles) {
    if ($f.Name -eq "PolicyGate.lean" -or $f.Name -eq "LowerTargets.lean") { continue }
    $raw = Get-Content -Path $f.FullName -Raw
    $code = Strip-LeanCommentsAndStrings $raw
    if ($code -match '\b(ofReduceBool|native_decide)\b') {
        $relFile = $f.FullName.Substring($Root.Length + 1)
        $axiomHits += "${relFile}: $($Matches[1])"
    }
}
Report-Check -Name 'Zero unexpected `ofReduceBool` / `native_decide` in lean/' `
    -Passed ($axiomHits.Count -eq 0) `
    -Detail ($(if ($axiomHits.Count -eq 0) { "Only intentional PolicyGate denylist & LowerTargets badNativeDecide" } else { "Unexpected: $($axiomHits -join '; ')" }))

# 6. Valid JSON in arena/checker.json and all receipts/*.receipt.json
$jsonFiles = @(Join-Path $Root "arena\checker.json")
$receiptDir = Join-Path $Root "receipts"
if (Test-Path $receiptDir) {
    $jsonFiles += (Get-ChildItem -Path $receiptDir -Filter "*.receipt.json" | ForEach-Object { $_.FullName })
}
$jsonErrors = @()
foreach ($jf in $jsonFiles) {
    try {
        $null = Get-Content -Path $jf -Raw | ConvertFrom-Json
    } catch {
        $relJf = $jf.Substring($Root.Length + 1)
        $jsonErrors += "${relJf}: $($_.Exception.Message)"
    }
}
Report-Check -Name "Valid JSON in arena/checker.json and receipts/*.receipt.json" `
    -Passed ($jsonErrors.Count -eq 0) `
    -Detail ($(if ($jsonErrors.Count -eq 0) { "Validated $($jsonFiles.Count) JSON files" } else { "Invalid: $($jsonErrors -join '; ')" }))

Write-Host ""
if ($failures -eq 0) {
    Write-Host "RELEASE READINESS: PASS (all 6 checks passed)" -ForegroundColor Green
    exit 0
} else {
    Write-Host "RELEASE READINESS: FAIL ($failures check(s) failed)" -ForegroundColor Red
    exit 1
}
