# Installs elan (if missing), pins Mathlib on first run, downloads the Mathlib
# cache and builds the project. Run from any folder:
#   powershell -ExecutionPolicy Bypass -File lean\setup.ps1
$ErrorActionPreference = 'Stop'
Set-Location $PSScriptRoot

if (-not (Get-Command lake -ErrorAction SilentlyContinue)) {
    $init = Join-Path $env:TEMP 'elan-init.ps1'
    Invoke-WebRequest 'https://raw.githubusercontent.com/leanprover/elan/master/elan-init.ps1' -OutFile $init
    & $init -NoPrompt 1 -DefaultToolchain none
    $env:Path = "$env:USERPROFILE\.elan\bin;$env:Path"
}

# First run only: use the same Lean version as current Mathlib, then pin it.
# Afterwards lean-toolchain and lake-manifest.json are committed and reused.
if (-not (Test-Path 'lake-manifest.json')) {
    Invoke-WebRequest 'https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain' -OutFile 'lean-toolchain'
    lake update
}

lake exe cache get
lake build
