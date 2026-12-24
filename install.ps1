# Installs Sqetch (the program is called ere) for this user only, and connects it to Claude Code. No admin rights needed.
#   .\install.ps1          use the ready-made program
#   .\install.ps1 -Build   build it from the source here (needs Rust 1.89 or newer), after you changed something
# If Windows says scripts are not allowed, start it like this:
#   powershell -ExecutionPolicy Bypass -File .\install.ps1
param([switch]$Build)
$ErrorActionPreference = 'Stop'
$here = $PSScriptRoot
$dir = Join-Path $env:LOCALAPPDATA 'Sqetch'
New-Item -ItemType Directory -Force -Path $dir | Out-Null
if ($Build) {
  if (-not (Get-Command cargo -ErrorAction SilentlyContinue)) { throw 'Building needs Rust 1.89 or newer. Install it from https://rustup.rs and run this again.' }
  Push-Location $here
  try { cargo build --release; if ($LASTEXITCODE) { throw 'The build failed.' } } finally { Pop-Location }
  $new = Join-Path $here 'target\release\ere.exe'
} else {
  $new = Join-Path $here 'bin\sqetch-windows-x64.exe'
  $want = ((Get-Content (Join-Path $here 'bin\SHA256SUMS')) | Where-Object { $_ -match 'sqetch-windows-x64\.exe$' }).Split(' ')[0]
  if ((Get-FileHash -Algorithm SHA256 $new).Hash.ToLower() -ne $want) { throw 'The program does not match its fingerprint in bin\SHA256SUMS. Unzip the package again.' }
}
$exe = Join-Path $dir 'ere.exe'
Copy-Item -Force $new $exe
$path = [Environment]::GetEnvironmentVariable('Path', 'User')
if (-not (($path -split ';') -contains $dir)) {
  [Environment]::SetEnvironmentVariable('Path', (("$path".TrimEnd(';') + ';' + $dir).TrimStart(';')), 'User')
  $env:Path += ";$dir"
}
Write-Host "Installed $(& $exe --version) at $exe"
foreach ($s in 'ere', 'ere-refine') {
  $to = Join-Path $env:USERPROFILE ".claude\skills\$s"
  New-Item -ItemType Directory -Force -Path $to | Out-Null
  $text = [IO.File]::ReadAllText((Join-Path $here "skills\$s\SKILL.md")).Replace('@SOURCE@', $here)
  [IO.File]::WriteAllText((Join-Path $to 'SKILL.md'), $text)
}
Write-Host 'Installed the ere and ere-refine skills for Claude Code'
if (Get-Command claude -ErrorAction SilentlyContinue) {
  try { claude mcp remove --scope user ere 2>$null | Out-Null } catch {}
  claude mcp add --scope user ere -- $exe mcp | Out-Null
  Write-Host 'Connected to Claude Code. Restart it to use Sqetch there.'
} else {
  Write-Host 'Claude Code was not found. Once it is installed, run:'
  Write-Host "  claude mcp add --scope user ere -- `"$exe`" mcp"
}
Write-Host 'Start with: ere gui'
