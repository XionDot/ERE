# Installs Sqetch (the program is called ere) for this user only, and connects it to the coding agents you have. No admin rights needed.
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
# Each coding agent keeps its own list of tools, so each is told through its own command.
function Tell($tool, $how) {
  if (-not (Get-Command $tool -ErrorAction SilentlyContinue)) { return $false }
  $ErrorActionPreference = 'Continue' # Some of them write notes to the error stream when all is well.
  $null | & $tool @how 2>&1 | Out-Null
  return ($LASTEXITCODE -eq 0)
}
$on = @()
Tell claude @('mcp', 'remove', '--scope', 'user', 'ere') | Out-Null
if (Tell claude @('mcp', 'add', '--scope', 'user', 'ere', '--', $exe, 'mcp')) { $on += 'Claude Code' }
if (Tell codex @('mcp', 'add', 'ere', '--', $exe, 'mcp')) { $on += 'Codex' }
if (Tell gemini @('mcp', 'add', '--scope', 'user', 'ere', $exe, 'mcp')) { $on += 'Gemini CLI' }
# Newer versions of opencode need --global to reach every project, older ones do not know it.
if ((Tell opencode @('mcp', 'add', 'ere', '--global', '--', $exe, 'mcp')) -or (Tell opencode @('mcp', 'add', 'ere', '--', $exe, 'mcp'))) { $on += 'opencode' }
if ($on) { Write-Host "Connected to $($on -join ', '). Restart your agent to use Sqetch there." }
Write-Host "Any other agent that speaks MCP can use it too. Its command is: `"$exe`" mcp"
Write-Host 'Start with: ere gui'
