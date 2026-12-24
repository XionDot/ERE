#!/usr/bin/env bash
# Installs Sqetch (the program is called ere) for this user only, and connects it to the coding agents you have. No admin rights needed.
#   ./install.sh           use the ready-made program for this machine, or build it if there is none
#   ./install.sh --build   build it from the source here (needs Rust 1.89 or newer), after you changed something
# Safe to run again.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
dest="$HOME/.local/bin"
mkdir -p "$dest"
case "$(uname -s) $(uname -m)" in
  "Darwin arm64") ready=sqetch-mac-arm64 ;;
  "Darwin x86_64") ready=sqetch-mac-x64 ;;
  "Linux x86_64") ready=sqetch-linux-x64 ;;
  "Linux aarch64" | "Linux arm64") ready=sqetch-linux-arm64 ;;
  *) ready="" ;;
esac
sum() { if command -v sha256sum >/dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d' ' -f1; }

if [ "${1:-}" != "--build" ] && [ -n "$ready" ] && [ -f "$here/bin/$ready" ]; then
  if [ "$(sum "$here/bin/$ready")" != "$(awk -v f="$ready" '$2 == f { print $1 }' "$here/bin/SHA256SUMS")" ]; then
    echo "bin/$ready does not match its fingerprint in bin/SHA256SUMS. Unzip the package again, or build with ./install.sh --build." >&2
    exit 1
  fi
  new="$here/bin/$ready"
elif command -v cargo >/dev/null; then
  echo "Building. The first time takes a few minutes."
  (cd "$here" && cargo build --release --quiet)
  new="$here/target/release/ere"
else
  echo "Building needs Rust 1.89 or newer. Install it from https://rustup.rs and run this again." >&2
  exit 1
fi
# Replace by rename, so a running copy is not disturbed.
cp "$new" "$dest/ere.new" && chmod 755 "$dest/ere.new" && mv -f "$dest/ere.new" "$dest/ere"
ln -sf ere "$dest/sqetch"
# macOS marks what a browser downloaded and refuses to start it until you agree. That is your decision, so it is only pointed out here.
if command -v xattr >/dev/null && xattr -p com.apple.quarantine "$dest/ere" >/dev/null 2>&1; then
  echo "macOS will not start $dest/ere yet, because it came from a download and is not signed by Apple. If you trust it, allow it with:"
  echo "  xattr -d com.apple.quarantine $dest/ere"
  echo "Then run ./install.sh again."
  exit 0
fi
echo "Installed $("$dest/ere" --version) at $dest/ere"

skills="$HOME/.claude/skills"
for s in ere ere-refine; do
  mkdir -p "$skills/$s"
  awk -v src="$here" '{ i = index($0, "@SOURCE@"); if (i) $0 = substr($0, 1, i - 1) src substr($0, i + 8); print }' "$here/skills/$s/SKILL.md" > "$skills/$s/SKILL.md"
done
echo "Installed the ere and ere-refine skills for Claude Code"

# Each coding agent keeps its own list of tools, so each is told through its own command. They get empty input, because this script may itself be arriving on it.
on=""
tell() { who="$1"; shift; if "$@" </dev/null >/dev/null 2>&1; then on="${on:+$on, }$who"; else echo "$who is here but could not be connected. Add this to it by hand: $dest/ere mcp"; fi; }
# Newer versions of opencode need --global to reach every project, older ones do not know it.
add_opencode() { opencode mcp add ere --global -- "$dest/ere" mcp || opencode mcp add ere -- "$dest/ere" mcp; }
if command -v claude >/dev/null 2>&1; then
  claude mcp remove --scope user ere </dev/null >/dev/null 2>&1 || true
  tell "Claude Code" claude mcp add --scope user ere -- "$dest/ere" mcp
fi
if command -v codex >/dev/null 2>&1; then tell "Codex" codex mcp add ere -- "$dest/ere" mcp; fi
if command -v gemini >/dev/null 2>&1; then tell "Gemini CLI" gemini mcp add --scope user ere "$dest/ere" mcp; fi
if command -v opencode >/dev/null 2>&1; then tell "opencode" add_opencode; fi
if [ -n "$on" ]; then echo "Connected to $on. Restart your agent to use Sqetch there."; fi
echo "Any other agent that speaks MCP can use it too. Its command is: $dest/ere mcp"
case ":$PATH:" in
  *":$dest:"*) echo "Start with: ere gui" ;;
  *) echo "Start with: $dest/ere gui"
     echo "To type just ere, add this line to your shell's start-up file:"
     echo "  export PATH=\"\$HOME/.local/bin:\$PATH\"" ;;
esac
