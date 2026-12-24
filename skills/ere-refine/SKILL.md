---
name: ere-refine
description: Make ERE itself faster or better at identifying functions, using its own usage log and test script. Use when the user says ERE is slow, missed something, failed on a file, or asks to refine, tune or improve ERE.
---

# Refining ERE

The source is in `@SOURCE@`. If there is a `CLAUDE.md` there, read it first.

1. Run `ere stats`. Pick ONE target: the slowest tool, the most common failure, or a file with many unknowns. If the user named a problem, take that one.
2. Reproduce it on a real file. Add that file's path to `corpus.txt` so it is tested from now on.
3. Run `python3 check.py` before changing anything, to confirm the starting point is clean.
4. Measure where the time goes before editing. Say what you expect the change to gain.
5. Make one change. Run `python3 check.py` again.
6. Keep it only if the check passes and the target improved. Otherwise revert it, and write what you tried and what it measured under "Tried and dropped" in `CLAUDE.md`, or in `NOTES.md` if there is none.
7. When it passes: `python3 check.py --save`, then `./install.sh --build`. The user must restart Claude Code for the MCP server to use the new build.

Report the before and after numbers from `check.py`, including anything that got worse. Never loosen a check to make a change pass.
