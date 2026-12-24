# Sqetch: everything, reverse engineered

Open a program, firmware, an app, a model or a website and read how it works. The engine is called ERE, so the command is `ere`.

Sqetch reads the original bytes and answers straight away. There is no index to build and no project to set up. Files are only read. The few things that need to run a function do so in a sandbox, never on your processor.

## Install

On a Mac or Linux:

```sh
curl -fsSL https://sqetch.ai/install.sh | sh
```

On Windows, in PowerShell:

```powershell
irm https://sqetch.ai/install.ps1 | iex
```

Both put one program in your user folder, check its fingerprint and connect it to Claude Code.

**With the source and the Claude Code skills.** Download [sqetch.zip](https://sqetch.ai/get/sqetch.zip), then `unzip sqetch.zip && cd sqetch && ./install.sh`. The ready-made programs are in its `bin` folder. On Windows, run `powershell -ExecutionPolicy Bypass -File .\install.ps1` in the unzipped folder.

**From a clone, or after changing the source.** `./install.sh --build` (needs Rust 1.89 or newer and a C compiler). On Windows, `.\install.ps1 -Build`.

Then try `ere gui`, or in Claude Code: "Use ere on /usr/bin/git. What can it do, and what is still unknown?"

## What it opens

| | |
| --- | --- |
| Programs | Linux, Windows and Mac. x86, x86-64, ARM, ARM64, RISC-V, MIPS, PowerPC |
| Bytecode | Python 3.6 to 3.14, Java classes, WebAssembly |
| Firmware | UEFI, PC BIOS, graphics and network card ROMs, Intel flash images, device trees, U-Boot, FIT, Android boot, ESP32, UF2, Intel HEX, bare ARM microcontroller images, processor microcode, AMD/NVIDIA/Intel graphics firmware, several Wi-Fi chips |
| File systems | squashfs, ext2/3/4, FAT, ISO 9660, cramfs, JFFS2, UBI, UBIFS, Android sparse, MBR and GPT disks |
| Archives | zip (jar, apk, Office), tar, cpio, gzip, xz, bzip2, zstd, lz4, lzma |
| Model weights | safetensors, GGUF |
| Websites | what a page is built with, the companies it talks to, its colours, fonts, files and protection |

`ere identify FILE` says what anything is and what is inside it. A part inside a file works anywhere a file does: `ere functions firmware.fd::DxeCore`, `ere show app.jar::com/example/Main.class main`. For bare code that says nothing about itself, add `--raw thumb:0x8000000`.

## What it does

**The app.** `ere gui` opens a window: every function of a file as one line on a wall, C, machine code, flow and bytes side by side, firmware taken apart, websites, comparing versions. It runs on your computer and can only be reached from it.

**Know a program.** `report` says which functions are named, located or unknown, what the program can do, and what to look at first. `functions` lists them all, with known algorithms recognised (AES, SHA, CRC, deflate and others). `find` a text, `callers` to walk up, `show` to read one, `diff` for two versions. `note` what you work out: the name follows the same code into later builds.

**Turn functions into C, and check it.** `decompile FILE FN` writes C. `--deep` adds everything it calls so it compiles on its own. `--check` compiles that C and runs it beside the original on random inputs, memory full of pointers included, and the first line says whether they gave the same result, left the same memory and printed the same. What could not be translated is listed at the top, never guessed.

**Reimplement a function in any language, and prove it.** `cases` writes down the original's exact behaviour as test cases. `verify` checks your version, in any language, on fresh ones and shows the first inputs that differ. `rewrite` hands the job to a language model and feeds the failures back until it matches. The model is any command that reads a prompt and prints code, see `MODELS.md`.

**Read model weights.** `model` gives architecture, parameters, layers and quantization. `model-diff` says whether one model is a fine-tune or re-quantization of another.

**Publish your own pages.** `ere publish FOLDER` puts a folder of yours online with Cloudflare Pages, through Cloudflare's own tool. You sign in there; Sqetch never sees the account. Keys and `.env` files are left out. It needs Node.js.

## What to know

- Names, comments and types that were removed from a program are gone. The C does the same thing as the original; it does not read the same.
- Encrypted and packed code is reported as that, not opened. AVX-512 and cryptography instructions are shown but not turned into C. 80-bit `long double` arithmetic is written as `double`, and the C says so.
- In files that do not list their functions (most Windows programs without symbols, bare firmware), functions are found by following calls, so some starts and ends may be wrong. The report says so.
- "Same" from `--check` means same result and memory on the random inputs that ran, not on every input there is. Not every function can be tried by itself: about one in six in SQLite and bash, more than one in three in git. Those say "not checked" and why.
- Pages that a website draws with scripts are described as they arrive, before the scripts run.
- It reads model files you have. It does not get weights out of a hosted model. It reads firmware, not the silicon of a chip.
- The Windows and Mac programs in `bin` are built from the same source as the Linux ones. The tests ran on x86-64 Linux, and the ARM64 Linux one gave the same answers under QEMU. The Windows and Mac ones have been built but not yet run on such a machine.

## Getting better as you use it

ERE keeps a private log in `~/.ere` of what was slow or failed: tool, size, time, never paths or search text. `ere stats` sums it up. In Claude Code, say "refine ERE" and it fixes one thing at a time, keeping a change only if `check.py` still passes. `ere learn` on a build with symbols teaches names that then show up in stripped builds.

## License

Sqetch is open source under the [MIT license](LICENSE). The packages and fonts it is built with keep their own licenses, listed in [LICENSES.txt](LICENSES.txt).
