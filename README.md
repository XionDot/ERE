<p align="center">
  <a href="https://sqetch.ai"><img src="site/og.png" alt="Sqetch: everything, reverse engineered" width="100%"></a>
</p>

<h3 align="center">Open a program, firmware, an app, a model or a website, and read how it works.</h3>

<p align="center">
  Functions become C in milliseconds, and Sqetch checks that C against the original.
</p>

<p align="center">
  <a href="#install">Install</a> &nbsp;&nbsp;|&nbsp;&nbsp;
  <a href="#works-with-your-agent">Agents</a> &nbsp;&nbsp;|&nbsp;&nbsp;
  <a href="#the-app">The app</a> &nbsp;&nbsp;|&nbsp;&nbsp;
  <a href="#ask-it-anything">Commands</a> &nbsp;&nbsp;|&nbsp;&nbsp;
  <a href="#checked-not-guessed">Results</a> &nbsp;&nbsp;|&nbsp;&nbsp;
  <a href="#what-it-opens">What it opens</a> &nbsp;&nbsp;|&nbsp;&nbsp;
  <a href="https://sqetch.ai">sqetch.ai</a>
</p>

<br>

## Install

**Mac and Linux**

```sh
curl -fsSL https://sqetch.ai/install.sh | sh
```

**Windows**, in PowerShell

```powershell
irm https://sqetch.ai/install.ps1 | iex
```

Then open the app:

```sh
ere gui
```

One program of 8 to 9 MB, in your own user folder. No admin rights, no project to set up, no index to build. The engine is called ERE, so the command is `ere`.

<details>
<summary><b>Other ways to install</b></summary>

<br>

**From this repository.** Needs Rust 1.89 or newer and a C compiler. On Windows, run `.\install.ps1 -Build` instead of the last line.

```sh
git clone https://github.com/XionDot/ERE.git
cd ERE
./install.sh --build
```

**With the source and the Claude Code skills.** Download [sqetch.zip](https://sqetch.ai/get/sqetch.zip), then:

```sh
unzip sqetch.zip && cd sqetch && ./install.sh
```

On Windows, run `powershell -ExecutionPolicy Bypass -File .\install.ps1` in the unzipped folder.

The ready-made programs are checked against their fingerprint before they are installed.

</details>

<br>

## Works with your agent

The installer connects Sqetch to **Claude Code**, **Codex**, **Gemini CLI** and **opencode**, whichever you have. Any other agent that speaks MCP can use it too: add a server with the command `ere mcp`.

<details>
<summary><b>Connect one by hand</b></summary>

<br>

| Agent | Command |
| :--- | :--- |
| Claude Code | `claude mcp add --scope user ere -- ~/.local/bin/ere mcp` |
| Codex | `codex mcp add ere -- ~/.local/bin/ere mcp` |
| Gemini CLI | `gemini mcp add --scope user ere ~/.local/bin/ere mcp` |
| opencode | `opencode mcp add ere -- ~/.local/bin/ere mcp` |

Newer versions of opencode also need `--global` before the `--`. On Windows, the program is `%LOCALAPPDATA%\Sqetch\ere.exe`.

</details>

<br>

## The app

<p align="center">
  <img src="site/app.webp" alt="The Sqetch app with git open: every function on a wall, and one of them shown as C that matched the original" width="100%">
</p>

Every function of a file is one line on the wall. Pick one and read it as C, machine code, flow or bytes. Take firmware apart, look inside a website, or compare two versions. The app runs on your computer and can only be reached from it.

<br>

## Ask it anything

| You want to know | Type |
| :--- | :--- |
| What is this file? | `ere identify FILE` |
| What can this program do? | `ere report FILE` |
| Where is this text used? | `ere find FILE "text"` |
| Who calls this function? | `ere callers FILE FUNCTION` |
| What does it look like as C? | `ere decompile FILE FUNCTION` |
| Does that C match the original? | `ere decompile FILE FUNCTION --check` |
| What changed between two versions? | `ere diff OLD NEW` |
| What is inside this firmware? | `ere unpack FILE FOLDER` |
| Is this model made from that one? | `ere model-diff A B` |
| How is this website built? | `ere site URL` |

Or ask your coding agent: *"Use ere on /usr/bin/git. What can it do, and what is still unknown?"*

<details>
<summary><b>More it can do</b></summary>

<br>

- **Rewrite a function in any language, and test it.** `cases` records what the original does, `verify` tests your version on fresh inputs, and `rewrite` has a language model try until it matches. Any model that runs from a command works, see [MODELS.md](MODELS.md).
- **Keep what you work out.** `note` names a function, and the name follows the same code into later builds. `learn` picks up names from a build that has symbols.
- **Get C that compiles on its own.** `decompile --deep` adds everything the function calls.
- **Look at a part inside a file.** `ere functions firmware.fd::DxeCore` or `ere show app.jar::com/example/Main.class main`. For bare code that says nothing about itself, add `--raw thumb:0x8000000`.
- **Read model weights.** `model` gives architecture, parameters, layers and quantization.
- **Publish a page.** `publish FOLDER` puts a folder online with Cloudflare Pages, through Cloudflare's own tool. You sign in there, and Sqetch never sees the account. Keys and `.env` files are left out. It needs Node.js.
- **Improve with use.** A private log in `~/.ere` keeps what was slow or failed, never paths or search text. `stats` sums it up.

`ere --help` lists every command.

</details>

<br>

## Checked, not guessed

`--check` compiles the C, runs it beside the original on random inputs, and tells you whether the result and the memory were the same. The original runs in a sandbox, never on your processor. Whatever could not be translated is listed at the top.

**All 2,772 functions of SQLite 3.45**

| Same as the original | Different on at least one input | Could not be tried |
| :---: | :---: | :---: |
| **2,296** | **9** | **467** |

**How long it takes**

| File | Full report | Find a text | One function as C |
| :--- | ---: | ---: | ---: |
| SQLite 3.45 | 11 ms | 3.2 ms | 3.4 ms |
| git 2.43 | 33 ms | 5.3 ms | 9.3 ms |
| OpenSSL libcrypto 3 | 34 ms | 4.9 ms | 13 ms |
| Python 3.13 | 230 ms | 29 ms | 159 ms |

<sub>Median of 15 runs on x86-64 Linux, 2 cores at 2.3 GHz, whole process.</sub>

<br>

## What it opens

| Kind | Formats |
| :--- | :--- |
| **Programs** | Linux, Windows and Mac, on x86, x86-64, ARM, ARM64, RISC-V, MIPS and PowerPC |
| **Bytecode** | Python 3.6 to 3.14, Java, WebAssembly |
| **Firmware** | UEFI, PC BIOS, U-Boot, Android boot, ESP32, microcontrollers and more |
| **File systems** | squashfs, ext2/3/4, FAT, ISO 9660, UBI and more |
| **Archives** | zip, apk, jar, Office files, tar, gzip, xz, zstd and more |
| **Model weights** | safetensors, GGUF |
| **Websites** | what a page is built with, who it talks to, its fonts, colours and files |

<details>
<summary><b>The full list for firmware, file systems and archives</b></summary>

<br>

- **Firmware:** UEFI, PC BIOS, graphics and network card ROMs, Intel flash images, device trees, U-Boot, FIT, Android boot, ESP32, UF2, Intel HEX, bare ARM microcontroller images, processor microcode, AMD, NVIDIA and Intel graphics firmware, several Wi-Fi chips
- **File systems:** squashfs, ext2/3/4, FAT, ISO 9660, cramfs, JFFS2, UBI, UBIFS, Android sparse, MBR and GPT disks
- **Archives:** zip (jar, apk, Office), tar, cpio, gzip, xz, bzip2, zstd, lz4, lzma

</details>

<br>

## Good to know

- **Your files stay yours.** They are only read, and nothing leaves your computer unless you ask for it: a website to look at, a page to publish, or code for a model to rewrite.
- **Lost names stay lost.** The C is written to do what the original does. It does not read like the source did.
- **Locked means locked.** Encrypted or packed code is reported as that, not opened.
- **Mac and Windows are new.** The tests ran on Linux. The Mac and Windows programs are built from the same source, but have not been tested there yet.

<details>
<summary><b>All the limits</b></summary>

<br>

- "Same" from `--check` means the same result and memory on the random inputs that ran, not on every input there is. Not every function can be tried by itself: about one in six in SQLite and bash cannot, and more than one in three in git. Those say "not checked" and why.
- AVX-512 and cryptography instructions are shown but not turned into C. 80-bit `long double` arithmetic is written as `double`, and the C says so.
- In files that do not list their functions (most Windows programs without symbols, bare firmware), functions are found by following calls, so some starts and ends may be wrong. The report says so.
- Pages that a website draws with scripts are described as they arrive, before the scripts run.
- It reads model files you have. It does not get weights out of a hosted model. It reads firmware, not the silicon of a chip.
- The tests ran on x86-64 Linux. The ARM64 Linux program gave the same answers under QEMU.

</details>

<br>

## License

[MIT](LICENSE). The packages and fonts it is built with keep their own licenses, listed in [LICENSES.txt](LICENSES.txt).
