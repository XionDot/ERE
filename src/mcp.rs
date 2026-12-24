//! The same commands as an MCP server: one JSON-RPC message per line on stdin and stdout.
use serde_json::{Value, json};
use std::io::{BufRead, Write};

/// name, command, description, [(argument, description, required)]
type Tool = (&'static str, &'static str, &'static str, &'static [(&'static str, &'static str, bool)]);
const FILE: (&str, &str, bool) = ("file", "Path to the file. A part inside it: firmware.fd::DxeCore, app.jar::Main.class, flash.bin::0x40000 (identify lists the parts)", true);
const TOOLS: &[Tool] = &[
    ("report", "report", "Start here. What is known about a binary: named, located, described and unknown functions, what it can do, source files named inside it, and which unknown functions are most worth naming.", &[FILE]),
    ("find", "find", "Find strings containing a text and the functions that use them.", &[FILE, ("text", "Text the string contains (case-sensitive)", true)]),
    ("callers", "callers", "Every place that calls, jumps to or takes the address of a function or imported library function.", &[FILE, ("function", "Function or import name, or 0x address", true)]),
    ("show", "show", "Disassemble one function with call targets, strings and source locations filled in.", &[FILE, ("function", "Name, or any 0x address inside the function", true)]),
    ("decompile", "decompile", "Turn one function into C. With deep, include everything it calls so the C compiles on its own. With check, compile that C and compare it with the original on random inputs in a sandbox; the first line then says whether it matched. Parts that could not be translated are listed at the top, never guessed.", &[FILE, ("function", "Name, or any 0x address inside the function", true)]),
    ("functions", "functions", "List every function with its size, name, callers and what is known about it. Use find or report first on large files.", &[FILE]),
    ("identify", "identify", "What any file is and what is inside it: programs, firmware images (UEFI, option ROMs, device trees, Android and U-Boot images, router flash, microcontrollers), file systems, bytecode, model weights, archives. Every part comes with its place, size and what it is for.", &[FILE]),
    ("unpack", "unpack", "Write every part of a firmware image, file system or archive to a folder.", &[FILE, ("folder", "Folder to write to", true)]),
    ("site", "site", "How a website is built: frameworks, libraries, third-party services, fonts, colours, security headers. Reads the public page only.", &[("url", "Address of the page", true), ("script", "Name of one of its files, to get that file laid out to read", false)]),
    ("note", "note", "Record what a function is once you have evidence. The name shows up in every later answer and carries over to other builds that contain the same code.", &[FILE, ("function", "0x address of the function", true), ("name", "Short name, such as parse_header", true), ("why", "The evidence, in one sentence", false)]),
    ("diff", "diff", "What changed between two builds, ignoring code that only moved.", &[("file", "Path to the older build", true), ("new", "Path to the newer build", true)]),
    ("cases", "cases", "Generate test cases that capture a function's exact behaviour, by running the original in a sandbox. Needs a signature like u32(crc:u32, data:bytes, n:len(data)); call with a wrong one to get the format. Use these to understand or document behaviour, or as the contract for a rewrite.", &[FILE, ("function", "Function name or 0x address", true), ("signature", "The function's shape, e.g. i32(s:str) or void(p:inout(64), n:len(p))", true)]),
    ("verify", "verify", "Check that a reimplementation matches the original on fresh test cases, in ANY language. The command after the signature is the rewrite; it reads cases on stdin and prints results (the exact protocol comes from `cases`). Reports the first differing inputs.", &[FILE, ("function", "Function name or 0x address", true), ("signature", "Same signature used for `cases`", true), ("command", "How to run the rewrite, as a shell command", true)]),
    ("rewrite", "rewrite", "Reimplement a function in another language and keep testing it against the original until it matches. The model is any command that reads a prompt on stdin and prints code, or a service that speaks the OpenAI chat format; set it with the `model` argument. Writes the verified source to disk.", &[FILE, ("function", "Function name or 0x address", true), ("signature", "The function's shape", true), ("lang", "Target language (c, rust, go, python, javascript, ...)", false), ("model", "Shell command that reads a prompt on stdin and prints code, such as: ollama run qwen2.5-coder. Or a service, as address#model: https://api.openai.com/v1#NAME, with its key in the environment variable SQETCH_API_KEY", true)]),
    ("model", "model", "Read a model weight file (safetensors or GGUF): parameter count, architecture, layers, and quantization. Does not download or run anything.", &[("file", "Path to a .safetensors or .gguf file", true)]),
    ("model_diff", "model-diff", "Compare two model weight files: whether one is a fine-tune, re-quantization or unrelated model, and which tensors changed.", &[("file", "First model file", true), ("new", "Second model file", true)]),
    ("learn", "learn", "Remember the function names in a file that has symbols, so the same code is recognised in stripped files.", &[FILE]),
    ("stats", "stats", "Speed and failures of past calls on this machine.", &[]),
];

fn call(p: &Value) -> Result<String, String> {
    let name = p["name"].as_str().unwrap_or("");
    let t = TOOLS.iter().find(|t| t.0 == name).ok_or_else(|| format!("no tool named {name}"))?;
    let a = &p["arguments"];
    let mut v = vec![];
    for (k, _, need) in t.3 { if matches!(*k, "command" | "model" | "lang") { if *need && a[k].as_str().is_none() { return Err(format!("missing argument: {k}")) } continue } match a[k].as_str() { Some(s) => v.push(s), None if *need => return Err(format!("missing argument: {k}")), None => {} } }
    let opt = crate::Opt { raw: a["raw"].as_str().map(String::from), limit: a["limit"].as_u64().map(|n| n as usize), run: a["command"].as_str().map(crate::shell).unwrap_or_default(), model: a["model"].as_str().map(String::from), lang: a["lang"].as_str().map(String::from), deep: a["deep"].as_bool().unwrap_or(false), check: a["check"].as_bool().unwrap_or(false), ..Default::default() };
    // One bad file must not take the server down with it.
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| crate::exec(t.1, &v, &opt))).unwrap_or_else(|_| Err("ERE hit a bug on this file. Please keep the file and report the call.".into()))
}

pub fn serve() {
    let mut out = std::io::stdout().lock();
    for l in std::io::stdin().lock().lines() {
        let Ok(l) = l else { return };
        let Ok(m) = serde_json::from_str::<Value>(&l) else { continue };
        let Some(id) = m.get("id").filter(|i| !i.is_null()) else { continue };
        let r = match m["method"].as_str().unwrap_or("") {
            "initialize" => Ok(json!({ "protocolVersion": m["params"]["protocolVersion"].as_str().unwrap_or("2025-06-18"), "capabilities": { "tools": {} }, "serverInfo": { "name": "ere", "version": env!("CARGO_PKG_VERSION") },
                "instructions": "Reverse engineering without waiting: programs for Linux, Windows and Mac (x86, ARM, RISC-V, MIPS, PowerPC), Python/Java/WebAssembly bytecode, firmware, model weights and websites. Files are only read, never run on this machine. Unknown file: identify. Program: report, then functions or find, callers and show; decompile gives C, and with check it is compiled and compared with the original. Record findings with note. To reimplement a function in another language: get its behaviour with cases, write the code, check it with verify until it passes. The output says what it could not work out; do not present that as known." })),
            "ping" => Ok(json!({})),
            "tools/list" => Ok(json!({ "tools": TOOLS.iter().map(|t| {
                let mut p = serde_json::Map::new();
                for (k, d, _) in t.3 { p.insert(k.to_string(), json!({ "type": "string", "description": d })); }
                if !matches!(t.0, "note" | "learn" | "stats" | "model" | "model_diff" | "rewrite" | "verify") { p.insert("limit".into(), json!({ "type": "integer", "description": "Most rows to return" })); }
                if matches!(t.0, "report" | "functions" | "find" | "callers" | "show" | "decompile" | "cases" | "verify") { p.insert("raw".into(), json!({ "type": "string", "description": "Only for bare code without a header: processor and load address, such as thumb:0x8000000. Processors: x64 x86 arm thumb arm64 mips mipsel ppc ppc64 ppc64le riscv32 riscv64" })); }
                if t.0 == "decompile" { p.remove("limit"); p.insert("deep".into(), json!({ "type": "boolean", "description": "Include every function it calls" })); p.insert("check".into(), json!({ "type": "boolean", "description": "Compile the C and compare it with the original" })); }
                json!({ "name": t.0, "description": t.2, "annotations": { "readOnlyHint": !matches!(t.0, "note" | "learn" | "rewrite" | "verify" | "unpack") }, "inputSchema": { "type": "object", "properties": p, "required": t.3.iter().filter(|a| a.2).map(|a| a.0).collect::<Vec<_>>() } })
            }).collect::<Vec<_>>() })),
            "tools/call" => { let (t, bad) = match call(&m["params"]) { Ok(t) => (t, false), Err(t) => (t, true) }; Ok(json!({ "content": [{ "type": "text", "text": t }], "isError": bad })) }
            x => Err(json!({ "code": -32601, "message": format!("unknown method {x}") })),
        };
        let m = match r { Ok(r) => json!({ "jsonrpc": "2.0", "id": id, "result": r }), Err(e) => json!({ "jsonrpc": "2.0", "id": id, "error": e }) };
        if writeln!(out, "{m}").and_then(|_| out.flush()).is_err() { return }
    }
}
