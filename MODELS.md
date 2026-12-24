# Using any LLM with `ere rewrite`

`ere rewrite` takes a model in one of two ways: a service with an API, or a command.

## Through an API

Any service that speaks the OpenAI chat format works. Write its address, a `#`, and the model's name, and put the key in `SQETCH_API_KEY`:

```sh
export SQETCH_API_KEY=...
ere rewrite <file> <function> "<signature>" --lang rust --model "https://api.openai.com/v1#MODEL"
```

| Service | Address |
| :--- | :--- |
| OpenAI | `https://api.openai.com/v1` |
| Anthropic | `https://api.anthropic.com/v1` |
| Google Gemini | `https://generativelanguage.googleapis.com/v1beta/openai` |
| OpenRouter | `https://openrouter.ai/api/v1` |
| Mistral | `https://api.mistral.ai/v1` |
| Groq | `https://api.groq.com/openai/v1` |
| Ollama on this computer | `http://localhost:11434/v1` (no key needed) |

The key goes only to the address you name. It is never written to disk or shown to other programs, and the code a model writes is run without it. Plain `http://` is accepted for this computer only.

## Through a command

A *model command* is any program that reads a prompt on standard input and prints a reply containing one fenced code block. ERE extracts the code, builds it, tests it against the original, and on failure sends the differences back for another round.

```
ere rewrite <file> <function> "<signature>" --lang rust --model "<your command>" --rounds 5
```

The command is yours, so ERE depends on no particular provider. Examples (each reads the prompt on stdin):

- **Claude Code**: `--model "claude -p"`
- **Codex**: `--model "codex exec --skip-git-repo-check -"`
- **A local model via Ollama**: `--model "ollama run qwen2.5-coder"`
- **Others**: any CLI or script that follows the same stdin→reply shape.

Tips: pick `--lang` explicitly for a predictable toolchain; raise `--rounds` for harder functions; the verified source is written under `--out` (default `ere-out/`). Every round tests on a *fresh* set of cases, so a model cannot pass by memorising earlier ones.

The app has the same thing under a function's "Test and rewrite" tab.
