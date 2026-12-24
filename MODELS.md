# Using any LLM with `ere rewrite`

`ere rewrite` needs a *model command*: any program that reads a prompt on standard input and prints a reply containing one fenced code block. ERE extracts the code, builds it, tests it against the original, and on failure sends the differences back for another round.

```
ere rewrite <file> <function> "<signature>" --lang rust --model "<your command>" --rounds 5
```

The command is yours, so ERE depends on no particular provider. Examples (each reads the prompt on stdin):

- **Claude Code**: `--model "claude -p"`
- **Codex**: `--model "codex exec --skip-git-repo-check -"`
- **A local model via Ollama**: `--model "ollama run qwen2.5-coder"`
- **Any OpenAI-compatible endpoint** (OpenAI, a local server, many others): a two-line wrapper
  ```sh
  #!/bin/sh
  # save as llm.sh, chmod +x; set OPENAI_API_KEY and optionally OPENAI_BASE_URL
  jq -Rs --arg m "$MODEL" '{model:$m,messages:[{role:"user",content:.}]}'     | curl -s "${OPENAI_BASE_URL:-https://api.openai.com/v1}/chat/completions"         -H "Authorization: Bearer $OPENAI_API_KEY" -H 'content-type: application/json' -d @-     | jq -r '.choices[0].message.content'
  ```
  then `--model "sh llm.sh"` with `MODEL` set to the model's name in the environment.
- **Gemini / others**: any CLI or script that follows the same stdin→reply shape.

Tips: pick `--lang` explicitly for a predictable toolchain; raise `--rounds` for harder functions; the verified source is written under `--out` (default `ere-out/`). Every round tests on a *fresh* set of cases, so a model cannot pass by memorising earlier ones.

The app has the same thing under a function's "Test and rewrite" tab.
