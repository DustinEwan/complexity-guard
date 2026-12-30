# ComplexityGuard (`cx`) — Agent Setup Guide

This file is an interactive runbook for a coding agent installing and configuring **ComplexityGuard** (`cx` CLI + MCP server + Agent Skill) for a user.

> **Truncation check:** This file has **7 numbered steps**, and its last line is `End of setup file.` If that line is missing, your fetch was truncated — stop and re-fetch the entire file before doing anything.

## Rules for you (the agent)

1. **Ask once up front (Step 1).** Do not install binaries, edit shell profiles, or write MCP/skill configs until the user answers Step 1.
2. **Never silently modify global configs or shell profiles.** Before editing `~/.claude.json`, `~/.cursor/mcp.json`, `~/.codex/config.toml`, `~/.bashrc`, `~/.zshrc`, or any IDE config, confirm the exact path and snippet with the user (or hand them the snippet to paste).
3. **Never silently install toolchains.** If `cargo` or `lake` (`elan`) is missing and required for the user's chosen option, stop and ask before installing it.
4. **Never fake a passing check.** Do not skip `--check`, add fake waivers, or weaken thresholds to make the smoke test pass.
5. **Isolate smoke tests.** Put all temporary verification files inside `/tmp/cx-setup-check` and delete that directory when finished.

---

## Step 1 — Ask the user (all at once)

Ask these 4 short questions in a single message before making any changes:

1. **Install method:** Download the prebuilt `cx` binary from GitHub Releases into `~/.local/bin/cx` (recommended for Linux/macOS), or build from source with `cargo install`?
2. **MCP client(s):** Which coding agent(s) should be wired to `cx mcp` (Claude Code, Cursor, Antigravity, Windsurf, Codex, Claude Desktop, or CLI-only)?
3. **Agent Skill scope:** Install `skills/cx/SKILL.md` into the current project (`.agents/skills/cx/SKILL.md`), globally (`~/.agents/skills/cx/SKILL.md`), or skip?
4. **Optional extras:** Also wire up a post-edit agent hook (immediate feedback on `edit`/`write` calls for Antigravity, Claude Code, or microPi), install the pre-commit Git hook (`cx hooks install`), and/or build the optional Lean 4 native verifier (`cx-verify`)?

Wait for the user's answers before proceeding.

---

## Step 2 — Inspect the environment (non-mutating)

Run a read-only check to see what is already available:

```bash
uname -s -m
command -v cx && cx --version || echo "cx: not installed"
command -v cargo && cargo --version || echo "cargo: not installed"
command -v git && git --version || echo "git: not installed"
command -v lake && lake --version || echo "lake: not installed (optional)"
```

**Check:** Record OS (`Linux` / `Darwin`), architecture (`x86_64` / `arm64` / `aarch64`), whether `cx` is already on `PATH`, and whether `~/.local/bin` is on `PATH` (`echo "$PATH"`).

---

## Step 3 — Install `cx` (and optionally `cx-verify`)

### Option A — Prebuilt binary from GitHub Releases (Linux & macOS)

Map `uname -s` / `uname -m` to the release archive name:
- Linux x86_64 → `cx-linux-x86_64.tar.gz`
- Linux aarch64/arm64 → `cx-linux-aarch64.tar.gz`
- macOS arm64 → `cx-darwin-aarch64.tar.gz`
- macOS x86_64 → `cx-darwin-x86_64.tar.gz`

Download the archive and `SHA256SUMS.txt`, verify the checksum, and install to `~/.local/bin/cx`:

```bash
ARCHIVE="cx-linux-x86_64.tar.gz" # replace with the detected target above
BASE_URL="https://github.com/DustinEwan/complexity-guard/releases/latest/download"
TMPDIR="$(mktemp -d)"

curl -fsSL "$BASE_URL/$ARCHIVE" -o "$TMPDIR/$ARCHIVE"
curl -fsSL "$BASE_URL/SHA256SUMS.txt" -o "$TMPDIR/SHA256SUMS.txt"

(cd "$TMPDIR" && grep " $ARCHIVE\$" SHA256SUMS.txt | (sha256sum -c - 2>/dev/null || shasum -a 256 -c -))

mkdir -p "$HOME/.local/bin"
tar -xzf "$TMPDIR/$ARCHIVE" -C "$TMPDIR"
install -m 0755 "$TMPDIR/cx" "$HOME/.local/bin/cx"
rm -rf "$TMPDIR"
```

If no release asset exists yet for the platform (or the user chose source build), use Option B.

### Option B — Build from source via Cargo

Requires Rust 1.85+ (edition 2024).

```bash
cargo install --git https://github.com/DustinEwan/complexity-guard.git code-complexity-analyzer
```

Or from an existing local checkout of `complexity-guard`:

```bash
cargo install --path analyzer
```

### Option C — Lean 4 native verifier (`cx-verify`, optional)

Only run this if the user opted in during Step 1 and `lake` is installed:

```bash
git clone https://github.com/DustinEwan/complexity-guard.git /tmp/complexity-guard-lean
(cd /tmp/complexity-guard-lean/formal && lake build cx-verify)
mkdir -p "$HOME/.local/bin"
install -m 0755 /tmp/complexity-guard-lean/formal/.lake/build/bin/cx-verify "$HOME/.local/bin/cx-verify"
rm -rf /tmp/complexity-guard-lean
```

**Check:** Resolve the full path and confirm the binary runs:

```bash
CX_BIN="$(command -v cx || echo "$HOME/.local/bin/cx")"
"$CX_BIN" --version
```

If `$HOME/.local/bin` is not on the user's `PATH`, tell them (and ask before modifying their shell profile) and use the absolute path `$CX_BIN` in Step 4.

---

## Step 4 — Wire up the MCP server (`cx mcp`)

`cx mcp` speaks **newline-delimited JSON-RPC 2.0 over stdio** and exposes 9 tools. Use the snippet matching the user's chosen client(s) (substitute the absolute path to `cx` if `~/.local/bin` is not in GUI/non-interactive `PATH`):

- **Claude Code:**
  ```bash
  claude mcp add complexity-guard -- cx mcp
  ```
- **Cursor / Antigravity / Windsurf / Claude Desktop (MCP JSON):**
  ```json
  {
    "mcpServers": {
      "complexity-guard": {
        "command": "cx",
        "args": ["mcp"]
      }
    }
  }
  ```
- **Codex (`~/.codex/config.toml`):**
  ```toml
  [mcp_servers.complexity-guard]
  command = "cx"
  args = ["mcp"]
  ```

**Check:** Run a live stdio JSON-RPC probe against `cx mcp` and verify `initialize` returns `complexity-guard` and `tools/list` returns all 9 tools:

```bash
printf '%s\n%s\n' \
  '{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2024-11-05","capabilities":{},"clientInfo":{"name":"setup-probe","version":"0.1.0"}}}' \
  '{"jsonrpc":"2.0","id":2,"method":"tools/list","params":{}}' \
  | "$CX_BIN" mcp
```

Confirm both JSON responses have `"error": null` (no `error` key), response `id: 1` reports `"name":"complexity-guard"`, and response `id: 2` lists all 9 tools:
`analyze_repo`, `explain_boundary`, `extract_spec_context`, `diff_paths`, `policy_waive`, `policy_ratchet`, `verify_with_lean`, `query_graph`, `trace_target`.

---

## Step 5 — Install the Agent Skill (`skills/cx/SKILL.md`)

If the user chose project or global skill installation in Step 1:

- **Project scope:** `.agents/skills/cx/SKILL.md`
- **Global scope:** `~/.agents/skills/cx/SKILL.md`

```bash
SKILL_DIR=".agents/skills/cx" # or "$HOME/.agents/skills/cx" for global scope
mkdir -p "$SKILL_DIR"
curl -fsSL "https://raw.githubusercontent.com/DustinEwan/complexity-guard/main/skills/cx/SKILL.md" \
  -o "$SKILL_DIR/SKILL.md"
```

(If setting up from a local clone of `complexity-guard`, copy `skills/cx/SKILL.md` directly instead of curling.)

**Check:** Verify the skill file is present and has valid frontmatter:

```bash
head -n 5 "$SKILL_DIR/SKILL.md"
```

Expected output begins with `---` and `name: cx`.

---

## Step 6 — Optional post-edit agent hook (immediate feedback while coding)

If the user opted into a post-edit hook in Step 1, wire up the snippet for their harness. Each recipe runs cached `cx analyze --json` after file edits, skips non-code files immediately, stays silent when clean, and reports only **local** unwaived findings on the edited file (`high_cognitive`, `high_cyclomatic`, `mixed_responsibility_module`, `dead_symbol`, `shallow_port`, `retired_flag`) so multi-file refactors aren't interrupted by incomplete cross-file wiring.

### Option A — Antigravity (`.agents/hooks.json` + `.agents/cx-post-edit.py`)

Create `.agents/cx-post-edit.py` (from `https://raw.githubusercontent.com/DustinEwan/complexity-guard/main/.agents/cx-post-edit.py`) and `.agents/hooks.json`:

```json
{
  "complexity-guard-post-edit": {
    "PostToolUse": [
      {
        "matcher": "edit_file|write_file|replace_file_content|multi_replace_file_content|write_to_file",
        "hooks": [
          {
            "type": "command",
            "command": "python3 ./cx-post-edit.py",
            "timeout": 15
          }
        ]
      }
    ]
  }
}
```

### Option B — Claude Code (`.claude/settings.json` + `.claude/cx-post-edit.py`)

Add a `PostToolUse` hook matching `Edit|Write|MultiEdit` in `.claude/settings.json`:

```json
{
  "hooks": {
    "PostToolUse": [
      {
        "matcher": "Edit|Write|MultiEdit",
        "hooks": [
          {
            "type": "command",
            "command": "python3 .claude/cx-post-edit.py"
          }
        ]
      }
    ]
  }
}
```

Have `.claude/cx-post-edit.py` read `tool_input.file_path` (or `tool_input.path`) from `stdin`, find the nearest parent `.complexity/`, run `cx analyze <root> --json`, filter to the same local finding kinds on the edited file, and print `{}` when clean or `{"hookSpecificOutput":{"hookEventName":"PostToolUse","additionalContext":"..."}}` when flagged.

### Option C — microPi (`.pi/extensions/complexity-guard.ts`)

Register a `tool_result` handler for `"edit"` and `"write"` that appends local findings to `event.content`:

```ts
import { execFileSync } from "node:child_process";
import { existsSync } from "node:fs";
import { dirname, relative, resolve } from "node:path";

const CODE_EXT = /\.(tsx?|rs|py|go)$/i;
const LOCAL = new Set([
  "high_cognitive", "high_cyclomatic", "mixed_responsibility_module",
  "dead_symbol", "shallow_port", "retired_flag",
]);

function findCxRoot(file: string): string | null {
  let dir = dirname(file);
  while (true) {
    if (existsSync(`${dir}/.complexity/policy.yaml`) || existsSync(`${dir}/.complexity/spec.yaml`)) return dir;
    const up = dirname(dir);
    if (up === dir) return null;
    dir = up;
  }
}

export default function (pi: any) {
  pi.on("tool_result", (event: any) => {
    if (event.isError || (event.toolName !== "edit" && event.toolName !== "write")) return;
    const raw = event.input?.path;
    if (!raw || !CODE_EXT.test(raw)) return;
    const abs = resolve(raw);
    const root = findCxRoot(abs);
    if (!root) return;
    try {
      const out = execFileSync("cx", ["analyze", root, "--json"], { encoding: "utf8", timeout: 12000 });
      const rel = relative(root, abs).replaceAll("\\", "/");
      const hits = (JSON.parse(out).findings ?? []).filter(
        (f: any) => !f.accepted && LOCAL.has(f.kind) && (f.node_id === rel || f.node_id?.startsWith(`${rel}::`)),
      );
      if (!hits.length) return;
      const msg = `ComplexityGuard flagged on ${rel}:\n` + hits.map((f: any) => `- [${f.kind}] ${f.reason}`).join("\n");
      return { content: [...(event.content ?? []), { type: "text", text: msg }] };
    } catch { return; }
  });
}
```

**Check:** Pipe a sample clean-edit JSON payload into the installed hook (if using Option A/B) and confirm it exits `0` and prints `{}`.

---

## Step 7 — End-to-end smoke test (and optional Git hook)

Create a self-contained test repo in `/tmp/cx-setup-check` to verify parsing, spec traceability, policy gating, and graph querying end-to-end:

```bash
rm -rf /tmp/cx-setup-check
mkdir -p /tmp/cx-setup-check/src /tmp/cx-setup-check/.complexity

cat > /tmp/cx-setup-check/src/index.ts <<'EOF'
export function greet(name: string): string {
  return `hello, ${name}`;
}
EOF

cat > /tmp/cx-setup-check/.complexity/spec.yaml <<'EOF'
boundary_mode: closed_world
requirements:
  - id: app.greet
    summary: "Return a greeting for a supplied user name"
EOF

cat > /tmp/cx-setup-check/.complexity/map.yaml <<'EOF'
entry_points:
  - src/index.ts
mappings:
  - target: src/index.ts::greet
    satisfies: [app.greet]
EOF

cat > /tmp/cx-setup-check/.complexity/policy.yaml <<'EOF'
allowance: 0
max_cognitive: 20
max_cyclomatic: 35
axis_weights:
  code: 1
  ops: 2
  cognitive: 1
accepted: []
EOF

(cd /tmp/cx-setup-check && git init -q)
"$CX_BIN" analyze /tmp/cx-setup-check --check --no-cache
"$CX_BIN" query --req app.greet /tmp/cx-setup-check
rm -rf /tmp/cx-setup-check
```

**Check:**
- `cx analyze /tmp/cx-setup-check --check --no-cache` exits `0` with `Debt: certified=0 | policy_checks=0` and `Policy Gate: PASS`.
- `cx query --req app.greet /tmp/cx-setup-check` lists `app.greet` and `src/index.ts::greet`.
- `/tmp/cx-setup-check` is removed afterward.

If the user also opted into Git pre-commit hooks in their target repository (which must already have a `.complexity/` directory), run:

```bash
"$CX_BIN" hooks install .
# Or for a monorepo subdirectory:
# "$CX_BIN" hooks install . --subdir packages/my-app
```

Report a brief summary of everything installed, verified, and skipped.

End of setup file.
