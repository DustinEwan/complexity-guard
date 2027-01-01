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
4. **Optional extras:** Also wire up a post-edit agent hook (immediate complexity feedback after file edits), install the pre-commit Git hook (`cx hooks install`), and/or build the optional Lean 4 native verifier (`cx-verify`)?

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

**Updating later:** Once installed, run `cx update` (or `cx update --check` to preview) to download the latest prebuilt release, verify its SHA-256 checksum, atomically replace `cx`, and refresh any installed `.agents/skills/cx/SKILL.md` files.

---

## Step 4 — Wire up the MCP server (`cx mcp`)

`cx mcp` speaks **newline-delimited JSON-RPC 2.0 over stdio** and exposes 13 tools. Use the snippet matching the user's chosen client(s) (substitute the absolute path to `cx` if `~/.local/bin` is not in GUI/non-interactive `PATH`):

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

**Check:** Run a live stdio JSON-RPC probe against `cx mcp` and verify `initialize` returns `complexity-guard` and `tools/list` returns all 13 tools:

```bash
printf '%s\n%s\n' \
  '{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2024-11-05","capabilities":{},"clientInfo":{"name":"setup-probe","version":"0.1.0"}}}' \
  '{"jsonrpc":"2.0","id":2,"method":"tools/list","params":{}}' \
  | "$CX_BIN" mcp
```

Confirm both JSON responses have `"error": null` (no `error` key), response `id: 1` reports `"name":"complexity-guard"`, and response `id: 2` lists all 13 tools:
`analyze_repo`, `triage_findings`, `explain_boundary`, `explain_cohesion`, `extract_spec_context`, `diff_paths`, `policy_waive`, `policy_defer`, `policy_prune`, `policy_ratchet`, `verify_with_lean`, `query_graph`, `trace_target`.

---

## Step 5 — Install the Agent Skill (`cx skills --install`)

If the user chose project or global skill installation in Step 1, write the evergreen `SKILL.md` stub directly from the installed `cx` binary (the detailed guides stay bundled inside `cx` and are read on demand via `cx skills <name>` so they never drift out of sync):

```bash
# Project scope (.agents/skills/cx/SKILL.md):
"$CX_BIN" skills --install

# Or global scope (~/.agents/skills/cx/SKILL.md):
"$CX_BIN" skills --install --global
```

**Check:** Verify the skill file has valid frontmatter and bundled guides load:

```bash
head -n 5 "$SKILL_DIR/SKILL.md"   # where SKILL_DIR is .agents/skills/cx or ~/.agents/skills/cx
"$CX_BIN" skills
```

Expected output begins with `---` and `name: cx`, and `cx skills` lists `overview`, `specs`, `findings`, and `brownfield`.

---

## Step 6 — Optional post-edit agent hook (immediate feedback while coding)

If the user opted into a post-edit hook in Step 1, consult your harness's documentation (or built-in skills) to wire up a **post-edit / post-tool-use** hook using the contract below:

- **Trigger:** After a successful file edit or file write tool call (never block `PreToolUse` on edits — multi-file refactors need to create/edit files before wiring imports and `.complexity/map.yaml`).
- **Fast skip:** Exit silently without modifying tool output if the edit failed, if the edited file is not a supported source file (`.ts`, `.tsx`, `.js`, `.jsx`, `.mjs`, `.cjs`, `.rs`, `.py`, `.go`, `.c`, `.h`, `.cc`, `.cpp`, `.cxx`, `.hh`, `.hpp`, `.hxx`, `.cu`, `.cuh`, `.hip`), or if no ancestor directory contains `.complexity/policy.yaml` or `.complexity/spec.yaml`.
- **Command:** Run cached `cx analyze <cx_root> --json` (where `<cx_root>` is the nearest ancestor directory containing `.complexity/`).
- **Filter:** Keep only unwaived (`accepted == false`) **local** findings whose `node_id` matches the edited file (`<rel>` or `<rel>::*`) and whose `kind` is one of:
  - `high_cognitive`, `high_cyclomatic`, `mixed_responsibility_module`, `dead_symbol`, `shallow_port`, `retired_flag`
  *(Leave repo-wide findings like `dead_module`, `unmapped_target`, and `mixed_responsibility_directory` to the pre-commit Git hook or an optional end-of-turn check.)*
- **Output:** Stay completely silent when no local findings match (do not clutter clean edits). When findings match, append or inject a concise bullet list (`- [<kind>] <reason>`) into the tool result / agent context.

**Check:** Trigger or pipe a clean edit through the hook and confirm it produces no extra output, then verify it surfaces a local finding (e.g., an unused private helper) when present.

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
