# ComplexityGuard (`cx`) — `.complexity/` Spec, Map & Policy Guide

ComplexityGuard uses an inverted 3-file contract inside `.complexity/`. All three YAML files enforce strict schema validation (`deny_unknown_fields` and `YYYY-MM-DD` date validation) so typos fail loudly on load.

## 1. `.complexity/spec.yaml` (What the software must do — zero file paths)

```yaml
boundary_mode: closed_world # see Boundary Mode Rules below
imports:
  - std/hipaa               # built-in packs: std/hipaa, std/multi-tenant, std/high-availability
requirements:
  - id: auth                # top-level domain owns cross-cutting orchestration
    summary: "Authenticate users and issue sessions"
  - id: auth.totp           # dot-delimited child owns a cohesive sub-responsibility
    summary: "Verify TOTP 2FA tokens"
    flag: ENABLE_TOTP       # optional: justifies a runtime feature flag while active
    protects: [security]    # optional: [perf, fault_tolerance, crypto, concurrency]
    volatility: 3           # optional: expected churn weight
    verify: "cargo test"    # optional: test/verification command hint
```

### Boundary Mode Rules
- **`closed_world`:** Use for applications, CLIs, services, **and mixed app + SDK monorepos** (declare app binaries in `entry_points:`, and declare nested library/SDK subprojects under `projects:` in `map.yaml` with `boundary_mode: open_world`).
- **`open_world`:** Use for pure library/SDK repositories (or nested library subprojects under `projects:`). If an `open_world` library repo contains a `closed_world` CLI/demo app, declare that app under `projects:` with `boundary_mode: closed_world`.

### Requirement Naming Rules
- **Use real top-level domain names** (`auth`, `billing`, `indexing`, `cli`, `storage`) with dot-delimited children (`auth.totp`, `billing.webhooks`).
- **Avoid wrapping the entire codebase under one generic prefix** like `app.*` or `system.*` — that collapses domain labels in cohesion reports.
- **Leave genuine cross-cutting orchestration on the parent** (`own` rollup) and place focused sub-areas on children (`subtree` rollup). Never invent dummy child requirements to hide a coarse parent.
- **Retiring a requirement:** Deleting a requirement from `spec.yaml` flips any code or feature flag that only served it from justified to removable debt.

## 2. `.complexity/map.yaml` (Connects requirements to code — explicit targets)

```yaml
entry_points:
  - src/main.rs
extra_entry_points:         # optional scoped globs merged with entry_points and auto-inferred roots
  - src/plugins/*.ts
test_paths:                 # optional globs/dirs for test-helper libraries outside test/ or *_test.*
  - internal/testutil/**
  - mcp/mcptest/**
projects:                   # optional nested subprojects (arbitrarily nestable; innermost path wins)
  - path: packages/sdk
    boundary_mode: open_world
    satisfies: [sdk]        # automatically attributes discovered public roots in this subproject
    projects:               # nested subproject overriding parent scope
      - path: cli           # relative to parent (`packages/sdk/cli`) or repo-relative
        boundary_mode: closed_world
        entry_points: [main.go]
        satisfies: [sdk.cli]
  - path: web/catalog       # dynamically-discovered entry directory (routes, plugins, visual catalogs)
    extra_entry_points: ["*.js"]  # glob relative to `path:` -> marks roots AND auto-attributes `satisfies:`
    satisfies: [tooling]
mappings:
  - target: src/auth/totp.ts::verifyTotp  # exact FILE path or FILE::symbol (NO globs, NO directories!)
    satisfies: [auth.totp]
delegated:                  # mutually exclusive with mappings: handled outside this repo
  - requirement: hipaa.encryption-at-rest
    layer: "Managed RDS KMS encryption"
```

- Every active requirement must appear in **either** `mappings` **or** `delegated` (never both, never neither).
- **`mappings.target` syntax:** Must be an **exact file path** (`pkg/file.go`, `src/auth/login.ts`) or **exact symbol** (`pkg/file.go::NewService`). **Never** write a directory/package path (`agent`, `src/auth`) and never use wildcards — map entry files/symbols and let `cx` walk dependencies downward.
- **`projects:` (Nested Subprojects, SDKs, & Dynamically-Discovered Entry Directories):** Use `projects:` whenever a subdirectory has different boundary semantics from its parent:
  - an `open_world` published Go/Rust/Python/TS SDK or library inside a `closed_world` app,
  - a `closed_world` CLI inside an `open_world` library, OR
  - **any directory whose files are discovered dynamically at build/run time by a framework, bundler, file-system router, plugin loader, or catalog runner:** declare `path:`, `extra_entry_points:` (glob relative to `path:`, e.g. `["*.js"]` or `["**/*.tsx"]`), and `satisfies: [<req>]` — every matched file becomes a live root automatically attributed to `satisfies:`, with no need to enumerate dozens of files in `mappings:`! *(Note: `boundary_mode: open_world` alone only auto-discovers language-standard public roots — Go exported non-`internal/`, Python non-`_*.py`, Rust `lib.rs`, TS/JS `index.*` — so for TS/JS directories without `index.*`, always pair `projects:` with `extra_entry_points:`!)*
  Each project applies language-aware root rules (so Go `internal/` files and Python `_private.py` helpers are **still** checked for dead code!), automatically attributes its discovered roots to `satisfies:`, and supports arbitrary nesting where the innermost `path:` wins. **Prefer `projects:` (with `extra_entry_points:` + `satisfies:`) over top-level `extra_entry_points:`:** top-level `extra_entry_points:` only marks files reachable as roots and does **not** attribute a requirement (so files not reachable from an explicit `mappings:` entry will still trigger `unmapped-target`).
- **`test_paths` & `tests/` stratum semantics:** `cx` automatically classifies standard test suites (`*.test.*`, `*.spec.*`, `*_test.*`, `test_*.*`) as **test roots**, and all other files under `tests/` or matching `test_paths:` as **test helpers** (requiring a live test-root caller, otherwise flagging `dead-test`).
  - Declare custom test-helper/fixture directories (`mcptest/`, `testutil/`, `__mocks__/`) under `test_paths:` so they live in the test stratum (never falsely flagged as production `DeadModule`, and never excluded via `.complexityignore`).
  - **Do not put dynamically-discovered files with non-test filenames into `test_paths:`** — without a `*.test.*` importer they will flag `dead-test`; declare their directory as an `open_world` `projects:` entry with `satisfies:` instead.
  - **Do not place standalone executable CLI/automation scripts under `tests/`:** paths under `tests/` stay in the test stratum even if listed in `entry_points:`. Move executable scripts outside `tests/` (e.g., `scripts/`) and register them in `entry_points:` + `mappings:` (or `projects:`).
- Do not map leaf helpers directly just to silence `UnmappedTarget` — trace why the helper isn't reachable from a real mapped entry point.
- Do not add dead scripts to `entry_points` without confirming with the user that the script is actually used.

## 3. `.complexity/policy.yaml` & `.complexityignore` (Governance & Approval Boundaries)

Keep each mechanism focused on its single responsibility:

1. **`.complexityignore` (at the repository root, next to `.gitignore` — NOT inside `.complexity/`) — Non-authored files ONLY:**
   - Strictly for machine-generated code, vendored third-party forks, or build artifacts (`third_party/**`, `src/generated/**`, `*_generated.go`; bare and leading-`/` patterns both work).
   - **Approval rule:** During initial setup, you **may write** unambiguous generated/vendored rules directly and report the exact excluded patterns + `Ignored: N` count in your baseline summary (do not stop to ask separately before measuring). Ask before ignoring anything ambiguous or mixed manual/generated.
   - **Never** add authored source code to `.complexityignore`.

2. **`deferred:` (`cx policy defer` / `cx policy prune` / `cx analyze . --focus <bundle>`) — Scheduled or planning cleanup bundles:**
   - Breaks a brownfield backlog into named, prioritized (`p0`–`p3`) bundles of frozen finding IDs.
   - `--expires YYYY-MM-DD` is **optional**: include it for hard-enforced deadlines (`today > expires` hard-fails `--check`), or omit it for undated planning-only bundles.
   - Because bundles store exact finding IDs, **new** debt inside deferred directories still fails immediately.
   - **Approval rule:** Ask the user ONCE after presenting the measured Domain × Class matrix (see `cx skills brownfield`).

3. **`accepted:` (`cx policy waive`) — Permanent architectural tradeoffs:**
   - Strictly for intentional, long-lived design decisions backed by `reason:` and ideally `adr:` that you do *not* plan to refactor away.
   - **Approval rule:** Always requires explicit user approval per waiver. Never dump brownfield backlogs into `accepted:`.

```yaml
allowance: 0                # max unwaived actionable certified debt (0 = strict ratchet)
max_cognitive: 20           # per-function cognitive complexity cap (production default)
max_cyclomatic: 35          # per-function cyclomatic complexity cap (production default)
# max_test_cognitive: 30    # optional separate cognitive cap for test functions (defaults to max_cognitive)
# max_test_cyclomatic: 50   # optional separate cyclomatic cap for test functions (defaults to max_cyclomatic)
axis_weights:
  code: 1
  ops: 2
  cognitive: 1
accepted: []                # permanent architectural waivers (explicit user approval + ADR)
deferred:                   # per-package cleanup bundles (frozen IDs, priority, optional expiry)
  - id: billing-structure
    reason: "Split wide billing contracts after Q2 migration"
    priority: p1
    expires: "2026-06-01"   # optional: omit for planning-only bundles
    findings:
      - mixed-module:ports/billing/billing.ts
```
