---
name: cx
description: Analyze, trace, and gate unnecessary code complexity using ComplexityGuard (cx CLI and MCP server). Use when bootstrapping or maintaining .complexity/{spec,map,policy}.yaml, querying which requirements a symbol or file serves, diagnosing dead code, retired feature flags, unnecessary wrappers, dependency cycles, mixed-responsibility files/folders/requirements, or running complexity policy checks in TypeScript, Rust, Python, or Go repositories.
---

# ComplexityGuard (`cx`)

ComplexityGuard ties a codebase's symbol and dependency graph to an explicit spec of active requirements, catching **unnecessary complexity** (dead code, retired flags, pass-through wrappers, dependency cycles, and mixed-responsibility "kitchen sinks") while protecting hard domain logic and useful abstraction boundaries.

## Core Mental Model

- **Correctness is out of scope.** A bug in code serving an active requirement is a correctness issue, not unnecessary complexity. `.complexity/map.yaml` declares *why* code exists, not proof it is bug-free.
- **Two questions `cx` answers:**
  1. **Justification:** Does this file, symbol, or feature flag serve an active requirement in `.complexity/spec.yaml`?
  2. **Structure:** Can dead weight, pass-through indirection, circular dependencies, or unrelated lumped concerns be removed or separated without changing behavior?
- **Two separate report buckets:**
  - **Certified Debt** (`certified`): Unjustified or removable structural complexity (dead code, retired flags, pass-through wrappers, cycles, unmapped/orphaned specs, mixed-responsibility files/folders/requirements).
  - **Readability Policy Checks** (`policy_checks`): Local per-function caps (`max_cognitive`, `max_cyclomatic`). These gate `Policy Gate: PASS/FAIL` without inflating the certified debt count.

---

## Interface: MCP Tools (Preferred) vs. CLI

Prefer MCP tools when connected to `cx mcp`; fall back to CLI commands in a shell.

| Task | MCP tool (`cx mcp`) | CLI equivalent |
|---|---|---|
| Full analysis & policy gate | `analyze_repo` (`path`, `no_cache`) | `cx analyze [path] --check [--json] [--no-cache]` |
| Query symbols / reqs / intersection | `query_graph` (`path`, `target`, `req`, `limit`, `top`, `all`, `fuzzy`, `no_cache`) | `cx query --target <pat> / --req <pat> [path]` |
| Trace file/symbol → requirements | `trace_target` (`path`, `target`, `req`, `top`, `all`, `no_cache`) | `cx trace <file[::sym]> [path] [--req <pat>]` |
| Check if a boundary pays for itself | `explain_boundary` (`path`, `node_id`) | `cx explain-boundary <node_id> [path]` |
| Draft initial spec/map for a repo | `extract_spec_context` (`path`) | `cx extract-spec [path] [--write]` |
| Compare two snapshots | `diff_paths` (`base_path`, `head_path`) | `cx diff <base> <head>` |
| Record an approved waiver | `policy_waive` (`path`, `finding_id`, `reason`, `adr`) | `cx policy waive <id> --reason "..." [--adr "..."]` |
| Ratchet baseline (`allowance: 0`) | `policy_ratchet` (`path`) | `cx policy ratchet [path]` |
| Retire a requirement from spec | *(edit `spec.yaml` or CLI)* | `cx policy retire-requirement <req_id> [path]` |
| Run optional Lean verifier | `verify_with_lean` (`path`, `verifier_bin`) | `cx verify-lean [path]` |
| Install pre-commit Git hook | *(CLI)* | `cx hooks install [path] [--subdir <dir>]` |

`cx` supports **TypeScript/TSX**, **Rust**, **Python**, and **Go** and caches parsed graphs in `.complexity/cache.cx`.

---

## The 3-File `.complexity/` Contract

### 1. `.complexity/spec.yaml` (What the software must do — zero file paths)
```yaml
boundary_mode: closed_world # or open_library
imports:
  - std/hipaa               # built-in packs: std/hipaa, std/multi-tenant, std/high-availability
requirements:
  - id: auth                # dot-delimited hierarchy: parent owns shared/cross-cutting glue
    summary: "Authenticate users and issue sessions"
  - id: auth.totp           # child owns a focused sub-responsibility
    summary: "Verify TOTP 2FA tokens"
    flag: ENABLE_TOTP       # optional: justifies a runtime feature flag while active
    protects: [security]    # optional: [security, compliance, sla, reliability, isolation]
    volatility: 3           # optional: expected churn weight
    verify: "cargo test"    # optional: test/verification command hint
```
Deleting a requirement automatically retires it, flagging any code or feature flag that only existed for it.

### 2. `.complexity/map.yaml` (Maps requirements to code — explicit targets, no mapping globs)
```yaml
entry_points:
  - src/main.rs
extra_entry_points:         # optional scoped globs merged with auto-inferred roots
  - src/plugins/*.ts
mappings:
  - target: src/auth/totp.ts::verifyTotp  # exact file::symbol or module path (no globs)
    satisfies: [auth.totp]
delegated:                  # mutually exclusive with mappings: handled outside this repo
  - requirement: hipaa.encryption-at-rest
    layer: "Managed RDS KMS encryption"
```

### 3. `.complexity/policy.yaml` (Governance)
```yaml
allowance: 0                # max unwaived actionable debt (0 = strict ratchet)
max_cognitive: 20           # per-function cognitive complexity cap
max_cyclomatic: 35          # per-function cyclomatic complexity cap
axis_weights:
  code: 1
  ops: 2
  cognitive: 1
accepted: []                # explicit waivers with reason + optional ADR
```

---

## Standard Agent Workflow

0. **Bootstrapping a repo without `.complexity/`:** Always check whether `.complexity/spec.yaml` and `.complexity/map.yaml` exist before refactoring. Do **not** skip straight to spec-free linting when adopting ComplexityGuard:
   - Run `extract_spec_context` (or `cx extract-spec --write`) to discover entry points, flags, and boundaries.
   - Define cohesive requirements in `.complexity/spec.yaml` using real top-level domain names (`auth`, `billing`, `indexing`, `cli`) with dot-delimited children (`auth.totp`, `billing.webhooks`) — avoid wrapping the entire codebase under a single generic umbrella prefix like `app.*` or `system.*`, which collapses domain labels and rollups.
   - Map explicit entry symbols/modules in `.complexity/map.yaml`.
   - Create `.complexity/policy.yaml` (`allowance: 0` with `accepted: []`, or ask the user before running `policy_ratchet` to freeze an existing baseline).
   - Add `.complexity/cache.cx` to `.gitignore` — **never delete `.complexity/` or `.complexity/cache.cx`** to tidy `git status`.
   - Ask the user (via an interactive question tool if available, or directly in your reply) whether they also want to install the pre-commit Git hook (`cx hooks install [path] [--subdir <dir>]`).
1. **Before editing:** Call `query_graph` (`--req` or `--target`) or `trace_target` to see which requirement(s) own the code you plan to touch and inspect `own` / `subtree` / `total` complexity rollups.
2. **When adding a feature:** Add or refine the requirement in `.complexity/spec.yaml` first, implement the code cleanly, and map its entry symbol(s) or module(s) in `.complexity/map.yaml`.
3. **When retiring a feature or experiment flag:** Remove the requirement from `spec.yaml` (or run `cx policy retire-requirement <id>`), then run `analyze_repo` to find every newly unused module, symbol, and flag branch to remove.
4. **Before committing:** Run `analyze_repo` (or `cx analyze . --check`) and verify `Policy Gate: PASS` with no unintended `certified` debt or `policy_checks` violations.

---

## How to Fix Each Finding

- **`DeadModule` / `DeadSymbol` / `UnattributedModule` / `UnattributedSymbol`:** Delete genuinely unused code, or if it serves an active requirement, map the real entry symbol in `.complexity/map.yaml` (do not map leaf helpers directly just to silence attribution).
- **`RetiredFlag`:** The flag is no longer backed by an active requirement's `flag:` field. Keep the winning path and delete the retired branch.
- **`UnmappedRequirement` / `OrphanMapping` / `ConflictingDelegation`:** Every active requirement must be in *either* `mappings` *or* `delegated` (never both, never neither), and every mapped target must exist.
- **`ShallowPort`:** Call `explain_boundary` first. Abstractions that reduce coupling, hide internals, or isolate high-churn dependencies are kept automatically; collapse genuine 1:1 pass-through wrappers.
- **`CyclicCoupling`:** Break circular runtime imports by extracting a shared type module or inverting one dependency.
- **`MixedResponsibilityModule` / `MixedResponsibilityDirectory` / `MixedResponsibilityRequirement`:** Unrelated concerns with separate callers/dependencies are lumped together.
  - *Module/Directory:* Split along the disjoint responsibility clusters reported by the finding.
  - *Requirement:* Break a coarse requirement into dot-delimited children (`parent.child_a`, `parent.child_b`). Keep shared orchestration on `parent` (`own` rollup) and move focused sub-areas to children (`subtree` rollup).
- **`HighCognitive` / `HighCyclomatic`:** Readability policy checks. Extract focused helpers or simplify nested branching.

---

## Anti-Gaming Rules (Hard Constraints)

- **Never silence `MixedResponsibilityRequirement` with dummy children:** Parent `own` complexity is still checked independently, so splitting off one trivial file will not hide a kitchen-sink parent.
- **Never pad wrappers to fake a useful boundary:** Do not add dummy methods or artificial indirection to fool `explain_boundary`.
- **Never silently waive new debt:** Only call `policy_waive` or `policy_ratchet` when the user explicitly approves accepting that debt with a reason/ADR.
- **Never bypass `--check` or raise `allowance` / caps silently** to get a green build.
