# ComplexityGuard (`cx`) — `.complexity/` Spec, Map & Policy Guide

ComplexityGuard uses an inverted 3-file contract inside `.complexity/`.

## 1. `.complexity/spec.yaml` (What the software must do — zero file paths)

```yaml
boundary_mode: closed_world # or open_world (for public libraries/SDKs)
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

### Requirement Naming Rules
- **Use real top-level domain names** (`auth`, `billing`, `indexing`, `cli`, `storage`) with dot-delimited children (`auth.totp`, `billing.webhooks`).
- **Avoid wrapping the entire codebase under a single generic umbrella prefix** like `app.*` or `system.*` — that collapses domain labels in cohesion reports and weakens hierarchical rollups.
- **Leave genuine cross-cutting orchestration on the parent** (`own` rollup) and place focused sub-areas on children (`subtree` rollup). Never create dummy child requirements to hide a coarse parent — `cx` evaluates parent `own` cohesion independently.
- **Retiring a requirement:** Deleting a requirement from `spec.yaml` automatically flips any code or feature flag that only served it from justified to removable debt.

## 2. `.complexity/map.yaml` (Connects requirements to code — explicit targets)

```yaml
entry_points:
  - src/main.rs
extra_entry_points:         # optional scoped globs merged with auto-inferred roots
  - src/plugins/*.ts
mappings:
  - target: src/auth/totp.ts::verifyTotp  # exact file::symbol or module path (no globs!)
    satisfies: [auth.totp]
delegated:                  # mutually exclusive with mappings: handled outside this repo
  - requirement: hipaa.encryption-at-rest
    layer: "Managed RDS KMS encryption"
```

- Every active requirement must appear in **either** `mappings` **or** `delegated` (never both, never neither).
- `mappings` never accept wildcards; map genuine entry symbols or modules and let `cx` walk the dependency graph downward to justify shared helpers.
- Do not map leaf helpers directly just to silence `UnmappedTarget` — trace why the helper isn't reachable from a real mapped entry point.
- Do not add dead scripts to `entry_points` without confirming with the user that the script is actually used.

## 3. `.complexity/policy.yaml` (Governance)

```yaml
allowance: 0                # max unwaived actionable certified debt (0 = strict ratchet)
max_cognitive: 20           # per-function cognitive complexity cap
max_cyclomatic: 35          # per-function cyclomatic complexity cap
axis_weights:
  code: 1
  ops: 2
  cognitive: 1
accepted: []                # explicit waivers with reason + optional ADR
```

## Bootstrapping Checklist (New Repo Setup)

1. Run `extract_spec_context` (or `cx extract-spec --write`) to inspect entry points, flags, and boundaries.
2. Author clean domain-level `.complexity/spec.yaml` and explicit `.complexity/map.yaml`.
3. Create `.complexity/policy.yaml` (`allowance: 0`, `accepted: []` — ask the user before running `policy_ratchet` to freeze legacy debt).
4. Add `.complexity/cache.cx` to `.gitignore` — **never delete `.complexity/` or `.complexity/cache.cx`** to tidy `git status`.
5. Ask the user (via an interactive question tool if available, or in your reply) whether they want to install the pre-commit Git hook (`cx hooks install [path] [--subdir <dir>]`).
