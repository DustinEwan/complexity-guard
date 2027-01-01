# ComplexityGuard (`cx`) — Overview & Interface Reference

ComplexityGuard maps a codebase's symbol and dependency graph to an explicit spec of active requirements in `.complexity/{spec,map,policy}.yaml`. Supports **TypeScript/JavaScript (TSX/JSX/ESM/CJS)**, **Rust**, **Python**, **Go**, and **C/C++** with incremental caching in `.complexity/cache.cx` (BLAKE3 content-addressed over every file's path, bytes, manifests, `git HEAD`, and `.complexity/` config — safe across edits, moves, renames, and deletes, so avoid passing `--no-cache` during normal refactoring).

## Core Mental Model

- **Correctness is out of scope.** A bug in code serving an active requirement is a correctness issue, not unnecessary complexity. `.complexity/map.yaml` declares *why* code exists, not proof it is bug-free.
- **Two questions `cx` answers:**
  1. **Justification:** Does this file, symbol, or feature flag serve an active requirement in `.complexity/spec.yaml`?
  2. **Structure:** Can dead weight, pass-through wrappers/barrels, circular dependencies, or unrelated lumped concerns be removed or separated without changing behavior?
- **Two separate report buckets:**
  - **Certified Debt (`certified`):** Unjustified or removable structural complexity (dead code, retired flags, pass-through wrappers/barrels and hybrid re-export facades, dependency cycles, unmapped/orphaned specs, mixed-responsibility files/folders/requirements, over-fragmented private modules, and misplaced files).
  - **Readability Policy Checks (`policy_checks`):** Local per-function caps (`max_cognitive`, `max_cyclomatic`, plus optional `max_test_cognitive` / `max_test_cyclomatic`). They gate `Policy Gate: PASS/FAIL` without inflating certified debt.
- **Production/test stratification:** Tests are verified in their own stratum and **intentionally never rescue production dead code**. If an unexported helper in a production file is called only by tests, move it into a test file (`*_test.*`) or `test_paths:` package.

## MCP Tools (Preferred) vs. CLI

Prefer MCP tools when connected to `cx mcp`; fall back to CLI commands in a shell.

| Task | MCP tool (`cx mcp`) | CLI equivalent |
|---|---|---|
| Full analysis & policy gate | `analyze_repo` (`path`, `no_cache`, `focus`, `as_of`) | `cx analyze [path] --check [--focus <bundle>] [--format text\|json\|github\|sarif] [--as-of YYYY-MM-DD]` |
| Triage histograms, bottom-up order & hotspots | `triage_findings` (`path`, `focus`, `all`, `top`, `as_of`, `no_cache`) | `cx triage [path] [--focus <bundle>] [--all] [--top N] [--json]` |
| Query symbols / reqs / intersection | `query_graph` (`path`, `target`, `req`, `limit`, `top`, `all`, `fuzzy`, `no_cache`) | `cx query --target <pat> / --req <pat> [path]` |
| Trace file/symbol → requirements | `trace_target` (`path`, `target`, `req`, `top`, `all`, `no_cache`) | `cx trace <file[::sym]> [path] [--req <pat>]` |
| Check if a boundary pays for itself | `explain_boundary` (`path`, `node_id`) | `cx explain-boundary <node_id> [path]` |
| Full cluster breakdown for cohesion | `explain_cohesion` (`path`, `target`, `no_cache`) | `cx explain-cohesion <target> [path] [--json]` |
| Preview detected entry points/flags | `extract_spec_context` (`path`) | `cx extract-spec [path]` *(stdout preview; `--write` optional)* |
| Compare two snapshots or Git refs | `diff_paths` (`base_path`, `head_path`, `path`, `as_of`) | `cx diff <base_ref\|path> [head] [--repo <dir>] [--markdown] [--as-of YYYY-MM-DD]` |
| Record a permanent waiver (ADR) | `policy_waive` (`path`, `finding_id`, `reason`, `adr`) | `cx policy waive <id> --reason "..." [--adr "..."]` |
| Defer findings into a cleanup bundle | `policy_defer` (`path`, `bundle_id`, `reason`, `priority`, `expires`, `matches`, `kinds`, `req`, `all`) | `cx policy defer <bundle> --match <glob> --kind <k1,k2> --priority p1 [--expires YYYY-MM-DD] --reason "..."` |
| Tighten ratchet (prune resolved IDs) | `policy_prune` (`path`) | `cx policy prune [path]` |
| Ratchet baseline (`allowance: 0`) | `policy_ratchet` (`path`) | `cx policy ratchet [--bundle <id>] [--expires YYYY-MM-DD] [path]` |
| Retire a requirement from spec | *(edit `spec.yaml` or CLI)* | `cx policy retire-requirement <req_id> [path]` |
| Run optional Lean verifier | `verify_with_lean` (`path`, `verifier_bin`) | `cx verify-lean [path]` |
| Install pre-commit Git hook | *(CLI)* | `cx hooks install [path] [--subdir <dir>]` |
| Read bundled skill guides | *(CLI)* | `cx skills [name \| --all \| --install]` |
| Self-update `cx` & refresh skills | *(CLI)* | `cx update [--check] [--version <vX.Y.Z>]` |

## Day-to-Day Workflow

1. **Before editing, query `cx`:** Call `cx query --target <pkg>/**` or `--req <domain>` and `cx trace <file>::<sym>` to inspect symbols, production callers, exact AST `test callers`, complexity rollups (`own`/`subtree`/`total`), and owning requirements directly from the cached graph.
2. **When adding a feature:** Add or refine the requirement in `.complexity/spec.yaml` first, implement the code cleanly, and map its entry file/symbol in `.complexity/map.yaml`.
3. **When retiring a feature or experiment flag:** Remove the requirement from `spec.yaml` (or run `cx policy retire-requirement <id>`), then run `cx analyze .` to find every newly unused module, symbol, and flag branch to delete.
4. **Before committing:** Run `cx analyze . --check` **from the repository root** and verify `Policy Gate: PASS`. Never run `cx analyze <subdir>` inside an already-configured repo.
