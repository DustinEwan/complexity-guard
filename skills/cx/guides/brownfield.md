# ComplexityGuard (`cx`) — Brownfield Adoption & Refactoring Playbook

Use this playbook when adopting ComplexityGuard on an existing codebase or clearing a large complexity backlog.

## Phase 1 — Establish an Honest Baseline (Commit #1)

1. **Bootstrap `.complexity/` first** (see `cx skills specs`):
   - Run `cx extract-spec . --write` (or MCP `extract_spec_context`) to inspect entry points, flags, and structure.
   - Refine `.complexity/spec.yaml` with real top-level domain names (`auth`, `billing`, `checks`, `web`) and dot-delimited children.
   - Refine `.complexity/map.yaml` until **all traceability findings are zero** (`unmapped-req`, `unmapped-target`, `unmapped-symbol`, `orphan-mapping`).
   - Add `.complexity/cache.cx` to `.gitignore`.
   - Ask the user whether to install the pre-commit Git hook (`cx hooks install`) and whether they want to:
     - **Option A (Planned incremental adoption — recommended for large repos):** Group legacy findings into prioritized, dated cleanup bundles with `cx policy defer <bundle> --match <glob> --priority p1 --expires YYYY-MM-DD --reason "..."` (so zero *new* debt can enter while you burn down one bundle at a time with `cx analyze --focus <bundle>` and tighten with `cx policy prune`).
     - **Option B (Pay down now):** Keep `accepted: []` and `deferred: []` and clear the existing findings now.
     - *(Place `.complexityignore` at the **repository root** next to `.gitignore`—never inside `.complexity/`—and reserve it strictly for generated/vendored files, never to silence authored code.)*
2. **Record the baseline metrics** (`Modules`, `Structural`, `Arch Cost`, `Co-Location`, `certified`, `policy_checks`) and **commit the `.complexity/` setup before modifying any production code.**

## Phase 2 — Clear Debt in Top-Down Order (One Small Commit per Slice)

Work in this exact order so earlier cleanups simplify later ones, running focused tests + typecheck + `cx analyze . --json` and **committing after every verified slice** (never accumulate 50+ uncommitted files across hours):

1. **Dead code & retired flags (`dead`, `dead-symbol`, `retired-flag`):**
   - Pure deletions shrink the graph and eliminate noise before structural work. Verify with tests and commit.
2. **Directory organization (`mixed-dir`):**
   - Run `cx explain-cohesion <dir>` to see every cluster and file.
   - Move whole files into feature subdirectories and **update imports directly across callers and tests** — do **not** leave pass-through re-export barrel shims behind.
   - Update `.complexity/map.yaml` paths, verify tests + `cx analyze`, and commit.
3. **Function readability (`cognitive`, `cyclomatic`):**
   - Flatten deeply nested control flow with early returns and clean domain helpers inside the owning module.
   - Verify tests and commit.
4. **Requirement, module, and layout cleanup (`mixed-req`, `mixed-module`, `shallow-port`, `reexport-bypass`, `over-fragmented`, `misplaced`, `cyclic-scc`):**
   - Run `cx explain-cohesion <target>` to inspect the **complete** cluster membership.
   - For `mixed-req`, refine `.complexity/spec.yaml` into natural dot-delimited sub-requirements and update `map.yaml`.
   - For `mixed-module`, split only along genuine domain seams and update callers directly.
   - For `reexport-bypass`, strip pass-through `export { ... } from ...` re-exports and update callers to import from the defining modules.
   - For `over-fragmented`, merge single-caller micro-fragments back into their sole sibling caller; for `misplaced`, relocate isolated files into the directory that owns 100% of their neighborhood.
   - Run `cx diff <base_branch>` (e.g., `cx diff main` or `cx diff master`, or MCP `diff_paths`) before finishing to verify `Arch Cost` and Pareto verdict (`ParetoImprovement` or justified tradeoff — not an accidental `Arch Cost` spike from over-fragmentation), run tests, and commit.

## Hard Anti-Ceremony Guardrails

If you catch yourself doing any of these, **STOP** — you are adding ceremony instead of reducing complexity:

- **No `/tmp/` AST-shredding scripts:** Never write ad-hoc Node/Python codemod scripts in `/tmp/` to mechanically slice classes or files. Make clean, readable, intentional edits.
- **No inheritance-chain class splits:** Never break a class into `class C extends B extends A` just to spread methods across files.
- **No pass-through re-export barrels:** Never split 1 file into 10 micro-files glued together by `export { ... } from ...` shims to avoid updating imports (`cx` flags internal pass-through barrels as `ShallowPort` anyway, and `Arch Cost` will spike).
- **No delegating shell classes over free-function bags:** Turning a cohesive class into a forwarding shell over generated function files adds indirection without reducing complexity.
- **Watch `Arch Cost` and module count with `cx diff <base_ref>`:** If clearing a `mixed-module` finding adds +15 micro-files and pushes `Arch Cost` *up* significantly against the base branch, the split is ceremony, not simplification.
- **Never inspect or modify `cx`'s own source code** to reverse-engineer clusters — use `cx explain-cohesion <target>` and `cx explain-boundary <node_id>`.

## When to Escalate to the User

If a `mixed-module` finding sits on a single cohesive class implementing a single port interface (for example, a persistence repository or third-party payment gateway) where a clean split requires splitting the **port interface itself**, stop and present the real architectural options to the user:
1. Split the port interface and its implementation along the domain clusters shown by `cx explain-cohesion`, **or**
2. Keep the implementation unified and record an explicit waiver (`cx policy waive <id> --reason "..." --adr "..."`).
