# ComplexityGuard (`cx`) — Finding Diagnosis & Fix Recipes

## Traceability & Dead Code

- **`dead` (`DeadModule`) / `dead-symbol` (`DeadSymbol`) — Run `cx trace <target>` first, then follow this exact 4-way decision tree:**
  1. **`Reachable: no` and `test callers: none`:** Zero production callers and zero test callers → delete the file or unexported helper.
  2. **`Reachable: no` with `test callers (N) (test-only — move into a test file)`:** `cx` flags this **intentionally** — production liveness is strictly isolated from tests so test-only scaffolding doesn't pollute production files. **Move the helper into a test file** (`*_test.go` / test helper module under `test_paths:`) and update its listed test callers.
  3. **Real executable, CLI script, published SDK, or dynamically-discovered directory:** Add single executables to `entry_points:` + `mappings:`; declare multi-file exported SDKs under `projects:` (`boundary_mode: open_world`, `satisfies: [<req>]`), and declare framework/runner-discovered entry directories (routes, plugin dirs, catalogs — especially TS/JS folders without `index.*`) under `projects:` with `extra_entry_points: ["<glob>"]` + `satisfies: [<req>]` (prefer `projects:` over top-level `extra_entry_points:`, which does not attribute requirements).
  4. **Test-only helper library outside `tests/` or `*_test.*`** (e.g., `mcptest/`, `testutil/`): Declare its directory under `test_paths:` in `.complexity/map.yaml` so it is analyzed in the test stratum (note: `test_paths:` marks helpers requiring a test-suite importer, not test roots).
- **`dead-test` (`DeadTestModule`) / `orphaned-test` (`OrphanedTest`):**
  - `dead-test`: Unreachable test helper imported by no live test suite → delete it. If it is actually a standalone CLI/automation script mistakenly placed under `tests/`, move it outside `tests/` (e.g., `scripts/`) and register it as an entry point; if it is a dynamically-discovered suite with a non-test filename mistakenly listed in `test_paths:`, remove it from `test_paths:` and declare its directory under `projects:` with `extra_entry_points: ["<glob>"]` + `satisfies: [<req>]`.
  - `orphaned-test`: Test suite exercising only unreachable/dead production code → delete alongside the dead production module (or fix missing production `entry_points` if the production module is actually live).
- **`unmapped-target` / `unmapped-symbol`:**
  - Reachable from an entry point, but not reachable from any active mapped requirement. Either delete speculative code, map the true feature entry file/symbol in `.complexity/map.yaml` under the active requirement it serves, or (for a directory of framework-discovered entry files listed in top-level `extra_entry_points:`) move the glob into a `projects:` entry (`path:`, `extra_entry_points:`, `satisfies: [<req>]`).
- **`unmapped-req` / `orphan-mapping` / `conflicting-delegation`:**
  - Every active requirement in `spec.yaml` must appear in either `mappings` or `delegated` (never both, never neither), and every mapped target must exist on disk as an exact file or `file::symbol` (never a directory path).
- **`retired-flag` (`RetiredFlag`):**
  - Feature flag is no longer backed by any active requirement's `flag:` field. Collapse the branch to the winning path and delete the retired branch.

## Boundaries, Wrappers & Cycles

- **`shallow-port` (`ShallowPort`):**
  - Run `cx explain-boundary <node_id>` first.
  - Useful abstraction boundaries (interfaces/adapters reducing fan-in, hiding wide surfaces, or isolating churn) and `OpenWorld` package roots are protected automatically.
  - Genuine 1:1 pass-through wrappers and internal pass-through re-export barrel shims (`export { ... } from ...` hiding nothing) should be inlined/removed by updating callers to import the real modules directly.
- **`reexport-bypass` (`PassThroughReexport`):**
  - Module mixes local concrete logic with pass-through `export { ... } from ...` re-exports from other files (a "half-barrel").
  - Remove the pass-through re-export lines, keep the module's local logic intact, and update callers to import the re-exported symbols directly from their defining modules.
- **`cyclic-scc` (`CyclicCoupling`):**
  - Break circular runtime imports by extracting shared domain types into a leaf module or inverting one edge behind a real port interface.

## Responsibility Cohesion (Mixed Responsibilities)

- **`mixed-module` / `mixed-dir` / `mixed-req`:**
  - **Always run `cx explain-cohesion <target>` first** to see every cluster and every member symbol/file with its cognitive complexity and demand. Never guess from the 3-item preview in `cx analyze`.
  - **`mixed-dir` (kitchen-sink directory):** Organize files into cohesive feature subdirectories and update callers' imports directly (never leave re-export barrel shims behind).
  - **`mixed-module` (kitchen-sink file):** Split along genuine domain boundaries. Never split a class via inheritance chains (`extends`), never turn a class into a pass-through delegating shell over free-function bags, and never leave stacked re-export barrels. If a single cohesive class implements a single wide port interface, escalate to the user: split the port interface + implementation, or record an ADR waiver (`cx policy waive`).
  - **`mixed-req` (overly broad requirement):** Decompose into dot-delimited sub-requirements (`billing.checkout`, `billing.webhooks`). Keep cross-cutting glue on the parent (`own`) and move focused sub-areas onto children (`subtree`).
- **`over-fragmented` (`OverFragmentedModule`):**
  - Private module imported by only a single sibling in the same directory while duplicating shared imports, inflating `Arch Cost`. Consolidate it back into its sole sibling caller (unexported helpers).
- **`misplaced` (`MisplacedModule`):**
  - Zero connections inside its current directory while 100% of its active callers and dependencies live in one other non-entrypoint directory. Relocate the file into that owning directory and update imports + `.complexity/map.yaml`.

## Structural Readability Checks (`policy_checks`)

- **`cognitive` (`HighCognitive`) / `cyclomatic` (`HighCyclomatic`):**
  - Extract cohesive, well-named private helpers inside the owning module, or replace deeply nested conditionals with early returns / flat typed dispatch.
  - Flat dispatch alone does not excuse a mega-switch (`max_cyclomatic`), and helper extraction should clarify intent rather than scatter 2-line fragments across extra files.
