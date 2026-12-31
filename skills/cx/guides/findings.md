# ComplexityGuard (`cx`) — Finding Diagnosis & Fix Recipes

## Traceability & Dead Code

- **`dead` (`DeadModule`) / `dead-symbol` (`DeadSymbol`):**
  - Delete genuinely unused files or private helpers.
  - If a file really is an executable entry point (e.g., CLI script, framework route), verify with the user and add it to `entry_points` or `extra_entry_points` in `.complexity/map.yaml`.
- **`unmapped-target` / `unmapped-symbol`:**
  - The code is reachable from an entry point but not reachable from any active mapped requirement. Either delete speculative/gold-plated code, or map the true feature entry point in `.complexity/map.yaml` under the active requirement it serves.
- **`unmapped-req` / `orphan-mapping` / `conflicting-delegation`:**
  - Every active requirement in `spec.yaml` must appear in either `mappings` or `delegated` (never both, never neither), and every mapped target must exist on disk.
- **`retired-flag` (`RetiredFlag`):**
  - The feature flag is no longer backed by any active requirement's `flag:` field. Collapse the branch to the winning path and delete the retired branch.

## Boundaries, Wrappers & Cycles

- **`shallow-port` (`ShallowPort`):**
  - Run `cx explain-boundary <node_id>` (or MCP `explain_boundary`) first.
  - Useful abstraction boundaries (interfaces/adapters that reduce fan-in, hide wide surfaces, or isolate high-churn dependencies) and `OpenWorld` package roots are protected automatically.
  - Genuine 1:1 pass-through wrappers and internal pass-through re-export barrel shims (`export { ... } from ...` that hide nothing) should be inlined/removed by updating callers to import the real modules directly.
- **`cyclic-scc` (`CyclicCoupling`):**
  - Break circular runtime imports by extracting shared domain types into a leaf module or inverting one edge behind a real port interface.

## Responsibility Cohesion (Mixed Responsibilities)

- **`mixed-module` / `mixed-dir` / `mixed-req`:**
  - **Always inspect the full breakdown first:** Run `cx explain-cohesion <target>` (or MCP `explain_cohesion`) to see every cluster and every member symbol/file with its cognitive complexity and demand. Never guess from the 3-item preview in `cx analyze`.
  - **`mixed-dir` (kitchen-sink directory):** Organize files into cohesive feature subdirectories and update callers' imports directly (do **not** leave re-export barrel shims behind).
  - **`mixed-module` (kitchen-sink file):** Split along genuine domain boundaries. Do **not** split a class via inheritance chains (`extends`), do **not** turn a class into a pass-through delegating shell over free-function bags, and do **not** leave stacked re-export barrels. If a single cohesive class implements a single port interface (e.g. a repository or external gateway), consider whether the port interface itself conflates multiple responsibilities — if so, discuss splitting the port vs. recording an ADR waiver with the user.
  - **`mixed-req` (overly broad requirement):** Decompose into dot-delimited sub-requirements (`billing.checkout`, `billing.webhooks`). Keep genuine cross-cutting glue on the parent (`own`) and move focused sub-areas onto children (`subtree`).

## Structural Readability Checks (`policy_checks`)

- **`cognitive` (`HighCognitive`) / `cyclomatic` (`HighCyclomatic`):**
  - Extract cohesive, well-named helper functions or replace deeply nested conditionals with early returns / flat typed dispatch.
  - Remember: flat dispatch alone does not excuse a bloated mega-switch (`max_cyclomatic`), and helper extraction should clarify intent rather than scatter 2-line fragments across extra files.
