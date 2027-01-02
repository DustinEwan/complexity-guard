# ComplexityGuard (`cx`) — Brownfield Adoption & Burn-Down Playbook

Follow these two explicit step-by-step procedures. Do **not** skip steps, do **not** improvise repo-wide catch-all bundles, and do **not** split user decisions across multiple rounds of prompts.

---

## Procedure 1 — Setup & Baseline ("Set up ComplexityGuard")

Execute Steps 1–4 **autonomously** (do not stop mid-setup to ask about obvious generated/vendored ignores, SDK entry points, or `test_paths:`), then ask the **single combined question** in Step 5.

### Step 1 — Inspect Auto-Detected Boundaries (Preview Only)
Run `cx extract-spec .` (without `--write`) to see the auto-detected `boundary_mode` and `entry_points`, and inspect the top-level directory layout. *(Do not keep `constraint.nonfunctional.*` placeholder requirements.)*

### Step 2 — Write Initial Configuration Files
Create these files in one clean pass (see `cx skills specs` for exact syntax):
1. **`.complexityignore`** (at **repo root**, next to `.gitignore` — only if the repo has unambiguous generated/vendored files like `third_party/**`, `*_generated.*`, `*.pb.*`, build artifacts; **never** ignore authored source code).
2. **`.complexity/spec.yaml`**:
   - Set `boundary_mode: closed_world` for apps and mixed app + SDK monorepos (`open_world` only for pure library repos with no app binary).
   - Define real top-level domain requirements (`auth`, `billing`, `cli`, `providers`, etc.) and dot-delimited children where clearly distinct.
3. **`.complexity/map.yaml`**:
   - List real binaries/scripts in `entry_points:` (keeping standalone executable scripts outside `tests/`, since paths under `tests/` stay in the test stratum even if listed in `entry_points:`).
   - For any nested exported library/SDK subprojects, declare them under **`projects:`** with `boundary_mode: open_world` and `satisfies: [<domain>]`. For any **multi-file directory whose files are discovered dynamically by a framework, router, plugin loader, or catalog runner** (especially TS/JS folders without `index.*`), declare a **`projects:`** entry with `path:`, `extra_entry_points: ["<glob>"]` (relative to `path:`), and `satisfies: [<domain>]` — never top-level `extra_entry_points:` alone, which marks files reachable without attributing requirements (`unmapped-target`).
   - List any non-standard test-helper/fixture directories (`mcptest/`, `testutil/`, `__mocks__/`) in `test_paths:` (for helpers imported by test suites — never for non-test-named dynamically-discovered entry files).
   - Map every active requirement using **exact file paths or `file::symbol` targets** (never bare directory/package names).
4. **`.complexity/policy.yaml`**: `allowance: 0`, `accepted: []`, `deferred: []`.
5. **`.gitignore`**: Add `.complexity/cache.cx`.

### Step 3 — Run `cx triage .` & "Fix the Lens" First (Before Deferring or Refactoring!)
Run **`cx triage .`** from the repo root (never `cx analyze <subdir>` and never dump thousands of raw findings to write ad-hoc scripts). Act on its **Suspected Config / Boundary Anomalies** immediately:
1. **`[DEAD-SUBTREE]` clusters** (e.g., an entire published SDK or plugin folder showing dozens of `dead_module`s + cascading `orphaned_test`s): spot-check 1–2 files per subtree and classify:
   - Exported multi-file SDK/library subproject → add a `projects:` entry (`path:`, `boundary_mode: open_world`, `satisfies: [<domain>]`) in `.complexity/map.yaml` (never try to list hundreds of individual SDK files in `mappings:`!).
   - Standalone plugin/script/worker loaded externally → add to `extra_entry_points:` (and `mappings:`) in `.complexity/map.yaml`.
   - Test-helper or fixture package without standard test suffixes → add its glob to `test_paths:` in `.complexity/map.yaml`.
   - Generated / vendored code → add to `.complexityignore`.
   - Genuinely abandoned dead subtree → leave it to delete during burn-down.
2. **`[OUTLIER-FILE]` readability spikes** (single file with 8+ readability findings): verify it is not generated/vendored (e.g., protobuf, OpenAPI, unicode tables, parser tables) → add generated files to `.complexityignore` rather than hand-refactoring them.
3. **Third-party attribution audit (in-tree ports & vendored codecs/parsers):** Check `NOTICE`, `THIRD_PARTY_NOTICES*`, and non-author `SPDX-FileCopyrightText` / upstream-port license headers for in-tree ports of third-party libraries (e.g., ported codecs, parsers, or formatters). List any discovered third-party ports for explicit user confirmation in Step 5 before deferring or refactoring them into `.complexityignore`.
4. **Traceability config errors** (`unmapped_requirement`, `unmapped_target`, `unmapped_symbol`, `orphan_mapping`): drive these to **zero** by refining `map.yaml` and splitting overly broad `mixed_responsibility_requirement` entries into natural dot-delimited children.
5. **Re-run `cx triage .`** to verify that the config anomalies and their cascading `orphaned_test` findings cleared **before** building the matrix or creating deferred bundles.

### Step 4 — Review the Built-In Matrix & Bottom-Up Order
`cx triage .` prints the bottom-up **Domain × Complexity-Class Matrix** (`Layer | In | Dead (p0) | Struct (p1) | Readabil (p2) | Total`), **Bottom-Up Burn-Down Order** (exact directory layers `L0` → `L1` → … → `test` with inbound fan-in `in=N`), and **Readability Distribution** directly (pass `--top 20` or `--json` if you need every row) — no ad-hoc aggregation scripts needed.

### Step 5 — Present Baseline & Ask ONE Combined Question
Show the user:
- Files created, `Ignored: N` patterns applied, any nested `projects:` or config anomalies resolved in Step 3, and any in-tree third-party ports found in `NOTICE` / `THIRD_PARTY_NOTICES*` / `SPDX-FileCopyrightText` needing `.complexityignore` confirmation,
- The **Domain × Complexity-Class Matrix**, **Bottom-Up Burn-Down Order**, and **Readability Distribution** straight from `cx triage .`.

Then ask **all decisions together in ONE prompt** (and wait for the answer):
- **(a) Pre-commit hook:** Should I install `.githooks/pre-commit` (`cx hooks install .`)?
- **(b) Backlog plan & priority order:**
  - If total findings **< ~80**: Pay down now (slice by slice), or defer into per-package matrix bundles?
  - If total findings **≥ ~80**: Recommend creating **per-package matrix bundles** (`cx policy defer`) following `cx triage`'s domino order (`p0` dead/hygiene → `p1` structure/cohesion → `p2` readability) so `cx analyze . --check` passes immediately and blocks all *new* complexity.
- **(c) Expiry & commits:** If deferring, do you want expiry dates (`--expires YYYY-MM-DD`) or undated planning-only bundles? And may I commit each verified batch as we go?
- **(d) Readability strategy** *(include ONLY when readability dominates the backlog, e.g. > 100 `high_cognitive`/`high_cyclomatic` findings)*: Show the exact `cx triage` split (prod vs. test, borderline vs. heavy/extreme) and ask whether to:
  1. Keep default caps (`max_cognitive: 20`, `max_cyclomatic: 35`) and defer readability into per-package bundles,
  2. Step-ratchet caps temporarily in `policy.yaml` using `cx triage`'s severity buckets (e.g., set `max_cognitive: 60` or `50` first so only the `heavy`/`extreme` god functions are in scope, then tighten in steps down to `20` — **never** set caps above the repo's worst function just to hide everything, and **never** run `cx query --target '**' --all`), or
  3. Focus this session on structural debt (`p0` / `p1`) and leave readability (`p2`) deferred for follow-up.

### Step 6 — Apply the User's Choices
1. If **(a) = yes**: Run `cx hooks install .`.
2. If **(b) = defer**: Create **one bundle per non-zero cell in your Step 4 matrix** — **NEVER** dump hundreds or thousands of findings into 1–3 repo-wide catch-all bundles like `legacy-dead-code` or `legacy-readability`!
   - Target **~10–60 findings per bundle** (if a single package cell has > ~80 findings, split it by sub-package, e.g. `readability-coding-cli`, `readability-coding-host`):
     ```bash
     cx policy defer dead-<pkg> --match "<pkg>/**" \
       --kind dead,dead-symbol,retired-flag,dead-test,orphaned-test \
       --priority p0 [--expires YYYY-MM-DD] --reason "Clear dead code in <pkg>"

     cx policy defer structure-<pkg> --match "<pkg>/**" \
       --kind mixed-dir,mixed-module,shallow-port,reexport-bypass,over-fragmented,misplaced,cyclic-scc \
       --priority p1 [--expires YYYY-MM-DD] --reason "Resolve structural debt in <pkg>"

     cx policy defer readability-<pkg> --match "<pkg>/**" \
       --kind cognitive,cyclomatic \
       --priority p2 [--expires YYYY-MM-DD] --reason "Decompose complex functions in <pkg>"
     ```
     *(Omit `--expires` if the user chose undated planning bundles. `cx policy defer` updates `.complexity/cache.cx` in-place so the next check is instant.)*
   - Run `cx analyze . --check` from repo root and verify **`Policy Gate: PASS`**.
3. If **(c) = commits authorized**: Commit the `.complexity/` setup (and `deferred:` plan) before touching any production code.

---

## Procedure 2 — Burn-Down Loop ("Work through findings / make cx pass")

Execute Steps 1–5 **one matrix cell / bundle at a time**, using `cx triage` to target stacked hotspots and domino cascades.

### Step 1 — Pick the Next Matrix Cell (Topological Bottom-Up Order)
Never pick packages purely by smallest size. Because `cx` computes `mixed_responsibility_module` for callers and tests from the exact production files they reference, splitting a lower-layer production file *after* cleaning its callers, mirrored/embedded bundles, or test suites re-partitions already-cleared files and forces repeat work.

Follow this exact order using `cx triage . --all`'s **Bottom-Up Burn-Down Order**:
1. **First (`p0` dead-code sweeps):** Clear `dead-<pkg>` cells first (deletions and moving test-only helpers shrink the graph and never fragment downstream callers).
2. **Next (topological bottom-up, tie-broken by fan-in / size):** Work strictly from lowest topological layer upward — `L0` shared leaf utilities/libraries → core domain packages (`L1`, `L2`, …) → high-level apps/CLIs → cross-package integration/conformance test suites (`test/`) **last**. Within the same layer, prioritize higher inbound fan-in (`in=N`) and smaller packages first so shared foundations (and any mirrored/embedded artifacts built from them) stabilize once.
3. **Within each package (production before tests):** Clear production files (`structure-<pkg>` + production `readability-<pkg>`) first, then clean that package's `*_test.*` files once production file boundaries have settled (so test cohesion partitions and filename-based AST tests only update once).

### Step 2 — Triage the Bundle & Inspect Hotspots Using `cx`
Run **`cx triage . --focus <bundle>`** first (takes milliseconds on the warm cache) to see the bundle's **Bottom-Up Burn-Down Order**, **Top Batching Directories** (with `[L# in=#]`), and **Top Stacked Files** (`[split mixed_module first]`), then inspect details directly with `cx`:
- Specific findings in the bundle: `cx analyze . --focus <bundle>`
- Symbols & complexities in a package: `cx query --target "<pkg>/**"`
- Production callers, owning requirements, & exact AST test callers: `cx trace <file>::<symbol>`
- Requirement footprint: `cx query --req <domain>`
- Full file/dir/req split clusters: `cx explain-cohesion <target>`
- Wrapper/port verdict: `cx explain-boundary <node_id>`

### Step 3 — Batch Fixes by File / Package (Never 1-Finding-Per-Commit!)
- Follow the exact decision trees in `cx skills findings` (especially the 4-way `dead`/`dead-symbol` tree: delete if 0 callers; **move into a test file** if called only by tests; register real entry points; declare test helper dirs in `test_paths:`).
- **Clear stacked files in one pass:** If `cx triage` shows a file has `mixed_responsibility_module` + multiple `high_cognitive` / `high_cyclomatic` / `dead_symbol` findings, call `cx explain-cohesion <file>` once and split + simplify the entire file in **one** edit pass so all stacked findings clear together.
- **Batch by package (~10–30 findings per commit):** Read and fix sibling findings across a package before running package tests, `cx policy prune`, and committing — do not run test + prune + commit after every single 1–2 finding micro-edit.

### Step 4 — Verify Proportionally to Edit Risk (Never Over-Test Micro-Edits!)
| Edit Scope | Required Verification |
|---|---|
| **Mid-batch micro-edit** (extract inner loop / helper, delete unused private helper in 1 file) | **Compile/typecheck only** (`go test -run '^$' ./<pkg>`, `tsc --noEmit`, `cargo check`) or **1 targeted unit test** (`go test -run TestFoo -timeout 30s ./<pkg>`). |
| **Finished file/package batch or bundle** (10–40 findings in 1 package) | Scoped package unit tests with timeout (`go test -short -timeout 60s ./<pkg>`, `vitest run <file>`, `cargo test --test <suite>`), then `cx policy prune` + `cx analyze . --check` + `cx diff <base_ref>`. |
| **Session / PR milestone** | Broader integration test suite once before finishing. |

### Step 5 — Prune, Checkpoint, and Re-Triage
```bash
cx policy prune
cx analyze . --check
```
- `cx policy prune` updates `.complexity/cache.cx` in-place so `cx analyze . --check` and the `git commit` pre-commit hook are instant cache hits.
- If commits are authorized, commit each finished package batch / cleared cell immediately (never pile up 100+ uncommitted files).
- Re-run `cx triage . --focus <bundle>` every 2–3 commits to pick the next highest-leverage hotspot and see what cascade-cleared.

---

## Mandatory Subagent Brief (REQUIRED Whenever Delegating a Slice)

**Do NOT swarm** (never run 4–8 concurrent edit/test agents — parallel builds exhaust RAM/CPU and cause overlapping compile errors). Work sequentially yourself, or delegate at most **1–2** strictly disjoint leaf packages.

**Subagents do NOT inherit this skill.** Whenever you spawn a subagent to work on a bundle/package, **paste these 6 rules verbatim into its prompt**:

1. **Load recipes first:** Run `cx skills findings` before editing. Always run `cx` from the **repo root** (never `cx analyze <subdir>`).
2. **Use `cx` for all graph & caller lookups:** Start with `cx triage . --focus <bundle>` to pick stacked hotspots, then use `cx analyze . --focus <bundle>`, `cx query --target "<pkg>/**"`, `cx trace <file>::<sym>` (reports both production requirements and exact AST `test callers`), `cx explain-cohesion <target>`, and `cx explain-boundary <node_id>`.
3. **Test-only `dead-symbol` rule:** `cx` intentionally isolates production liveness from tests. If a flagged `dead-symbol` in a production file is only called by tests, **move it into a `*_test.*` file** instead of looking for a config flag or leaving it in production.
4. **Batch bottom-up by file/package & verify proportionally:** Work from lowest-layer packages upward (`L0` leaves first, cross-package `test/` suites last). Within a package, split/simplify **production files before `*_test.*` files**, clearing all stacked findings in a file (`mixed_module` + `high_cognitive` + `dead_symbol`) in one pass and batching sibling package edits together. For mid-batch checks, run compile-only (`go test -run '^$' ./<pkg>`, `tsc --noEmit`, `cargo check`) or a single targeted `-timeout 30s` test. Run that package's unit tests (`-short -timeout 60s`) once when the batch/cell is complete — **never** run repo-wide or slow subtree test suites.
5. **No ceremony / no config tampering:** No `/tmp/` scripts, no inheritance splits, no re-export barrels, and no modifying `.complexity/policy.yaml` waivers or caps.
6. **Finish cleanly:** Run `cx policy prune` + `cx analyze . --check` from repo root and report exact files changed and tests run.

---

## Hard Anti-Ceremony Guardrails & Escalation

- **Never silently narrow the gate** to a single leaf package to print `PASS`.
- **No `/tmp/` AST-shredding scripts**, **no inheritance-chain class splits**, **no pass-through re-export barrels**, **no delegating shell classes over free-function bags**, and **never inspect `cx`'s own source code**.
- **Watch `Arch Cost` with `cx diff <base_ref>`:** If a split spikes `Arch Cost` by scattering micro-files, it is ceremony, not simplification.
- **Escalate to the user** only when: (1) a `mixed-module` sits on a single cohesive class implementing a single wide port interface (split port + impl vs. ADR waiver), or (2) a backlog is far larger than the user's requested single-pass fix (show `cx triage` + the Domain × Class matrix and propose matrix bundles).
