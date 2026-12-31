# Case Study: Brownfield Refactor of a Production TypeScript Web Application

This case study documents applying **ComplexityGuard (`cx`)** to an existing, private production TypeScript web application (~18k LOC of production code + an automated unit/E2E test suite) with **zero waivers**, **zero deferred bundles**, and **zero `.complexityignore` exclusions**.

All project identifiers, vendor names, and proprietary details have been anonymized; every file count, line count, complexity score, and structural diff below comes directly from `git diff master`, `cx diff`, `cx verify-lean`, `tsc --noEmit`, and the project's test runner.

---

## Why This Matters

Even well-engineered codebases slowly accumulate structural friction. Each new feature is reasonable on its own, yet after a few months a developer (or coding agent) opening a folder has to sift through dozens of unrelated files, read past unrelated logic inside the same module, or chase tiny single-use helper files just to make a small change.

Most static tools struggle here because they rely on fixed rules—like capping line count or files per directory—which either miss real structural tangles or force busywork splits on cohesive code. **ComplexityGuard treats architecture as a cost tradeoff instead:**

- **Co-location cost** captures the distraction of cramming unrelated concerns into the same file or folder.
- **Arch cost** captures the overhead of splitting code across files—extra module boundaries, imports, and exposed interfaces.
- Because the tool weighs **both** sides at once, it only recommends a split when the clarity gained outweighs the wiring added—and it catches the reverse (*over-fragmentation*) when a tiny single-caller file should be merged back in.

**Why this is practical now:** Historically, keeping an explicit requirements spec and code-to-requirement mapping in sync as a codebase evolves was far too tedious for a human development team to sustain. Coding agents flip that tradeoff—updating `.complexity/{spec,map,policy}.yaml` and executing large structural refactors is trivial for an agent, while giving both humans and agents an accurate map of why every file exists and immediate feedback when structure drifts. In fact, the entire brownfield adoption and refactor documented below was carried out by a coding agent guided directly by `cx`.

---

## Headline Results (`master` vs. Refactored)

```text
$ cx diff master
Structural: 80401 -> 44000 (delta -36401)
  Arch Cost:   19282 -> 18925 (delta -357)
  Co-Location: 61119 -> 25075 (delta -36044)
Pareto:     ComplexityShiftingTradeoff
Scalar:     80401 -> 44000 (delta -36401)
New unwaived findings: 0
Resolved findings:     49
Policy Gate: PASS
```

| Metric | Before (`master`) | After | Delta |
|---|---:|---:|---:|
| **Total Structural Cost** (`arch + co-location`) | `80,401` | **`44,000`** | **`-36,401` (`-45.3%`)** |
| **Intra-Module Co-Location** | `61,119` | **`25,075`** | **`-36,044` (`-59.0%`)** |
| **Inter-Module Arch Cost** | `19,282` | **`18,925`** | **`-357` (`-1.9%`)** |
| **Cognitive Axis** (`inter-module + intra-module`) | `77,145` | **`40,497`** | **`-36,648` (`-47.5%`)** |
| **Code Axis** (internal AST/module weight) | `3,256` | `3,503` | `+247` (`+7.6%`) |
| **Actionable Findings** (`certified` + `policy_checks`) | `49` | **`0`** | **`-49` (`-100%`)** |
| **Policy Waivers / Deferments / Ignores** | — | **`0` / `0` / `0`** | Strict `allowance: 0` |
| **Production Modules (Reachable)** | `78` | **`116` (`116` reachable)** | `+38` focused modules |
| **Analyzed Test Modules (Live)** | `70` | **`94` (`94` live)** | `0` dead, `0` orphaned |
| **Feature Subdirectories** (`core`, `ports`, `adapters`, `tests`) | `11` | **`68`** | Domain-sliced tree |
| **Unit Tests & Typecheck** | Pass | **364 pass, 0 fail; `0` `tsc` errors** | Zero regressions |

The sections below show **concrete before-and-after diffs** from each class of finding ComplexityGuard caught.

---

## Exhibit 1: Flat "Kitchen-Sink" Folders → Domain-Sliced Trees (`mixed-dir`)

Before the refactor, the repository already followed a Hexagonal layout (`core/`, `ports/`, `adapters/`, `entrypoints/`), yet every layer had grown into a flat catch-all folder where files relied on naming prefixes (`billing-*`, `automation-*`, `tracker-*`, `workflow-*`) instead of directory boundaries:

```text
BEFORE (master)                                 AFTER (domain-sliced via PartitionGraph)
───────────────────────────────────────────     ───────────────────────────────────────────
adapters/  (53 flat files)                      adapters/
├── auth.ts                                     ├── automation/   (execution/, persistence/)
├── automation-api.ts                           ├── billing/      (gateway/, persistence/)
├── automation-run-executor.ts                  ├── checks/       (5 files)
├── automation-runner.ts                        ├── decisions/    (1 file)
├── automation-webhook-api.ts                   ├── http/         (6 files)
├── automation-worker.ts                        ├── identity/     (4 files)
├── billing-api.ts                              ├── infrastructure/
├── billing-config.ts                           ├── rules/        (2 files)
├── billing-write-lease.ts                      ├── trackers/     (credentials/, sources/, persistence/)
├── check-history-api.ts                        ├── web/          (2 files)
├── ... (43 more flat files)                    └── workflows/    (evaluation/, stores/)

ports/  (10 flat files)                         ports/
├── automation.ts           (monolith)          ├── automation/   (events, rules, runs)
├── billing.ts              (1,212 lines!)      ├── billing/      (7 focused contracts)
├── decision-model.ts                           ├── checks/       (5 files)
├── development-evidence.ts                     ├── decisions/    (1 file)
├── ticket-comment.ts                           ├── trackers/     (1 file)
├── ... (5 more flat files)                     └── workflows/    (1 file)

tests/  (80 flat files)                         tests/
├── api-specs.test.ts                           ├── automation/   (persistence/, providers/, runs/, webhooks/)
├── automation-worker.test.ts                   ├── billing/      (checkout/, events/, gateway/, persistence/)
├── automations.test.ts                         ├── checks/       (6 files)
├── billing-api.test.ts                         ├── decisions/    (4 files)
├── billing-contract.test.ts                    ├── helpers/      (5 shared test helpers)
├── billing-state-machine.test.ts               ├── identity/     (10 files)
├── provider-resilience.test.ts (1,185L!)       ├── infrastructure/
├── ... (73 more flat files)                    ├── trackers/     (11 files)
                                                ├── web/          (4 files)
                                                └── workflows/    (authoring/, evaluation/, pages/)
```

**Why this mattered numerically:**
- `cx` flagged `mixed-dir:adapters`, `mixed-dir:core`, `mixed-dir:ports`, and `mixed-dir:tests` from their dependency clusters—not from an arbitrary "max N files per folder" rule.
- **Inter-module Arch Cost actually dropped (`19,282 → 18,925`, `-357`)** while organizing 11 flat folders into 68 feature subdirectories, because splitting mixed files removed cross-domain imports that had been leaking across unrelated features.

---

## Exhibit 2: Splitting a 1,212-Line "God-Contract" (`mixed-module` in `ports/`)

`ports/billing.ts` was a single **1,212-line** file exporting interfaces, validators, and error types for six separate concerns: catalog plans, pricing snapshots, checkout attempt reservations, webhook events, billing state projections, and database persistence.

Because every billing consumer imported `ports/billing.ts`, a route handler checking a plan price was coupled to the full exported surface and churn of webhook event types and database repository contracts.

```text
BEFORE: 1 God-Contract (1,212 lines)            AFTER: 7 focused contracts (1,264 lines)
───────────────────────────────────────         ───────────────────────────────────────
ports/billing.ts                 1,212L         ports/billing/
  ├─ plain-data runtime guards                    ├── billing-data.ts             118L
  ├─ plan catalog types                           ├── plan.ts                      37L
  ├─ price snapshot & validation                  ├── price.ts                    333L
  ├─ checkout attempt & gateway ports             ├── checkout.ts                 207L
  ├─ webhook event & ordering contracts           ├── events.ts                   274L
  ├─ public billing projection types              ├── projections.ts              214L
  └─ repository persistence port                  └── persistence.ts               81L
```

Because ComplexityGuard computes surface-aware cohesion (`module_exposure = cognitive + surface + volatility`) across exported types and interfaces—not just runtime functions—it caught the God-Contract even though port files contain almost no branching logic. Every consumer now imports only the narrow contract it actually uses.

---

## Exhibit 3: Untangling a 1,575-Line Dual State Machine & 190-Line Function (`mixed-module` + `cognitive` + `cyclomatic`)

In `master`, `core/billing-state-machine.ts` was **1,575 lines** (50 functions) bundling two independent state machines—**checkout attempt reservation** and **webhook event projection**—and culminated in a **190-line** `evaluateBillingEventInternal` function with **38 decision points**, failing both `max_cognitive = 20` and `max_cyclomatic = 35`.

### Module-Level Split

```text
BEFORE: 1 monolith (1,575 lines)                AFTER: 2 domain sub-trees (1,653 lines)
───────────────────────────────────────         ───────────────────────────────────────
core/billing-state-machine.ts    1,575L         core/billing/
  ├─ ID / date / plain-data helpers               ├── billing-state-primitives.ts  30L
  ├─ checkout reservation & leases                ├── checkout/
  ├─ checkout write-sequence planning             │   ├── billing-checkout-attempts.ts   299L
  ├─ persisted state shape validation             │   ├── billing-checkout-lifecycle.ts   99L
  ├─ event ordering & generation keys             │   ├── billing-checkout-state.ts       77L
  ├─ price & tenant mismatch guards               │   └── billing-checkout-write-plan.ts  96L
  └─ 190-line evaluateBillingEventInternal        └── events/
                                                      ├── billing-event-input.ts         107L
                                                      ├── billing-event-results.ts       127L
                                                      ├── billing-event-state.ts          91L
                                                      ├── billing-event-validation.ts    240L
                                                      └── billing-state-machine.ts       487L
```

### Function-Level Readability (`evaluateBillingEventInternal`)

Before, `evaluateBillingEventInternal` interleaved input validation, persisted-row shape checks, price validation, tenant checks, deduplication, subscription replacement, and mapping transitions inside deeply nested `if`/`else` blocks across **190 lines** (`38` decision points).

After decomposing the transition branches into dedicated helpers (`validatedIncomingEvent`, `validatedPersistedState`, `validateSubscriptionPrice`, `evaluateMappedEvent`), the entire entry pipeline dropped to **55 lines** (`cyclomatic = 13`, `cognitive = 15`) with flat, linear guard clauses:

```ts
// AFTER: core/billing/events/billing-state-machine.ts (55 lines | cyclomatic=13, cognitive=15)
export function evaluateBillingEventInternal(
  event: BillingEventProjection,
  state: BillingEventEvaluatorState,
  configuredPrice: BillingEventPriceConfig,
): BillingEventEvaluationResult {
  const incoming = validatedIncomingEvent(event);
  if (!incoming) return failureResult("invalid_event", state);
  event = incoming;

  const persisted = validatedPersistedState(state);
  if (!persisted) return failureResult("processing_failed", state);
  state = persisted;

  const priceConfig = configuredPriceExpectation(configuredPrice);
  if (!priceConfig) return priceFailureResult("processing_failed", state);

  if (
    state.projection?.providerPriceId != null &&
    state.projection.providerPriceId !== priceConfig.priceId
  ) {
    return priceFailureResult("processing_failed", state);
  }

  if (event.kind === "subscription") {
    const priceValidation = validateSubscriptionPrice(event, priceConfig);
    if (priceValidation !== "valid") {
      return priceFailureResult(
        priceValidation === "mismatch" ? "processing_failed" : "invalid_event",
        state,
      );
    }
  }

  if (hasTenantMismatch(event, state)) return failureResult("tenant_mismatch", state);
  if (event.kind === "ignored") return earlyEventResult(event, state);
  const organizationId = event.organizationId;
  if (organizationId === undefined) return earlyEventResult(event, state);
  if (recordedEventIdIncluded(state.recordedEventIds, event.eventId)) {
    return duplicateResult(state);
  }
  if (event.kind === "invoice") return unchangedResult(state, "recorded");

  return evaluateMappedEvent(event, state, organizationId);
}
```

The exact order of safety invariants (shape validation → price validation → tenant check → deduplication → state transition) is immediately visible on one screen.

---

## Exhibit 4: The Opposite Direction — Merging an Over-Fragmented Module (`over-fragmented`)

ComplexityGuard is a **two-sided optimizer**: it does not just push teams to split files. When a private module has only **one caller** in the same directory and duplicates shared imports across both files, `cx` computes whether merging it back saves more `ArchGraph` coupling than intra-module co-location it adds.

In `master`, `core/development-evidence-document.ts` was a 36-line file imported by **one single caller** (`core/development-decision.ts`), while duplicating three shared imports (`ticket-model`, `development-evidence` port, and `document-rendering`):

```ts
// BEFORE: core/development-evidence-document.ts (36 lines, sole caller: core/development-decision.ts)
import type { Ticket, TicketRules } from "./ticket-check.ts";
import type { DevelopmentEvidence } from "../ports/development-evidence.ts";
import { renderText } from "./document-rendering.ts";
import { renderTicketDocument } from "./ticket-document.ts";

export function renderDevelopmentEvidenceDocument(
  ticket: Ticket,
  evidence: DevelopmentEvidence,
  rules: TicketRules,
): string {
  const criteria = renderTicketDocument(ticket);
  const commits = evidence.commits.length > 0
    ? evidence.commits.map((message) => `- ${message}`).join("\n")
    : "(none)";
  const changes = evidence.changes.length > 0
    ? evidence.changes
      .map((change) => `### ${change.filename}\n\n${renderText(change.patch)}`)
      .join("\n\n")
    : "(none)";
  return [
    "# Ticket criteria",
    criteria,
    "# Development evidence",
    renderSection("pull request", ...),
    renderSection("commits", commits),
    renderSection("changed files", changes),
  ].join("\n\n");
}
```

`cx` flagged **3 such over-fragmented private modules** across `core/` and `adapters/`. Merging `renderDevelopmentEvidenceDocument` directly into `core/checks/development-decision.ts` deleted the extra file boundary and eliminated the duplicated cross-file dependency edges with zero loss of clarity.

---

## Exhibit 5: Breaking Up a 1,185-Line Monolithic Test Suite (`mixed-module` in `tests/`)

Test files are analyzed on a **stratified verification layer** (`TestSuiteGraph`): sibling unit tests verifying the *same* production subject are never split, while monolithic files verifying disjoint subsystems are flagged.

In `master`, `tests/provider-resilience.test.ts` had grown to **1,185 lines** (`partitionCost = 15,690`), importing 10+ adapters across 5 unrelated subsystems in one file:

```text
BEFORE: 1 monolithic test file (1,185 lines | partitionCost 15,690)
───────────────────────────────────────────────────────────────────
tests/provider-resilience.test.ts                                1,185L
  ├─ HTTP abort-signal timeouts & retry-loop guards
  ├─ provider pagination & partial-failure handling
  ├─ comment-writer cancellation & hanging response bodies
  ├─ encrypted credential rotation & revoked-grant health
  └─ concurrent OAuth refresh CAS & lease coordination

AFTER: 5 single-subject test suites (1,015 lines total — 170 lines shorter!)
───────────────────────────────────────────────────────────────────
tests/infrastructure/http-resilience.test.ts                        63L
tests/trackers/provider-source-resilience.test.ts                   61L
tests/automation/providers/managed-comment-resilience.test.ts      251L
tests/trackers/credential-manager-resilience.test.ts               205L
tests/trackers/oauth-coordination-resilience.test.ts               435L
```

Splitting along the clusters `cx explain-cohesion` identified didn't just make each failure pinpoint its subsystem—extracting shared fixtures into `tests/helpers/` actually **reduced total test code by 170 lines** (`1,185 → 1,015`) with all 364 tests passing.

---

## Summary of All 49 Resolved Findings

| Category | Scope | Count | Outcome |
|---|---|---:|---|
| `MixedResponsibilityModule` | Production | `8` | Split God-Contracts, dual state machines, and multi-concern adapters |
| `MixedResponsibilityDirectory` | Production | `3` | Organized flat `adapters/`, `core/`, and `ports/` into feature subdirs |
| `OverFragmentedModule` | Production | `3` | Merged over-split single-caller fragments back into their callers |
| `DeadModule` & `DeadSymbol` | Production | `2` | Removed an unused script and an unreferenced private helper |
| `HighCognitive` & `HighCyclomatic` | Production | `20` | Brought 18 nested functions (`cog > 20`) and 2 high-branch functions (`cyc > 35`) into bounds |
| `MixedResponsibilityModule` | Tests | `7` | Split monolithic multi-subsystem test files by verified subject |
| `MixedResponsibilityDirectory` | Tests | `1` | Organized the flat 80-file `tests/` folder into domain subdirs |
| `HighCognitive` | Tests | `5` | Extracted setup/assertion helpers from 5 tangled test functions/fakes |
| **Total** | | **`49`** | **`0` waivers, `0` deferred bundles, `0` `.complexityignore` entries** |

---

## Honest Multi-Axis Tradeoff & Lean 4 Verification

ComplexityGuard never hides tradeoffs behind an opaque letter grade. In `cx diff master`, the verdict is explicitly **`ComplexityShiftingTradeoff`**:

- **Code axis:** `3,256 → 3,503` (**`+247`**, `+7.6%`) from module headers and extracted readability helpers.
- **Cognitive axis:** `77,145 → 40,497` (**`-36,648`**, `-47.5%`) from eliminating cross-concern co-location and decomposing 25 high-cognitive functions—a **~148:1 return** on cognitive structural load per unit of added module boilerplate.

Running the native Lean 4 conformance oracle (`cx verify-lean`) on the final branch independently verified exact numeric agreement with Rust across the entire repository:

```text
$ cx verify-lean .
Verifier:        lean4-cx-verify
Modules:         116 total (116 reachable)
Tests:           94 total (94 live, 0 orphaned, 0 dead helpers)
Verified Costs:  code=3503, arch_cost=18925, dead_weight=0 (28 dir PartitionGraphs verified)
Dead Nodes:      none
Shallow Ports:   0
Protected Ports: 0
```
