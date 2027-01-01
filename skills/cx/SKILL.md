---
name: cx
description: Analyze, trace, and gate unnecessary code complexity using ComplexityGuard (cx CLI and MCP server). Use when bootstrapping or maintaining .complexity/{spec,map,policy}.yaml, adopting ComplexityGuard on a brownfield codebase, querying which requirements a symbol or file serves, diagnosing dead code, retired feature flags, pass-through wrappers or re-export barrels, dependency cycles, mixed-responsibility files/folders/requirements, or running complexity policy checks in TypeScript/JavaScript, Rust, Python, Go, or C/C++ repositories.
---

# ComplexityGuard (`cx`)

ComplexityGuard ties a codebase's symbol and dependency graph to an explicit spec of active requirements, catching **unnecessary complexity** while protecting hard domain logic and useful abstraction boundaries. **Correctness is out of scope** — `.complexity/map.yaml` declares *why* code exists, not proof it is bug-free.

## Load Version-Matched Guides from `cx`

Detailed guides ship inside the `cx` binary so they always match your installed version. Load only the guide(s) relevant to your task:

```bash
cx skills              # list all bundled guides
cx skills overview     # mental model, all 13 MCP tools & CLI commands, day-to-day workflow
cx skills specs        # .complexity/{spec,map,policy}.yaml schema, domain naming, packs, delegation
cx skills findings     # exact decision trees & fix recipes for every finding kind
cx skills brownfield   # step-by-step procedure for adopting cx and burning down legacy debt
cx skills --all        # print every guide at once
```

- **Setting up `cx` or clearing a brownfield backlog?** Run `cx skills brownfield` and `cx skills specs` first.
- **Fixing `cx analyze` findings?** Run `cx skills findings`.
- **Day-to-day feature work in a configured repo?** Run `cx skills overview`.

## Non-Negotiable Rules (Always Apply)

1. **Always run `cx` from the repo root:** Never run `cx analyze <subdir>` inside an already-configured repo — use `cx analyze . --focus <bundle>` or `cx query --target <subdir>/**`. Never delete `.complexity/` or `.complexity/cache.cx`.
2. **Use `cx` for all graph, caller, and complexity lookups:** Use `cx triage` (histograms, bottom-up Domain × Class Matrix & Burn-Down Order, config anomalies, batching hotspots), `cx query --target` / `--req`, `cx trace` (production requirements + exact AST test callers), `cx explain-cohesion`, and `cx explain-boundary`. Do not fall back to `rg` to trace symbols or test callers.
3. **Never swarm and always brief subagents:** Work sequentially (or max 1–2 disjoint leaf workers, never 4–8 concurrent edit/test agents). Subagents do NOT inherit skill context — every delegated prompt MUST include the Subagent Brief from `cx skills brownfield`.
4. **Never game structural checks:** No `/tmp/` AST-shredding scripts, no inheritance-chain class splits, no pass-through re-export barrels, no dummy child requirements, and no silently narrowing the gate to a tiny package.
5. **Never silently waive debt:** Permanent `accepted:` waivers (`cx policy waive`) and cap changes require explicit user approval. Never bypass `--check`.
