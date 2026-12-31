---
name: cx
description: Analyze, trace, and gate unnecessary code complexity using ComplexityGuard (cx CLI and MCP server). Use when bootstrapping or maintaining .complexity/{spec,map,policy}.yaml, adopting ComplexityGuard on a brownfield codebase, querying which requirements a symbol or file serves, diagnosing dead code, retired feature flags, pass-through wrappers or re-export barrels, dependency cycles, mixed-responsibility files/folders/requirements, or running complexity policy checks in TypeScript, Rust, Python, or Go repositories.
---

# ComplexityGuard (`cx`)

ComplexityGuard ties a codebase's symbol and dependency graph to an explicit spec of active requirements, catching **unnecessary complexity** while protecting hard domain logic and useful abstraction boundaries. **Correctness is out of scope** — `.complexity/map.yaml` declares *why* code exists, not proof it is bug-free.

## Load Version-Matched Guides from `cx`

Detailed guides ship inside the `cx` binary so they always match your installed version. Load only the guide(s) relevant to your task:

```bash
cx skills              # list all bundled guides
cx skills overview     # mental model, all 10 MCP tools & CLI commands, day-to-day workflow
cx skills specs        # .complexity/{spec,map,policy}.yaml schema, domain naming, packs, delegation
cx skills findings     # how to diagnose & fix every finding kind (with explain-boundary / explain-cohesion)
cx skills brownfield   # step-by-step playbook for adopting cx and clearing debt on existing repos
cx skills --all        # print every guide at once
```

- **Adopting `cx` on an existing repo or clearing a large debt backlog?** Run `cx skills brownfield` and `cx skills specs` first.
- **Fixing specific `cx analyze` findings?** Run `cx skills findings` (and `cx explain-cohesion <target>` / `cx explain-boundary <node_id>` to inspect details directly).
- **Day-to-day feature work in a repo that already has `.complexity/`?** Run `cx skills overview`.

## Hard Rules (Always Apply)

1. **Bootstrap before refactoring:** If `.complexity/spec.yaml` is missing, bootstrap `.complexity/{spec,map,policy}.yaml` first and add `.complexity/cache.cx` to `.gitignore` — never delete `.complexity/` or run `cx` purely as a spec-free linter.
2. **Never game structural checks:** Do not write `/tmp/` AST-shredding scripts, split classes via inheritance chains, manufacture pass-through re-export barrels, or add dummy child requirements.
3. **Never silently waive debt:** Only call `policy_waive` or `policy_ratchet` with explicit user approval, and never bypass `--check` or raise caps silently.
4. **Use built-in diagnostics:** Use `cx explain-cohesion <target>` to inspect full cluster memberships and `cx explain-boundary <node_id>` for port/wrapper verdicts — never guess from truncated summaries.
