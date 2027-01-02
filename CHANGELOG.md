# Changelog

All notable changes to ComplexityGuard (`cx`) are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [1.1.0] - 2027-01-02

### Changed
- **Shared `guard-cli 0.2.0` self-updater:** Migrated `cx update` onto the shared SHA-256 verified self-updater in `guard-cli 0.2.0`, eliminating ~430 lines of duplicated updater code across the Guard suite.
- **Generalized Agent Skill guides (`skills/cx/`):** Documented nested `projects:` + `extra_entry_points:` + `satisfies:` for dynamically-discovered TypeScript/JavaScript directories (clarifying that TS/JS `open_world` only auto-discovers `index.*`), and clarified `test_paths:` (test helper files) vs. `entry_points:` (production roots).

## [1.0.1] - 2027-01-02

### Added
- **Self-hosted ArchGuard (`ax`) compliance:** Adopted strict ArchGuard boundaries (`require_mapped_modules: true`, `forbid_cycles: true`, stratified `tests:` rules) across `analyzer/`, breaking 5 intra-package `mod.rs ↔ child` cycles while keeping both `cx` and `ax --verify-lean` at zero waivers.
- **Harness post-edit hook:** Added `.agents/ax-post-edit.py` alongside `.agents/cx-post-edit.py`.

## [1.0.0] - 2027-01-01

First stable release of ComplexityGuard (`cx`).

### Added
- **Direct release install scripts:** Added POSIX `install.sh` (Linux/macOS) and PowerShell `install.ps1` (Windows) installers that download prebuilt release archives from GitHub Releases and verify `SHA256SUMS.txt` checksums.
- **Strict YAML validation:** `.complexity/{spec,map,policy}.yaml` reject unknown fields (`deny_unknown_fields`) and validate `YYYY-MM-DD` expiry dates on load so typos fail loudly instead of silently.
- **Optional separate test readability caps:** Added `max_test_cognitive` and `max_test_cyclomatic` in `.complexity/policy.yaml` (defaulting to `max_cognitive` / `max_cyclomatic` when omitted).
- **JavaScript & JSX support:** Added first-class extraction for `.js`, `.jsx`, `.mjs`, and `.cjs` files, CommonJS `require()` resolution, JS test stratification (`*.test.js`, `*.spec.jsx`, etc.), and automatic `.min.js` skipping.
- **1-indexed line numbers & CI-native output formats:** Symbols and findings carry exact 1-indexed `line` numbers across all languages; added `cx analyze --format github` (inline PR annotations), `cx analyze --format sarif` (SARIF 2.1.0 for GitHub Code Scanning / IDEs), and `cx diff --markdown` (PR summary tables).
- **CI Lean↔Rust differential conformance:** GitHub CI builds `cx-verify` in the `formal` job and enforces `CX_REQUIRE_LEAN_VERIFY=1 cargo test` plus `cx verify-lean` against the compiled Lean 4 oracle.
- **Dual MIT / Apache-2.0 license, `CHANGELOG.md`, and `cargo-binstall` metadata** in `analyzer/Cargo.toml`.

### Changed
- Consolidated both macOS release targets (`aarch64-apple-darwin` and `x86_64-apple-darwin`) onto a single `macos-latest` runner in `.github/workflows/release.yml` and marked prerelease tags automatically as GitHub Pre-releases.
- Updated `cx update` SemVer comparison to handle prerelease upgrades (`1.0.0-rc.N` → `1.0.0`).
- Polished `README.md` with badges, direct release install scripts, architecture-agnostic `cx triage` burn-down planning, and updated `docs/agent-setup.md` for all 13 MCP tools and 6 languages.

## [0.1.9] - 2026-12-31

### Added
- **`cx update` self-updater:** Checks GitHub Releases, verifies `SHA256SUMS.txt`, atomically swaps the `cx` binary in place, and refreshes installed global skills (`--check`, `--version`, `--force`, `--no-skills`, `--source`).
- Organized CLI formatting and command modules cleanly under `analyzer/src/cli/`.

### Fixed
- Migrated macOS release builds from retired `macos-14` to `macos-latest` across both `darwin-aarch64` and `darwin-x86_64`.
- Guarded `lean_conformance` tests gracefully on Rust-only release runners while enforcing strict failure when `CX_REQUIRE_LEAN_VERIFY=1`.

## [0.1.8] - 2026-12-31

### Added
- **First-class C, C++, HIP, and CUDA support** (`.c`, `.h`, `.cc`, `.cpp`, `.cxx`, `.hh`, `.hpp`, `.hxx`, `.cu`, `.cuh`, `.hip`) via `tree-sitter-c` / `tree-sitter-cpp`.
- CMake (`$<BUILD_INTERFACE:...>`) and `compile_commands.json` include-root discovery, header↔implementation linker pairing, `static inline` header export handling, and GoogleTest / Catch2 test stratification.

## [0.1.7] - 2026-12-31

### Added
- **Lean 4 bottom-up scheduling optimality proofs** (`formal/CodeComplexity/Scheduling.lean`, `formal/Examples/BottomUpOptimality.lean`) and `verifyDirTopology` conformance oracle in `formal/Verifier.lean`.
- **Topological bottom-up burn-down planning in `cx triage`:** Layer-ordered `Domain × Complexity-Class Matrix` and `Bottom-Up Burn-Down Order` (`L0` foundations → `L1+` callers → `test` suites last).
- Updated `cx skills brownfield` with topological bottom-up sequencing and third-party attribution audits.

## [0.1.6] - 2026-12-31

### Added
- **Nested `projects:` scopes** in `.complexity/map.yaml` allowing independent `boundary_mode` (`open_world` / `closed_world`), `entry_points`, `test_paths`, and `satisfies` rollups in monorepos (innermost matching path wins).
- **`cx triage` & `triage_findings` MCP tool** for histograms, config anomaly detection, readability severity buckets, and batching hotspots.
- **Framed LZ4 binary cache** (`.complexity/cache.cx`), AST `test_callers` in `cx trace`, and `.complexityignore` basename pattern support.

## [0.1.5] - 2026-12-30

### Added
- Anonymized brownfield TypeScript case study ([docs/case-study-brownfield-typescript.md](docs/case-study-brownfield-typescript.md)) and README highlights.
- Performance optimizations for large multi-language repositories.

## [0.1.0] - 2026-12-28

### Added
- Initial release of ComplexityGuard (`cx` CLI + `cx mcp` stdio server) with TypeScript, Rust, Python, and Go analysis, Lean 4 + Mathlib formal theory (`formal/CodeComplexity/`), executable Lean verifier (`cx-verify`), `.complexity/{spec,map,policy}.yaml` contract, scheduled deferment bundles (`deferred:`), responsibility cohesion & layout optimization, stratified test analysis, and bundled agent skills (`cx skills`).
