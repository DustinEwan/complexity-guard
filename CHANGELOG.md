# Changelog

All notable changes to ComplexityGuard (`cx`) are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [1.0.0-rc.3] - 2027-01-01

### Fixed
- Consolidated both macOS release targets (`aarch64-apple-darwin` and `x86_64-apple-darwin`) onto a single `macos-latest` CI runner in `.github/workflows/release.yml` to avoid concurrent GitHub hosted macOS runner queue timeouts.

## [1.0.0-rc.2] - 2027-01-01

### Added
- **Direct release install scripts:** Added POSIX `install.sh` (Linux/macOS) and PowerShell `install.ps1` (Windows) installers that download prebuilt archives from GitHub Releases and verify `SHA256SUMS.txt` checksums.

### Changed
- Updated `README.md` to lead with `install.sh` / `install.ps1` and moved `cx triage` burn-down planning into **Managing Adoption & Deferment** with an architecture-agnostic example.
- Synced `docs/agent-setup.md` to reflect all 13 MCP tools and JS/JSX + C/C++/HIP/CUDA file extensions.

## [1.0.0-rc.1] - 2027-01-01

### Added
- **Strict YAML validation:** `.complexity/{spec,map,policy}.yaml` now reject unknown fields (`deny_unknown_fields`) and validate `YYYY-MM-DD` expiry dates on load so typos fail loudly instead of silently.
- **Optional separate test readability caps:** Added `max_test_cognitive` and `max_test_cyclomatic` in `.complexity/policy.yaml` (defaulting to `max_cognitive` / `max_cyclomatic` when omitted).
- **JavaScript & JSX support:** Added first-class extraction for `.js`, `.jsx`, `.mjs`, and `.cjs` files, CommonJS `require()` resolution, JS test stratification (`*.test.js`, `*.spec.jsx`, etc.), and automatic `.min.js` skipping.
- **1-indexed line numbers & CI-native output formats:** Symbols and findings now carry exact 1-indexed `line` numbers across all languages; added `cx analyze --format github` (inline PR annotations), `cx analyze --format sarif` (SARIF 2.1.0 for GitHub Code Scanning / IDEs), and `cx diff --markdown` (PR summary tables).
- **CI Lean↔Rust differential conformance:** GitHub CI now builds `cx-verify` in the `formal` job and enforces `CX_REQUIRE_LEAN_VERIFY=1 cargo test` plus `cx verify-lean` against the compiled Lean 4 oracle.
- **Dual MIT / Apache-2.0 license, `CHANGELOG.md`, and `cargo-binstall` metadata** in `analyzer/Cargo.toml`.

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
