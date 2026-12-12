# Dependency & Toolchain Upgrade Log

## Summary — 2026-12-11 / 2026-12-12

- **Branch & Worktree Rationalization**: Merged `origin/main` cleanly onto canonical `main` (`d494a69d3`), eliminated all linked worktrees (`git worktree list` = 1 canonical checkout), recorded the strict zero-worktree policy in `AGENTS.md`, salvaged `stash@{1}` regression fixes (`05a402f33`), and synchronized `master` / `origin/master` to `main`.
- **Rust Toolchain**: `nightly-2026-12-10` (`4d56d8a17`) → `nightly-2026-12-11` (`e25a27c33`) → **`nightly-2026-12-12`** (`1.102.0-nightly`, `cb1dc3302d6e598161c726988f4a6257fe5f2a74`, LLVM 23.1.7; components `rustfmt`, `clippy`, `miri`, `rust-src`).
- **Lean 4 & Mathlib4 Pin (`SUITE.lock`)**:
  - **Reference (`leanprover/lean4`)**: `v4.32.0` (`8c9756b28d`) → **`v4.36.0`** (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, tree `0110413ada2cdec045b398b219cf2916dbcb8831`) — latest released Lean 4 tag (`v4.37.0-rc2` is still RC).
  - **Corpus (`leanprover-community/mathlib4`)**: `v4.32.0` (`81a5d257c8`) → **`v4.36.0`** (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, materialized at `/data/ssd/data/mathlib4-v4.36.0`).
- **FrankenSuite (`SUITE.lock`)**:
  - **`asupersync`** (linked): `6a434c402d` → `11484db7e3` → **`48af8f9ca3b7da32841d5606b4847377984ebae4`** (upstream `/dp/asupersync` fixes for reduced-profile `dead_code` gating + 3 `nightly-2026-12-11` warnings + 0-CVE/0-yanked lock refresh, pushed & mirrored to `origin/main` + `origin/master`; dropped unused `"process"` / `"service-protocols"` features from `crates/fln-cli/Cargo.toml`).
  - **`fastmcp_rust`** (linked): `3e9b981fac` → `52839d3088` → **`71f670c0124e69d24e6f033aa3f2d3adc18b02ee`** (0 `Cargo.lock` churn).
  - **Unlinked suite pins refreshed to `origin/main` (2026-12-12)**: `frankensqlite` (`4ef7c17511`), `franken_networkx` (`cf57d7ea37`), `frankensearch` (`5fdeab373a`), `frankentui` (`f39454a0a3`), `franken_markdown` (`a39b7a1cd0`), `frankentorch` (`dc6a5f3d5b`); `atp` retained at `1df65ca1f4`.
- **Crates.io transitive closure (`Cargo.lock`, `ci/CLOSURE_ALLOWLIST.txt`, `vendor/cargo/`)**: **41** vendored crates updated additively (zero deletions under RULE 1); **0 CVEs, 0 yanked** across both root `Cargo.lock` and `tribunal/epoch-lab/Cargo.lock`.
- **Web (`web/package.json`, `web/bun.lock`, `web/src/`)**: **4/4** outdated packages updated (`@fontsource-variable/inter` `5.3.2`, `@fontsource-variable/jetbrains-mono` `5.3.1`, `playwright-core` `1.66.0`, `typescript` `7.0.2`), `bun outdated` clean, and site artifacts/epochs ratcheted to `v4.36.0`.

---

## Detailed Log

### 1. Rust Toolchain Pin (`rust-toolchain.toml`, `SUITE.lock`, `tools/structure-guard`, `contracts/*`)
- **Upgrade**: `nightly-2026-12-10` (`4d56d8a174171b8c8cdb218d8c633e3aa280b647`) → `nightly-2026-12-11` (`e25a27c333ec51e8c440bb867f8f2995dcca69c3`) → **`nightly-2026-12-12`** (`cb1dc3302d6e598161c726988f4a6257fe5f2a74`, `rustc 1.102.0-nightly`, LLVM 23.1.7).
- **Contracts republished**: `contracts/PIN_TARGET_INVENTORY.txt`, `contracts/CONTRACT_HANDOFF.txt`, `contracts/CLI_LAKE_INVENTORY.txt`, `contracts/LSP_WIRE_INVENTORY.txt`.
- **Verification**:
  - `structure-guard --root .`: **PASS — 0 finding(s)** (`fln-kernel` 11,946/12,000 SLOC).
  - `cargo clippy --workspace --all-targets --offline --locked -- -D warnings`: **PASS — 0 warnings** across workspace crates.

### 2. Web (`web/package.json`, `web/bun.lock`, `web/src/{data,home}.ts`)
- `@fontsource-variable/inter`: `5.2.8` → `5.3.1` → `5.3.2`
- `@fontsource-variable/jetbrains-mono`: `5.2.8` → `5.3.1`
- `playwright-core` (devDependency): `1.65.1` → `1.66.0`
- `typescript` (devDependency): `5.9.3` → `7.0.2` (MAJOR — Go-native Project Corsa compiler; `web/tsconfig.json` already compliant)
- Updated `web/src/data.ts` and `web/src/home.ts` to read `v4.36.0` evidence receipts (`stdlib_frontier`, `corpus_thread_matrix`, `pg1_baseline`) and parse `RECOGNIZED_EPOCH_TAGS` in ascending order (`v4.32.0` … `v4.36.0`).

### 3. FrankenSuite Pins & Upstream Fixes (`SUITE.lock`, `/dp/asupersync`, `UPSTREAM_LEDGER.md`)
- **`asupersync`**: `6a434c402d` → `48af8f9ca3b7da32841d5606b4847377984ebae4` (commit `9293938f9`).
  - Fixed reduced-profile `dead_code` gating and 3 `nightly-2026-12-11` compiler warnings upstream in `/dp/asupersync`, refreshed its `Cargo.lock` (0 CVEs, 0 yanked), and re-pinned `SUITE.lock` + `/data/projects/franken_lean-suite/asupersync`.
  - Simplified `crates/fln-cli/Cargo.toml` to `features = ["slim-runtime-profile", "full-runtime"]`.
  - Verified `asupersync_lab_determinism` (3/3 PASS) and 0 warnings across `asupersync` + workspace under `clippy --workspace --all-targets -- -D warnings`.
- **`fastmcp_rust`**: `3e9b981fac` → `52839d3088` → `71f670c0124e69d24e6f033aa3f2d3adc18b02ee` (0 `Cargo.lock` churn).
- **Unlinked `SUITE.lock` pins refreshed**: `frankensqlite` (`4ef7c17511`), `franken_networkx` (`cf57d7ea37`), `frankensearch` (`5fdeab373a`), `frankentui` (`f39454a0a3`), `franken_markdown` (`a39b7a1cd0`), `frankentorch` (`dc6a5f3d5b`).

### 4. Crates.io Vendored Closure (`Cargo.lock`, `ci/CLOSURE_ALLOWLIST.txt`, `vendor/cargo/`)
- Updated **41** crates additively in `Cargo.lock`, `ci/CLOSURE_ALLOWLIST.txt`, and `vendor/cargo/` (commit `b52af9c46`, preserving older `vendor/cargo/` directories per RULE 1).
- `cargo audit` on root `Cargo.lock` and `tribunal/epoch-lab/Cargo.lock`: **0 vulnerabilities, 0 yanked**.

### 5. Lean 4 & Mathlib4 `v4.32.0` → `v4.36.0` Ratchet
- **Commits**: `2f3c4dd39`, `b52af9c46`, `d8a12db5a`, `345345d3d`, and final evidence/web commit.
- **Contracts & extractors**: Regenerated and verified all 12 contracts (`ABI`, `KERNEL`, `OLEAN`, `extern_census`, `EXTERN_ROW_CONTRACT`, `ATTRIBUTE_STATE_CENSUS`, `option_census` [690 options], `CLI_LAKE`, `LSP_WIRE`, `PUBLIC_SURFACE`, grammar/parser tables, `CONTRACT_HANDOFF`, `tribunal/epochs/v4.36.0/`).
- **Lean `v4.36.0` structural & semantic adaptations**:
  - `fln-parse`: Verso `Lean.Doc.Parser.*` AST support (545/545 lib + 35/35 integration tests PASS).
  - `fln` runtime: 1-constructor `class Decidable` (`Decidable.intro` + `Bool.Reflects`) and `v4.36.0` `dite`/`ite` alongside standalone 2-ctor seed; verified `@[csimp]` replacement for `noncomputable` `Bool.{and,or,not}` → `Bool.Internal.{and,or,not}`; updated `Float` (`Init/Data/Float/*`, `Float.ofModel`, `Defn` ops) and `string_bootstrap` (50 `@[extern]` ops / 4,245 rows); regenerated all 30 pinned contract tables.
  - `fln-elab`: 2-universe `noConfusionTypeEnum` / `noConfusionEnum`; `Nat.Internal.Linear.*` and `Int.Internal.Linear.*`.
  - `fln-olean` & `fln-admission` (`345345d3d`): Added `OleanView::dependency_syntax_rebase` and `verify_private_superset_for_views` to compare verified dependency-rebased `DataValue::OfSyntax` handles across `.olean`/`.olean.server`/`.olean.private` chains (fixing `Lean.Server.Rpc.Basic` `Lean.Server.instRpcEncodableProd.match_3`).
- **Real `v4.36.0` Evidence Receipts**:
  - `crates/fln-conformance/evidence/stdlib_frontier/v4.36.0.{json,receipt.json}`: **2,591 / 2,591 modules accepted** (`224,237` declarations, `authority: true`, `policy: release`, 100% dual-checker coverage, `0` failed, `0` inconclusive, `0` blocked) in **291.4s** wall (`1,368.3s` total CPU = `0.75x` Reference `leanchecker`, `7.89 GiB` peak RSS = `0.119x` Reference `leanchecker`'s `66.32 GiB`).
  - `crates/fln-conformance/evidence/corpus_thread_matrix/v4.36.0.jsonl`: **2,591 / 2,591 modules**, `215,480` checked units, **0 diverging**, bit-identical digests observed once in an on-demand run across `{1, 8, 32}` threads (`312.0s` / `91.8s` / `82.7s`; `observed_once_not_an_invariant`, not a per-commit gate).
  - `crates/fln-conformance/evidence/pg1_baseline/v4.36.0.json`: live `v4.36.0` `leanchecker Init Std Lean` (`150.68s` wall, `1,829.67s` CPU, `66.32 GiB` peak RSS) paired with the `v4.36.0` council and K1 thread-matrix receipts.
  - `crates/fln-conformance/evidence/mathlib_corpus/v4.36.0.json`: PASS against materialized Mathlib4 `v4.36.0`.
  - `crates/fln-conformance/evidence/g04_syntax_hygiene/*_v4.36.0.ndjson` and `option_census/probe_v4.36.0.jsonl`.
