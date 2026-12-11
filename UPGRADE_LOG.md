# Dependency & Toolchain Upgrade Log

## Summary — 2026-12-11

- **Rust Toolchain**: `nightly-2026-12-10` (`4d56d8a17`) → **`nightly-2026-12-11`** (`1.102.0-nightly`, `e25a27c333ec51e8c440bb867f8f2995dcca69c3`, LLVM 23.1.7; components `rustfmt`, `clippy`, `miri`, `rust-src`)
- **Web (`web/package.json`)**: **4/4** outdated packages updated, **0** failed, **0** skipped (`bun outdated` clean)
- **FrankenSuite (`SUITE.lock` linked repos)**: **2/2** linked repositories updated (`asupersync`, `fastmcp_rust`) with zero `Cargo.lock` / `ci/CLOSURE_ALLOWLIST.txt` churn
- **Crates.io transitive closure (`Cargo.lock`)**: Governed by D1 `upgrade=suite-lock` in `ci/CLOSURE_ALLOWLIST.txt` and offline-vendored in `vendor/cargo/`; held unchanged (no suite dependency changes and RULE 1 forbids deleting old vendored crate directories without written permission)
- **Lean / Mathlib4 Reference & Corpus Pin (`SUITE.lock`)**: **BLOCKED on RULE 1 written permission** to remove 304 upstream-deleted files in `vendor/lean4-src` when switching `v4.32.0` → `v4.36.0` (and active peer `origin/main` merge in `.git/MERGE_HEAD`)

---

## Detailed Log

### Rust Toolchain Pin (`rust-toolchain.toml`, `SUITE.lock`, `tools/structure-guard`, `contracts/*`)
- **Upgrade**: `nightly-2026-12-10` (`4d56d8a174171b8c8cdb218d8c633e3aa280b647`) → `nightly-2026-12-11` (`e25a27c333ec51e8c440bb867f8f2995dcca69c3`, `rustc 1.102.0-nightly`, LLVM 23.1.7)
- **Files updated**:
  - `rust-toolchain.toml`
  - `SUITE.lock`
  - `tools/structure-guard/tests/closure.rs`, `tools/structure-guard/tests/common/mod.rs`
  - Republished governed contracts bound to `SUITE.lock`: `contracts/PIN_TARGET_INVENTORY.txt`, `contracts/CONTRACT_HANDOFF.txt`, `contracts/CLI_LAKE_INVENTORY.txt`, `contracts/LSP_WIRE_INVENTORY.txt`, `contracts/PUBLIC_SURFACE_CONTRACT.{txt,md}`, `crates/fln-conformance/src/public_surface_generated.rs`
- **Verification**:
  - `structure-guard` built cleanly under `nightly-2026-12-11` (`4.23s`), `--publish-contract-inventory` and `--publish-contract-handoff` both exited 0 (`contract-handoff-root=fnv1a64:9faab3d17cb42907`, `data-grade=verified`).
  - Full-workspace `clippy --all-targets` and `structure-guard --root .` final commit gate are paused on the concurrent peer `origin/main` merge (`.git/MERGE_HEAD`, 15 conflicted Rust files in `fln-parse`/`fln-elab`/`fln`/`fln-cli`/`fln-wasm`).

### Web (`web/package.json`, `web/bun.lock`) — Updated One-by-One

#### `@fontsource-variable/inter`: `5.2.8` → `5.3.1`
- **Status**: Updated
- **Breaking Changes**: None
- **Tests**: `cd web && bun run test` (`tsc && bun src/build.ts && bun src/check.ts`) — PASS (4 pages checked)

#### `@fontsource-variable/jetbrains-mono`: `5.2.8` → `5.3.1`
- **Status**: Updated
- **Breaking Changes**: None
- **Tests**: `cd web && bun run test` — PASS (4 pages checked)

#### `playwright-core` (devDependency): `1.65.1` → `1.66.0`
- **Status**: Updated
- **Breaking Changes**: Audited `web/src/shots.ts` and `web/src/share.ts` (neither uses changed `waitForFunction` or aria snapshot APIs)
- **Tests**: `cd web && bun run test` — PASS (4 pages checked)

#### `typescript` (devDependency): `5.9.3` → `7.0.2` (MAJOR)
- **Status**: Updated
- **Breaking Changes**: TypeScript 7 (Go-native Project Corsa compiler) drops `baseUrl`/`es5`/`node10` and defaults `strict: true` / `types: []`. Verified `web/tsconfig.json` already specifies `"target": "ESNext"`, `"module": "Preserve"`, `"moduleResolution": "bundler"`, `"types": ["bun"]`, `"strict": true`, `"noEmit": true`.
- **Tests**: `cd web && bun run test` (`tsc` 7.0.2 + build + check) — PASS (0 type errors, 4 pages checked); `bun outdated` now empty.

### FrankenSuite Linked Pins (`SUITE.lock` + `scripts/ci/checkout_asupersync.sh`) — Updated One-by-One

#### `asupersync`: `6a434c402d` → `11484db7e3940d9c397d5da16e0094bbaa651030`
- **Status**: Updated & provisioned in `/data/projects/franken_lean-suite/asupersync`
- **Breaking Changes**: None (9 commits; 0 `Cargo.toml` changes, 0 `Cargo.lock` changes)
- **Tests**: `cargo clippy -p fln-rt -p fln-ledger --all-targets --offline --locked -- -D warnings` — PASS; `cargo test -p fln-rt --offline --locked` — PASS (120/120 tests across `abi_contract`, `marrow_surface`, `native_convert`, `native_heap`, `region_engine`, `region_fuzz`); `cargo check -p asupersync` — PASS.

#### `fastmcp_rust`: `3e9b981fac` → `52839d30887b41623c78ca7a28545c8c7a55f28a`
- **Status**: Updated & provisioned in `/data/projects/franken_lean-suite/fastmcp_rust` (latest commit pushed to GitHub `origin/main`)
- **Breaking Changes**: None (only `[profile.test.package.{argon2,blake2}]` added in upstream `Cargo.toml`; 0 dependency / `Cargo.lock` changes)
- **Tests**: `cargo clippy -p fln-mcp -p fln-server --all-targets --offline --locked -- -D warnings` — PASS; `cargo test -p fln-mcp -p fln-server --offline --locked` — PASS (all unit & integration tests); `cargo check -p fastmcp-core -p fastmcp-protocol -p fastmcp-transport -p fastmcp-server` — PASS.

### Pending / Blocked
1. **Git commit of the above 14 files**: Held until the concurrent peer agent finishes resolving `.git/MERGE_HEAD` (`Merge remote-tracking branch 'origin/main'`), after which we will re-verify `structure-guard --root .`, `cargo test -p structure-guard`, and `cargo clippy --workspace --all-targets -- -D warnings` before committing.
2. **Lean `v4.32.0` → `v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, tree `0110413ada2cdec045b398b219cf2916dbcb8831`) and Mathlib4 `v4.32.0` → `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)**:
   - Already pre-verified live: `~/.elan/toolchains/leanprover--lean4---v4.36.0` is installed and `fln check-olean --olean-epoch v4.36.0 Init/Prelude.olean` exits 0 (2,352 declarations checked).
   - Blocked pending explicit written RULE 1 permission to remove **304 upstream-deleted files** in `vendor/lean4-src` (including `src/kernel/equiv_manager.{cpp,h}` and `src/kernel/expr_cache.{cpp,h}`), plus coordination with the concurrent peer merge on `main`.
