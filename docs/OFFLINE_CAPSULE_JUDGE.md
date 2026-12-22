# Offline Proof-Capsule Consumer Contract (`fln-wasm`)

Status: **Qualified for `fln.offline-capsule-judgment/1`** (FrankenOS §26.9 / issue #7)

## Scope and Non-Claims (Separate from Full Lean Toolchain)

This document specifies the bounded **offline proof-capsule consumer** implemented in `crates/fln-wasm` and exposed as:

1. **Native library entry point**: `fln_wasm::consumer::{judge_flnpack_capsule, judge_olean_parts, judge_flnpack_capsule_with_cancel, judge_olean_parts_with_cancel}`
2. **Offline Wasm / native CLI entry point**: `fln-wasm-judge --qualify` (compiles for both native targets and `wasm32-wasip1` with `#![forbid(unsafe_code)]`, zero filesystem, zero network, and zero fallback compiler dependencies)

Production dependencies are strictly bounded to `fln-core`, `fln-hash`, and `fln-checker`.

**Explicit No-Claim Boundary:**
- This consumer qualifies **only** bounded offline checking of sealed `.flnpack` proof capsules and standalone `.olean` artifact chains over the kernel language accepted by `fln-checker` at the pinned Lean epoch.
- It makes **no claim** about Lean source parsing, elaboration, tactics, macros, Lake builds, IR/VM execution, FFI/ABI compatibility, or full Lean toolchain coverage.
- It never invokes an external Lean compiler, never reads from the filesystem or network during judgment, and never trusts producer labels, cached verdicts, or unverified roots.

## Supported Input Versions

Every judgment embeds its exact supported version manifest:

| Surface | Schema / Format | Supported Version |
|---|---|---|
| Outer cartridge archive | `fln.canon.cartridge-archive` | `1` |
| Cartridge manifest | `fln.canon.cartridge-manifest` | `1` |
| Semantic replay profile | `fln.capsule.olean-replay` | `1` |
| Lean `.olean` binary framing | `.olean` header byte 5 | `2`, `3` |
| Pinned Lean epoch / tag | `v4.36.0` (`epoch = 4036000`) | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Verification mode / profile | `Mode::Sound` / `ReproducibilityProfile::Standard` | Exact match required |

Inputs carrying any other archive version, manifest version, semantic profile version, `.olean` version, toolchain epoch/tag/commit, mode/profile, or legacy integrity-only cartridge without a semantic profile yield `JudgmentStatus::Unsupported` (exit code `2`, `gate_satisfied: false`).

## Verdict Taxonomy and Gate Semantics (FL-INV-07)

| Status | Exit Code | `gate_satisfied` | `authoritative` | Meaning |
|---|---:|---|---|---|
| `accept` | `0` | `true` | `true` | Format, integrity, dependency closure, recomputed roots, kernel checking, axiom allowlist, safety policy, and required statement identities all passed within budget. |
| `reject` | `1` | `false` | `true` | Authoritative refusal: tampered artifact/checksum, dependency digest/companion mismatch, claimed root mismatch, broken/cyclic import closure, kernel rejection (proof, declaration, universe constraint), disallowed axiom, disallowed `unsafe`/`partial`, or statement-identity mismatch. |
| `unsupported` | `2` | `false` | `false` | Unsupported archive/manifest/profile/`.olean` version, toolchain pin mismatch, mode/profile mismatch, legacy integrity-only archive, or checker support deferral. |
| `inconclusive` | `3` | `false` | `false` | Non-authoritative resource stop (`time`, `memory`, `reduction`, `steps`, `declarations`) or internal fault. **Never** satisfies a gate and is never promoted to `accept` or `reject`. |

## Cryptographic Bindings

Every `fln.offline-capsule-judgment/1` report binds the verdict to both artifact and statement identity:

- **Artifact identity (`artifact`)**:
  - `artifact_digest`: BLAKE3 under `Domain::ArtifactProduct` over canonical framing of `(input_format, part lengths, exact bytes)`.
  - `archive_digest`: BLAKE3 under `Domain::Receipt` over exact `.flnpack` bytes (matches `fln::capsule::SemanticCapsuleReport::archive_digest`).
  - `manifest_root`, `receipt_object_id`, `declared_base_root`, `declared_result_root`.
  - `recomputed_base_root`, `recomputed_result_root`: independently recomputed from `fln-checker`'s own decoded declarations (`Domain::ExprNode` -> `Domain::DeclContent` -> `Domain::LogicalRoot`) and verified against claimed roots when `require_verified_roots` is enabled (the default).
  - `dependency_closure_digest`: BLAKE3 under `Domain::ArtifactClosure` over sorted module import/object-digest/root bindings and sorted statement bindings.
- **Statement identity (`statements[]`)**:
  - `statement_digest`: BLAKE3 under `Domain::DeclContent` (`fln.statement-identity/1`) over `(name, kind, safety, level_params, type_merkle_root)` — binds the statement independently of proof body changes or producer labels.
  - `reading_digest`: `fln-checker` full reading digest (binds statement, proof body, and metadata).
  - `decl_content_digest`: exact `Domain::DeclContent` digest matching `fln-env`.
  - `effective_axioms`: sorted transitive axiom dependencies of that declaration.
- **Verdict binding (`verdict_binding_digest`)**:
  - BLAKE3 under `Domain::Receipt` binding `(schema, status, gate_satisfied, policy_digest, artifact bindings, effective_axioms, statement bindings, structured rejection/unsupported/budget-exhausted classification)`.

## Policy and Work Limits

- **Permitted axioms (`AxiomPolicy`)**: defaults to `AxiomPolicy::pure()` (empty allowlist, `allow_unsafe = false`, `allow_partial = false`). `AxiomPolicy::standard_lean()` permits `{propext, Quot.sound, Classical.choice}` and still rejects `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, custom axioms, `unsafe`, and `partial`.
- **Work limits (`ConsumerBudget`)**:
  - `max_declarations` (`--max-declarations`)
  - `max_payload_bytes` (`--max-payload-bytes`)
  - `max_memory_bytes` (`--max-memory-bytes`) — enforces cumulative memory accounting across raw input buffer, assembled archive objects, decoded declaration ASTs, environment storage, `.olean` object budget, and checker materialization arenas
  - `max_steps` (`--max-steps`) — bounds planning, repeat checks, inference, and defeq comparison steps
  - `max_reductions` (`--max-reductions`) — bounds WHNF reductions, defeq normalizations, and Nat/String reductions
  - `max_time_ms` (`--max-time-ms`) — monotonic wall-clock deadline enforced across decode, module/declaration loops, and checker cancellation polls (when unset, no clock calls are issued)

## Replay Commands

```sh
# 1. Build offline Wasm judge (512 MiB linear memory cap)
CARGO_TARGET_WASM32_WASIP1_RUSTFLAGS="-C link-arg=--max-memory=536870912" \
  cargo build --release --locked --target wasm32-wasip1 -p fln-wasm --bin fln-wasm-judge

# 2. Run native library + CLI qualification suite
cargo test --release --locked -p fln-wasm

# 3. Run cross-substrate Wasm parity + upstream Lean v4.36.0 differential suite
FLN_WASM_JUDGE_WASM=target/wasm32-wasip1/release/fln-wasm-judge.wasm \
  cargo test --release --locked -p fln-wasm -- --ignored
```
