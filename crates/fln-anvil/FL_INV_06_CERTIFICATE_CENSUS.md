# FL-INV-06 certificate-accepting path census — `fln-anvil`

Status: current-tree census of every implemented `fln-anvil` certificate-accepting
or certificate-serializing join (`omega` linear contradiction DAGs, flat
scoped integer branch trees, `norm_num` arithmetic evaluation DAGs, and
`egraph` equality-saturation proof DAGs) and every workspace consumer reachable
from `fln-anvil`.

Evidence classes are mixed and explicitly separated:

- **proof** for type/dependency non-reachability of `fln-kernel` and
  `fln-checker` admission capabilities from `fln-anvil`;
- **bounded_model** for planted version/input/scale/parent/conclusion/context/
  framing mutants, resource/cancellation stops, exhaustive small-system models,
  and `fln` provider-boundary tests;
- **reading** where an interface property has no stronger machine check.

Tracking: open W7 owner `fln-h1k`; census reconciliation and out-of-line
`#[cfg(test)]` consumer-scan repair tracked by `fln-verdict-anvil-census-red-fgyp`.

## Measurement boundary

- Workspace anchor: `2000f9b5a3b923add46617ccc5519da2c6844bfb` (+ marker/test-boundary edits in this commit).
- `crates/fln-anvil/Cargo.toml` SHA-256:
  `8af4c7d388445542384b95cbc68e2be10a14231de8249ad60c0fd5f15f7c0bca`
  (4 dependencies: `fln-bignum`, `fln-core`, `fln-elab`, `fln-env`; zero
  dependencies on `fln-kernel`, `fln-checker`, or `fln-admission`).
- Production Rust sources (654 items/modules across 15 files; 4 test-only files
  under `#![cfg(test)]`):
  - `crates/fln-anvil/src/lib.rs`:
    `03a0e0cfbacdf0e028fb0198db91543929d887ea3f443c12ad08c4ba35c91c2a`
    (module roots + re-exports for all seven §12 subsystems: `dtree`, `egraph`,
    `grind`, `norm_num`, `omega`, `portfolio`, `simp`; zero certificate joins).
  - `crates/fln-anvil/src/dtree.rs`:
    `9d2d9eebb2078adcaea65068d4839b023780961db2db7d9187ca604b748c0d83`
    (first-order `DTree` lookup + canonical `FLNDTREE` V1 SHA-256 compiled CAS
    automaton codec + reusable `CompiledDTree` direct matcher under cumulative
    step budgets; zero proof or admission authority).
  - `crates/fln-anvil/src/simp.rs`:
    `deca7249626da7fcb0641a4f6f3bd0ad98456971b999e72beb196147b1957eb1`
    (native bottom-up `CompiledDTree`-indexed `simp` rewrite core with zero-
    recompile `from_loaded_index` CAS fast path emitting ordinary untrusted
    pure-`Init.Prelude` `Expr` proofs; zero certificate joins or admission
    authority).
  - `crates/fln-anvil/src/grind.rs`:
    `b7413a48a94d5e7a07f21fc5299d833a2a9bba3c9da78467f3401fed59963252`
    (unified §12.6 `GrindEngine` composing `simp` preprocessing, deterministic
    `TheoryHookId`-ordered hooks including `NormNumTheoryHook` and
    `OmegaLinearHook`, and `egraph` congruence closure + e-matching; delegates
    certificate checking to audited rows 1 and 13 and emits ordinary untrusted
    `Expr` proofs only).
  - `crates/fln-anvil/src/portfolio.rs`:
    `c927b8795693a18f942fb9c65a0f50f6a5cb7e9529181420405ff14106fce07c`
    (deterministic §12.7 speculative tactic portfolio racing under
    `FirstSuccess` and `ShortestProof` with FL-INV-01 sequential/parallel report
    parity and panic-safe FL-INV-07 degradation; emits untrusted `Expr` proofs
    only).
  - `crates/fln-anvil/src/egraph.rs`:
    `95afbc796711eb30832c1549f3cd417a08374821d55333ae5d34dfa6d77f6621`
    (deterministic congruence-closure & equality-saturation engine +
    Nieuwenhuis–Oliveras proof-forest `extract_certificate` producer).
  - `crates/fln-anvil/src/egraph/certificate.rs`:
    `9095aa3686e82cd3888d4c4c14e7ef946d92baa87be71233f7811527b21f91ab`
    (`egraph` linear DAG replay checker + canonical V1 `FLNEGRPH` codec).
  - `crates/fln-anvil/src/egraph/proof.rs`:
    `86a699e07b84b9073962fcbb8c3f695ef65b80fe741a06383a2690695e90ce7c`
    (verified `EGraphCertificate` -> pure `Init.Prelude` Lean `Expr` proof-term
    synthesizer using `Eq.refl`/`Eq.symm`/`Eq.trans`/`congrArg`/`congr`;
    emits untrusted `Expr` data only).
  - `crates/fln-anvil/src/norm_num.rs`:
    `605c8c05618fb83740df7c4aea34e66159b8eba379b4386cd90f90aed5cd5857`
    (metered arbitrary-precision `Nat`/`Int`/`Rat`/`Bool`/`Prop` normalizer +
    canonical `Expr` recognizer + `Init.Prelude` proof candidate synthesizer;
    producer only).
  - `crates/fln-anvil/src/norm_num/certificate.rs`:
    `6b15a7c72ee87257b8401291c82b8c0a875afdb4f804a73623d8fe125bc21349`
    (`norm_num` linear DAG replay checker + canonical V1 `FLNNORMN` codec).
  - `crates/fln-anvil/src/omega.rs`:
    `e1a474237df2b1a5f95bd3ecee85ece793c3ee7cb2a48439478f82a059c65d4b`
    (Fourier–Motzkin elimination + `Solver::certificate` producer + `check_witness`
    + `solve`/`solve_with_cancel`/`solve_with_integer_search`/
    `solve_with_integer_search_and_cancel`).
  - `crates/fln-anvil/src/omega/certificate.rs`:
    `80215a9a102ba1acff6fb1e21ec7de00633d05c89d5e7abb055ebfec0a69c89f`
    (linear certificate replay checker + canonical V1 `FLNOMEGA` codec).
  - `crates/fln-anvil/src/omega/branch.rs`:
    `7e82c441ea114c47a2dda72bec4207c6bcf183f0087f5898677319fb75bac72c`
    (iterative integer branch search producing `OmegaBranchCertificate`).
  - `crates/fln-anvil/src/omega/branch/certificate.rs`:
    `4c40cf56715f674d69eea0b13709ac52aca94c8c701c4fde0e7af45d8d33d5ea`
    (scoped flat-tree branch checker + canonical `FLNOMBRN` codec).
  - `crates/fln-anvil/src/omega/branch/rational.rs`:
    `c2e7c2e2f1e865ab0ccf64d9583be75fc81201c38740430f1a588a742c7e1453`
    (exact rational point reconstruction for search; never enters certificates).
- Production workspace consumers (`crates/fln/Cargo.toml` + `crates/fln/src/lib.rs`):
  `Engine::base_source_scope` (`crates/fln/src/lib.rs:1780-1786`) wires
  `fln_anvil::omega::solve` (Faithful/Sound) and
  `fln_anvil::omega::solve_with_integer_search` (Frontier) into
  `fln_elab::arithmetic::ArithmeticProvider`.

Aliased entry points that delegate directly to one implementation join share
that row. The certificate-accepting / certificate-serializing path count in
this boundary is exactly **thirteen**.
Certificate-accepting path cardinality: `13`.

## Census

| # | Boundary ID & entry point | Unknown or drifted version | Failure disposition | Can engine output reach an environment without a kernel-checked artifact? | How established |
|---:|---|---|---|---|---|
| 1 | `omega-linear-certificate-check`: `omega::certificate::check` (public alias `omega::check_certificate`) accepts expected `LinearConstraint` inputs plus an untrusted `OmegaCertificate` and replays exact input binding, positive scales, gcd divisions, and final negative constant contradiction. | `certificate.version != OMEGA_CERTIFICATE_VERSION` returns `Err(CertificateError::UnsupportedVersion(version))` before replaying steps. | Returns `Err(CertificateError)`; metered step/width/row/byte/cancellation stops return `Err(CertificateError::Inconclusive(OmegaInconclusive))` (FL-INV-07). Never mutates an environment or produces an admission token. | **No.** Returns `Checked<Vec<LinearConstraint>>` (derived rows only). `fln-anvil` has no dependency on `fln-kernel`, `fln-checker`, or `fln-admission`; source `omega` tactics build ordinary Lean `Expr` proof terms that must pass Crucible K1 + `fln-checker`. | **TYPE ARGUMENT** over return type and crate dependency graph (`ci/WORKSPACE_GRAPH.txt`). **PLANTED MUTANTS:** `certificate_checker_rejects_wrong_inputs_scales_parents_and_conclusions`, `resource_and_cancellation_stops_preserve_clean_recovery`, and `fln::source_omega::assert_provider_boundary` (`malformed`, `cancelled`, `exhausted`, `expanded_proof`). |
| 2 | `omega-linear-certificate-encode`: `omega::certificate::encode` (public alias `omega::encode_certificate`) serializes an `OmegaCertificate` into canonical V1 `FLNOMEGA` bytes under metered bounds. | `certificate.version != OMEGA_CERTIFICATE_VERSION` returns `Err(CertificateError::UnsupportedVersion(version))`. | Returns `Err(CertificateError)` on unsupported version, width/row/storage overflow, or cancellation; emits no partial authority. | **No.** Produces `Vec<u8>` data only; carries zero proof or admission authority. | **TYPE ARGUMENT** over `Checked<Vec<u8>>`. **BOUNDED MODEL:** `certificate_codec_is_canonical_bounded_and_rejects_corrupt_framing`. |
| 3 | `omega-linear-certificate-decode`: `omega::certificate::decode_after_rows` (aliases `omega::certificate::decode` and `omega::decode_certificate`) decodes bounded V1 `FLNOMEGA` bytes into a structural `OmegaCertificate`. | Non-`FLNOMEGA` magic is `Encoding("certificate magic")`; `version != OMEGA_CERTIFICATE_VERSION` is `Err(CertificateError::UnsupportedVersion(version))`; unknown step tags, noncanonical limbs, negative zero, truncation, and trailing bytes are `CertificateError::Encoding`. | Returns `Err(CertificateError)` (or `Inconclusive` on byte/row/limb/step caps before allocation). Structural decoding never validates arithmetic contradiction; semantic replay requires row 1. | **No.** `OmegaCertificate` is an unsealed plain struct in `fln_elab::arithmetic` accepted by no environment admission API. | **PLANTED MUTANTS:** `certificate_codec_is_canonical_bounded_and_rejects_corrupt_framing` and `certificate_codec_refuses_noncanonical_integers_and_unknown_steps`. **TYPE ARGUMENT** over unsealed data return. |
| 4 | `omega-branch-certificate-check`: `omega::branch::certificate::check` (public alias `omega::check_branch_certificate`) validates root input binding, strict postorder tree ownership (`shape`), scoped `x <= c` / `x >= c + 1` assumptions, and every leaf contradiction via row 1 under one cumulative meter. | `shape` rejects `certificate.version != OMEGA_BRANCH_CERTIFICATE_VERSION` with `Err(CertificateError::UnsupportedVersion(version))`, and row 1 rejects any drifted leaf version. | Returns `Err(CertificateError)` on shape/input/variable/leaf refusal or `Err(CertificateError::Inconclusive(_))` on cumulative meter exhaustion/cancellation. | **No.** Returns `Checked<()>` and touches no `Environment` or admission capability. Frontier source `omega` replays branch trees into Lean `Expr` proof terms checked by K1 + `fln-checker`. | **TYPE ARGUMENT** over `Checked<()>` and dependency closure. **PLANTED MUTANTS:** `branch_checker_rejects_context_substitution_and_malformed_trees`, `branch_resources_and_cancellation_are_cumulative_and_recoverable`, and `fln` integer-search source integration tests (`omega_integer_search.rs`). |
| 5 | `omega-branch-certificate-encode`: `omega::encode_branch_certificate` validates tree shape (`shape`) and writes canonical `FLNOMBRN` bytes with length-delimited V1 leaf certificates via row 2. | Rejects `certificate.version != OMEGA_BRANCH_CERTIFICATE_VERSION` (via `shape`) and drifted leaf versions (via row 2) with `CertificateError::UnsupportedVersion`. | Returns `Err(CertificateError)` on shape/version/resource failure; emits only `Vec<u8>` data. | **No.** Produces raw bytes with no admission route. | **TYPE ARGUMENT** over `Checked<Vec<u8>>`. **BOUNDED MODEL:** `branch_codec_rejects_truncation_unknown_versions_tags_and_lengths`. |
| 6 | `omega-branch-certificate-decode`: `omega::decode_branch_certificate` decodes bounded `FLNOMBRN` bytes, validates cumulative node/leaf row caps before leaf decode (row 3), rejects trailing bytes, and checks strict postorder tree ownership (`shape`). | Non-`FLNOMBRN` magic is `Encoding("branch magic")`; `version != OMEGA_BRANCH_CERTIFICATE_VERSION` (and any drifted leaf version) returns `Err(CertificateError::UnsupportedVersion(version))`; unknown node tags, truncation, and trailing bytes are `CertificateError::Encoding`. | Returns `Err(CertificateError)` without solving or granting authority; leaf arithmetic validity still requires row 4. | **No.** `OmegaBranchCertificate` is an unsealed data struct in `fln_elab::arithmetic` with no environment consumer; source elaboration constructs a Lean proof term checked by K1 + `fln-checker`. | **PLANTED MUTANTS:** `branch_codec_rejects_truncation_unknown_versions_tags_and_lengths` and `branch_resources_and_cancellation_are_cumulative_and_recoverable`. **TYPE ARGUMENT** over return type. |
| 7 | `norm-num-certificate-check`: `norm_num::certificate::check` (public aliases `norm_num::check_certificate`, `norm_num::check_certificate_with_cancel`) replays exact input term binding, strict parent DAG order, canonical rational invariants, and every arithmetic/relation step under a metered budget. | `certificate.version != NORM_NUM_CERTIFICATE_VERSION` returns `Err(NormNumCertificateError::UnsupportedVersion(version))` before replaying steps. | Returns `Err(NormNumCertificateError)`; metered step/limb/node/depth/byte/cancellation stops return `Err(NormNumCertificateError::Inconclusive(NormNumInconclusive))` (FL-INV-07). Never mutates an environment or produces an admission token. | **No.** Returns `Checked<NormNumValue>` data only. `fln-anvil` has no dependency on `fln-kernel`, `fln-checker`, or `fln-admission`; synthesized proof terms cross `fln::Engine::admit_declaration` (Crucible K1 + `fln-checker`). | **TYPE ARGUMENT** over return type and `ci/WORKSPACE_GRAPH.txt`. **PLANTED MUTANTS:** `norm_num_certificate_model_kills_all_tampering_and_framing_mutants`, `adversarial_exponent_bomb_and_cancellation_yield_typed_inconclusive_and_recover`, and `fln::source_norm_num` forged-theorem rejections. |
| 8 | `norm-num-certificate-encode`: `norm_num::certificate::encode` (public alias `norm_num::encode_certificate`) serializes a `NormNumCertificate` into canonical V1 `FLNNORMN` bytes under metered bounds. | `certificate.version != NORM_NUM_CERTIFICATE_VERSION` returns `Err(NormNumCertificateError::UnsupportedVersion(version))`. | Returns `Err(NormNumCertificateError)` on unsupported version, node/depth/limb/storage overflow, or cancellation; emits no partial authority. | **No.** Produces `Vec<u8>` data only; carries zero proof or admission authority. | **TYPE ARGUMENT** over `Checked<Vec<u8>>`. **PLANTED MUTANTS:** `norm_num_certificate_model_kills_all_tampering_and_framing_mutants`. |
| 9 | `norm-num-certificate-decode`: `norm_num::certificate::decode` (public alias `norm_num::decode_certificate`) decodes bounded V1 `FLNNORMN` bytes into a structural `NormNumCertificate`, rejecting noncanonical limbs, negative zero, zero/unreduced rational denominators, unknown tags, truncation, and trailing bytes before semantic replay. | Non-`FLNNORMN` magic is `Encoding("certificate magic")`; `version != NORM_NUM_CERTIFICATE_VERSION` returns `Err(NormNumCertificateError::UnsupportedVersion(version))`. | Returns `Err(NormNumCertificateError)` (or `Inconclusive` on byte/node/depth/limb/step caps before allocation). Structural decoding never validates arithmetic equality; semantic replay requires row 7. | **No.** `NormNumCertificate` is an unsealed plain struct accepted by no environment admission API. | **PLANTED MUTANTS:** `norm_num_certificate_model_kills_all_tampering_and_framing_mutants`. **TYPE ARGUMENT** over return type. |
| 10 | `egraph-certificate-check`: `egraph::certificate::check` (public aliases `egraph::check_certificate`, `egraph::check_certificate_with_cancel`) validates term-DAG acyclicity, exact `(expected_lhs, expected_rhs)` endpoint binding, forward-only step DAG order, rule-pattern instantiations, symmetry, transitivity, congruence, and conclusion equality under a metered budget. | `certificate.version != EGRAPH_CERTIFICATE_VERSION` returns `Err(EGraphCertificateError::UnsupportedVersion(version))` before replaying terms or steps. | Returns `Err(EGraphCertificateError)`; metered step/term/depth/arity/cancellation stops return `Err(EGraphCertificateError::Inconclusive(EGraphInconclusive))` (FL-INV-07). Never mutates an environment or produces an admission token. | **No.** Returns plain `CheckedEquality` summary data only. `fln-anvil` has no dependency on `fln-kernel`, `fln-checker`, or `fln-admission`; synthesized proofs cross `fln::Engine::admit_declaration` (Crucible K1 + `fln-checker`). | **TYPE ARGUMENT** over return type and `ci/WORKSPACE_GRAPH.txt`. **PLANTED MUTANTS:** `certificate_checker_and_codec_kill_all_tampering_and_framing_mutants` and `resource_and_cancellation_stops_yield_typed_inconclusive_and_recover`. |
| 11 | `egraph-certificate-encode`: `egraph::certificate::encode` (public alias `egraph::encode_certificate`) serializes an `EGraphCertificate` into canonical bounded V1 `FLNEGRPH` bytes after validating term acyclicity and step parent bounds. | `certificate.version != EGRAPH_CERTIFICATE_VERSION` returns `Err(EGraphCertificateError::UnsupportedVersion(version))`. | Returns `Err(EGraphCertificateError)` on unsupported version, term cycle, invalid step parent/term ref, byte/term/step/arity overflow, or cancellation; emits raw `Vec<u8>` data only. | **No.** Produces `Vec<u8>` data only; carries zero proof or admission authority. | **TYPE ARGUMENT** over `Result<Vec<u8>, EGraphCertificateError>`. **PLANTED MUTANTS:** `certificate_checker_and_codec_kill_all_tampering_and_framing_mutants`. |
| 12 | `egraph-certificate-decode`: `egraph::certificate::decode` (public alias `egraph::decode_certificate`) decodes bounded V1 `FLNEGRPH` bytes into a structural `EGraphCertificate`, rejecting bad magic, drifted versions, term cycles, forward parent refs, unknown step tags, truncation, and trailing bytes before allocation/replay. | Non-`FLNEGRPH` magic is `Encoding("certificate magic")`; `version != EGRAPH_CERTIFICATE_VERSION` returns `Err(EGraphCertificateError::UnsupportedVersion(version))`. | Returns `Err(EGraphCertificateError)` (or `Inconclusive` on byte/term/step/arity/string/cancellation caps before allocation). Structural decoding never validates equational soundness; semantic replay requires row 10. | **No.** `EGraphCertificate` is an unsealed plain struct accepted by no environment admission API. | **PLANTED MUTANTS:** `certificate_checker_and_codec_kill_all_tampering_and_framing_mutants` and `resource_and_cancellation_stops_yield_typed_inconclusive_and_recover`. |
| 13 | `egraph-certificate-proof-synthesize`: `egraph::proof::synthesize_proof` replays an untrusted `EGraphCertificate` via `replay_internal` (enforcing row 10 invariants), validates closed symbol signatures and argument/endpoint types, and lowers every step into pure `Init.Prelude` Lean `Expr` proof terms (`Eq.refl`, `Eq.symm`, `Eq.trans`, `congrArg`, `congr`). | `replay_internal` rejects `certificate.version != EGRAPH_CERTIFICATE_VERSION` with `Err(EGraphProofError::Certificate(EGraphCertificateError::UnsupportedVersion(version)))` before lifting any term. | Returns `Err(EGraphProofError)` on certificate error, missing/open signature, type/arity mismatch, missing rule `proof_head`, or resource/cancellation stop. Never mutates an environment or produces an admission token. | **No.** Returns plain `SynthesizedEGraphProof` containing ordinary untrusted `fln_core::expr::Expr` terms that must pass Crucible K1 and `fln-checker` (`crates/fln/tests/source_egraph.rs`). | **TYPE ARGUMENT** over return type and `ci/WORKSPACE_GRAPH.txt`. **PLANTED MUTANTS:** `proof_synthesis_rejects_missing_rule_proof_and_open_signatures` and `fln::source_egraph` live K1+`fln-checker` forged-claim rejections. |

## Adjacent producers and workspace consumer path

- `omega::solve`, `solve_with_cancel`, `solve_with_integer_search`, and
  `solve_with_integer_search_and_cancel` (backed by private `Solver::run`,
  `Solver::certificate`, and `omega::branch::solve`) are certificate/witness
  *producers* over `&[LinearConstraint]`, not certificate-accepting inputs.
  `omega::check_witness` checks a `Sat` assignment (`Attempt<bool>`) and grants
  no contradiction or admission authority.
- Although `crates/fln-anvil/Cargo.toml` declares `fln-env` for future §12.1
  rewrite-index transparency queries, `crates/fln-anvil/src/**` contains zero
  imports or references to `fln_env`, `fln_kernel`, `fln_checker`, or
  `fln_admission`.
- Across the entire workspace, the sole production consumer is `fln`
  (`crates/fln/Cargo.toml` + `crates/fln/src/lib.rs:1780-1786`), which passes
  `fln_anvil::omega::solve` (Faithful/Sound) or
  `fln_anvil::omega::solve_with_integer_search` (Frontier) into
  `fln_elab::arithmetic::ArithmeticProvider`. Inside `fln-elab`, the `omega`
  tactic replays the returned certificate to synthesize an ordinary Lean `Expr`
  proof term, and `Engine::admit_declaration` still checks every resulting
  declaration through Crucible K1 (`fln_kernel::check::plan_add_decl`) and the
  independent checker (`fln-checker`). As verified in
  `crates/fln/tests/source_omega.rs` (`assert_provider_boundary`), a malformed
  certificate is rejected as `"native arithmetic returned an invalid
  certificate"`, cancellation and resource exhaustion propagate as typed
  `Inconclusive` outcomes without `try` masking them, and no declaration enters
  the environment unchecked.

## Claim boundary

Established:

- all 13 implemented `fln-anvil` certificate checker/codec/synthesis boundaries
  reject unknown versions with `UnsupportedVersion` and separate
  resource/cancellation stops (`Inconclusive`) from malformed certificates;
- `fln-anvil` cannot directly mutate an `Environment` or forge a checked
  declaration capability;
- workspace consumers (`fln` -> `ArithmeticProvider`, `source_norm_num`,
  `source_egraph`, `source_simp_native`, and `source_grind_portfolio`) turn
  `omega`, `norm_num`, `egraph`, `simp`, `grind`, and `portfolio` outputs into
  ordinary Lean proof terms that still cross K1 + `fln-checker`;
- `crates/fln-verdict/tests/input_validation.rs` binds `fln-anvil`'s exact
  13 boundaries, 13 wrapper aliases, 18 extra source paths, 654 production Rust
  items, 4 manifest dependencies, and 2 workspace consumer files (including
  files with early out-of-line `#[cfg(test)] mod ...;` declarations).

Not established:

- universal complexity dominance of certificate replay over proof search across
  all arbitrary-precision inputs;
- source-level `fln-elab` user-tactic dispatch wiring for `simp`/`egraph`/`grind`
  and corpus-scale mathlib tactic fidelity benchmarks.

## Upgrade triggers

Re-run and update this census whenever:

1. `crates/fln-anvil` adds or removes a production file, item, dependency, or
   certificate-handling function;
2. any new workspace crate or `src/` module imports `fln-anvil`; or
3. `OMEGA_CERTIFICATE_VERSION`, `OMEGA_BRANCH_CERTIFICATE_VERSION`,
   `NORM_NUM_CERTIFICATE_VERSION`, or `EGRAPH_CERTIFICATE_VERSION` changes.
