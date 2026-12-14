# T2 Ratchet Baseline Epoch Migration Report

- Old baseline: schema=`fln.t2-differential-ledger/1` pin_tag=`v4.32.0` pin_commit=`legacy-v1-unspecified` normalizer=`fln.t2-decl-normalizer/1`
- New baseline: schema=`fln.t2-differential-ledger/2` pin_tag=`v4.36.0` pin_commit=`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` normalizer=`fln.t2-decl-normalizer/1` population_digest=`1dd61fd7a93d423a1f3a3dc78baef092ed6518c55bbff0c5d4154eb9d2f7dcf9`
- Controls: binder_mutation=PASS, trivia=PASS, olean_corruption_recovery=PASS, crash_resume=PASS, pin_exe=/home/ubuntu/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean (resolved=/home/ubuntu/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean, digest=cf5bc5e7d9e89e08), native_exe_digest=a51ff0034022f392

## Reference Verdict Changes (0)

None.

## Native Acceptance Regressions (0)

None.

## Lost Primary T2 Identity (30)

- `crates/fln-cli/tests/fixtures/ordinary_lean_probe/a12_inductive_tree.lean` (ordinary_probe): `identical` -> `diff` | diff: `pin_only_primary: Tree.ctorIdx._impl` | explanation: Lean v4.36.0 (Lean/Meta/Constructions/CtorIdx.lean) newly emits unsafe Tree.ctorIdx._impl for multi-constructor inductives; FrankenLean does not emit ._impl yet (franken_lean-z8j.1.12).
- `crates/fln-cli/tests/fixtures/source_ladder/inductive_equation_compiler.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: Tree.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Tree.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_constructor_equalities.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: Chain.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Chain.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_constructor_tactics.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: At.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe At.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_dependent_vector_pipeline.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: Vec.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Vec.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_empty_elimination.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: NeverValue.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe NeverValue.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_equations.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: Sequence.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Sequence.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_expression_elimination.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: ComputedFlag.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe ComputedFlag.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_function_child_runtime.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: Branching.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Branching.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_impossible_patterns.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: Choice.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Choice.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_indexed_function_children.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: Tree.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Tree.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_indexed_recursion.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: Vec.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Vec.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_indexed_smart_unfolding.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: Trace.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Trace.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_indexed_vectors.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: Vec.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Vec.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_induction.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: Tree.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Tree.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_mutual_data.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: Forest.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Forest.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_mutual_groups.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: Forest.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Forest.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_parameterized_recursion.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: Sequence.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Sequence.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_pattern_matrices.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: Maybe.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Maybe.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_recursion.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: Tree.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Tree.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_recursive_data.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: Chain.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Chain.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_scopes.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: Collections.Sequence.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Collections.Sequence.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_section_inductives.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: Chain.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Chain.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_staged_callbacks.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: Vec.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Vec.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_structural_selection.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: Vec.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Vec.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `examples/native_variants.lean` (source_ladder): `identical` -> `diff` | diff: `pin_only_primary: Response.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Response.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `vendor/lean4-src/tests/elab/1389.lean` (upstream_elab): `identical` -> `diff` | diff: `pin_only_primary: Bit.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Bit.ctorIdx._impl for multi-constructor inductives (affecting both primary and full T2); tracked under franken_lean-z8j.1.12.
- `vendor/lean4-src/tests/elab/def11.lean` (upstream_elab): `identical` -> `diff` | diff: `pin_only_primary: Formula.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Formula.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `vendor/lean4-src/tests/elab/def14.lean` (upstream_elab): `identical` -> `diff` | diff: `pin_only_primary: Formula.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Formula.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.
- `vendor/lean4-src/tests/elab/mutualWithNamespaceMacro.lean` (upstream_elab): `identical` -> `diff` | diff: `pin_only_primary: Boo.Tree.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Boo.Tree.ctorIdx._impl for multi-constructor inductives; tracked under franken_lean-z8j.1.12.

## Lost Full T2 Identity (3)

- `crates/fln-conformance/tests/fixtures/t2_local_imports/Lib.lean` (local_imports): `identical` -> `diff` | diff: `native_only_aux(inductive_construction): NatBox.toCtorIdx` | explanation: Lean v4.36.0 removed the deprecated NatBox.toCtorIdx alias (replaced by ctorIdx); FrankenLean still emits toCtorIdx for v4.32 compatibility (franken_lean-z8j.1.12).
- `vendor/lean4-src/tests/elab/1389.lean` (upstream_elab): `identical` -> `diff` | diff: `pin_only_primary: Bit.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Bit.ctorIdx._impl for multi-constructor inductives (affecting both primary and full T2); tracked under franken_lean-z8j.1.12.
- `vendor/lean4-src/tests/elab/univPolyEnum.lean` (upstream_elab): `identical` -> `diff` | diff: `native_only_aux(inductive_construction): T.toCtorIdx` | explanation: Lean v4.36.0 removed the deprecated T.toCtorIdx alias (replaced by ctorIdx); FrankenLean still emits toCtorIdx for v4.32 compatibility (franken_lean-z8j.1.12).

## T3 Body Changes (Tracked Separately from T2) (4)

- `crates/fln-conformance/tests/fixtures/t2_local_imports/Lib.lean` (local_imports): `identical` -> `diff` | diff: `native_only_aux(inductive_construction): NatBox.toCtorIdx` | explanation: Lean v4.36.0 removed the deprecated NatBox.toCtorIdx alias (replaced by ctorIdx); FrankenLean still emits toCtorIdx for v4.32 compatibility (franken_lean-z8j.1.12).
- `examples/native_decisions.lean` (source_ladder): `identical` -> `diff`
- `vendor/lean4-src/tests/elab/1389.lean` (upstream_elab): `identical` -> `diff` | diff: `pin_only_primary: Bit.ctorIdx._impl` | explanation: Lean v4.36.0 newly emits unsafe Bit.ctorIdx._impl for multi-constructor inductives (affecting both primary and full T2); tracked under franken_lean-z8j.1.12.
- `vendor/lean4-src/tests/elab/univPolyEnum.lean` (upstream_elab): `identical` -> `diff` | diff: `native_only_aux(inductive_construction): T.toCtorIdx` | explanation: Lean v4.36.0 removed the deprecated T.toCtorIdx alias (replaced by ctorIdx); FrankenLean still emits toCtorIdx for v4.32 compatibility (franken_lean-z8j.1.12).

## Improvements

- Gained acceptance: 0
- Gained primary T2: 4
- Gained full T2: 0
- Added files: 0
