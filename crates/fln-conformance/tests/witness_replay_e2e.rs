//! Cross-crate no-mock E2E verification of K1 Hindsight conversion-witness
//! emission -> canonical `FLNWIT01` wire bytes -> independent `fln-checker`
//! linear witness replay & unconditional fallback (beads
//! `fln-rc1218-bridge-program-gtxv.7` and `fln-rc1218-bridge-program-gtxv.8`).

#![forbid(unsafe_code)]

use fln_checker::defeq::{DefEqBudget, DefEqOutcome};
use fln_checker::environment::{
    ConstantDeclaration, ConstantEntry, ConstantEnvironment, ConstantSafety, DefinitionBody,
    DefinitionSafety as CheckerDefSafety, EnvironmentBudget, EnvironmentOutcome,
    ReducibilityHint as CheckerHint,
};
use fln_checker::whnf::WhnfContext;
use fln_checker::wire::{DecodeBudget, DecodeOutcome, WireName, decode_expr, decode_name};
use fln_checker::witness::{WitnessFallbackReason, verify_conversion_witness_with_fallback};
use fln_core::arena::{ConversionStep, WitnessBudget};
use fln_core::expr::{Expr, Literal, NatLit};
use fln_core::name::Name;
use fln_core::outcome::Outcome;
use fln_env::constants::{
    ConstantInfo, ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints,
};
use fln_env::environment::Environment;
use fln_hash::canon::Canonical;
use fln_kernel::verdict::{Budget, Verdict};

fn checker_name(dotted: &str) -> WireName {
    let name = Name::from_components(dotted.split('.'));
    match decode_name(&name.to_canonical_bytes(), DecodeBudget::unlimited()) {
        DecodeOutcome::Complete(Ok(name)) => name,
        other => panic!("independent checker name decode failed: {other:?}"),
    }
}

fn to_wire_expr(expr: &Expr) -> fln_checker::wire::WireExpr {
    let bytes = expr.to_canonical_bytes();
    match decode_expr(&bytes, DecodeBudget::unlimited()) {
        DecodeOutcome::Complete(Ok(w)) => w,
        other => panic!("independent checker decode failed: {other:?}"),
    }
}

#[test]
fn k1_emitted_conversion_witness_verifies_linearly_in_independent_checker_and_survives_mutation() {
    let nat = Expr::const_(Name::from_components(["Nat"]), vec![]);
    let nat42 = Expr::lit(Literal::Nat(NatLit::from_u64(42)));
    let name_a = Name::from_components(["WitnessDemo", "a"]);
    let name_b = Name::from_components(["WitnessDemo", "b"]);
    let name_c = Name::from_components(["WitnessDemo", "c"]);

    // K1 environment: c := 42 (h=1), b := c (h=2), a := b (h=3).
    let mut k1_env = Environment::new();
    for (name, val, h) in [
        (&name_c, nat42.clone(), 1u32),
        (&name_b, Expr::const_(name_c.clone(), vec![]), 2u32),
        (&name_a, Expr::const_(name_b.clone(), vec![]), 3u32),
    ] {
        k1_env = k1_env
            .add_decl(ConstantInfo::Defn(DefinitionVal {
                base: ConstantVal {
                    name: name.clone(),
                    level_params: vec![],
                    type_: nat.clone(),
                },
                value: val,
                hints: ReducibilityHints::Regular(h),
                safety: DefinitionSafety::Safe,
                all: vec![name.clone()],
            }))
            .expect("add_decl");
    }

    let lhs = Expr::const_(name_a.clone(), vec![]);
    let rhs = nat42.clone();

    // 1. Run K1 with Hindsight witness emission!
    let (k1_outcome, witness_log) = fln_kernel::check_def_eq_with_witness(
        &k1_env,
        &[],
        "WitnessDemo.a_eq_42",
        &lhs,
        &rhs,
        Budget::for_stack_bytes(2 * 1024 * 1024),
        WitnessBudget::default(),
    );
    assert!(
        matches!(k1_outcome, Outcome::Complete(Verdict::Accepted { .. })),
        "K1 must accept WitnessDemo.a == 42, got {k1_outcome:?}"
    );
    assert!(!witness_log.truncated);
    assert_eq!(
        witness_log.steps.len(),
        3,
        "K1 should record exact 3 delta unfolds (a -> b -> c -> 42), got {:?}",
        witness_log.steps
    );
    assert!(matches!(
        &witness_log.steps[0],
        ConversionStep::Delta { constant, .. } if constant == "WitnessDemo.a"
    ));

    let witness_bytes = witness_log.encode_bytes();

    // 2. Build independent fln-checker ConstantEnvironment and WireExprs.
    let entries = vec![
        ConstantEntry::new(
            checker_name("WitnessDemo.c"),
            ConstantDeclaration::definition(
                vec![],
                to_wire_expr(&nat),
                ConstantSafety::Safe,
                DefinitionBody::new(
                    to_wire_expr(&nat42),
                    CheckerHint::Regular(1),
                    CheckerDefSafety::Safe,
                    vec![checker_name("WitnessDemo.c")],
                ),
            ),
        ),
        ConstantEntry::new(
            checker_name("WitnessDemo.b"),
            ConstantDeclaration::definition(
                vec![],
                to_wire_expr(&nat),
                ConstantSafety::Safe,
                DefinitionBody::new(
                    to_wire_expr(&Expr::const_(name_c.clone(), vec![])),
                    CheckerHint::Regular(2),
                    CheckerDefSafety::Safe,
                    vec![checker_name("WitnessDemo.b")],
                ),
            ),
        ),
        ConstantEntry::new(
            checker_name("WitnessDemo.a"),
            ConstantDeclaration::definition(
                vec![],
                to_wire_expr(&nat),
                ConstantSafety::Safe,
                DefinitionBody::new(
                    to_wire_expr(&Expr::const_(name_b.clone(), vec![])),
                    CheckerHint::Regular(3),
                    CheckerDefSafety::Safe,
                    vec![checker_name("WitnessDemo.a")],
                ),
            ),
        ),
    ];
    let EnvironmentOutcome::Complete {
        environment: checker_env,
        ..
    } = ConstantEnvironment::build(entries, EnvironmentBudget::unlimited())
    else {
        panic!("expected checker ConstantEnvironment");
    };
    let ctx = WhnfContext::new(vec![], vec![], checker_env);
    let w_lhs = to_wire_expr(&lhs);
    let w_rhs = to_wire_expr(&rhs);
    let w_bad = to_wire_expr(&Expr::lit(Literal::Nat(NatLit::from_u64(999))));

    // 3. Linear witness replay in fln-checker succeeds with ZERO fallbacks!
    let rep = verify_conversion_witness_with_fallback(
        &w_lhs,
        &w_rhs,
        Some(&witness_bytes),
        &ctx,
        DefEqBudget::unlimited(),
        || false,
    );
    assert!(
        rep.verified_by_witness,
        "K1-emitted witness must verify linearly in fln-checker, got {rep:?}"
    );
    assert_eq!(rep.steps_replayed, 3);
    assert_eq!(rep.fallback_count, 0);
    assert!(matches!(rep.outcome, DefEqOutcome::Equal(_)));

    // Run K1 again with too little room for the last step or even the header.
    // Exhausting the optional trace budget must leave the verdict intact.
    for max_bytes in [witness_bytes.len() - 1, 0] {
        let (outcome, log) = fln_kernel::check_def_eq_with_witness(
            &k1_env,
            &[],
            "WitnessDemo.a_eq_42",
            &lhs,
            &rhs,
            Budget::for_stack_bytes(2 * 1024 * 1024),
            WitnessBudget {
                max_bytes,
                ..WitnessBudget::default()
            },
        );
        assert!(matches!(
            outcome,
            Outcome::Complete(Verdict::Accepted { .. })
        ));
        assert!(log.truncated);
        let bytes = log.encode_bytes();
        assert!(bytes.len() <= max_bytes);
        let replay = verify_conversion_witness_with_fallback(
            &w_lhs,
            &w_rhs,
            Some(&bytes),
            &ctx,
            DefEqBudget::unlimited(),
            || false,
        );
        assert!(!replay.verified_by_witness);
        assert_eq!(replay.fallback_count, 1);
        assert!(matches!(replay.outcome, DefEqOutcome::Equal(_)));
        if max_bytes > 0 {
            assert_eq!(
                replay.fallback_reason,
                Some(WitnessFallbackReason::WitnessTruncatedByProducer)
            );
        }
    }

    // 4. Adversarial mutation of K1's witness bytes forces fallback (count == 1)
    //    yet preserves exact verdict (Equal on valid pair, NotEqual on invalid pair)!
    let mut corrupted = witness_bytes.clone();
    corrupted[12] ^= 0xFF;
    let rep_ok_fallback = verify_conversion_witness_with_fallback(
        &w_lhs,
        &w_rhs,
        Some(&corrupted),
        &ctx,
        DefEqBudget::unlimited(),
        || false,
    );
    assert!(!rep_ok_fallback.verified_by_witness);
    assert_eq!(rep_ok_fallback.fallback_count, 1);
    assert!(matches!(rep_ok_fallback.outcome, DefEqOutcome::Equal(_)));

    let rep_bad_reject = verify_conversion_witness_with_fallback(
        &w_lhs,
        &w_bad,
        Some(&witness_bytes),
        &ctx,
        DefEqBudget::unlimited(),
        || false,
    );
    assert!(!rep_bad_reject.verified_by_witness);
    assert_eq!(rep_bad_reject.fallback_count, 1);
    assert!(matches!(
        rep_bad_reject.outcome,
        DefEqOutcome::NotEqual { .. }
    ));
}

#[test]
fn shared_arc_environment_parallel_declaration_dag_is_deterministic_across_1_8_32_threads() {
    use std::collections::{BTreeMap, BTreeSet};
    use std::sync::Arc;

    // Build a 24-declaration layered intra-module DAG (3 topological waves of 8 independent
    // definitions each) stored inside ONE shared immutable `Arc<Environment>` and ONE shared
    // immutable `Arc<WhnfContext>` — zero cloning of the environment per worker thread.
    let nat = Expr::const_(Name::from_components(["Nat"]), vec![]);
    let mut k1_env = Environment::new();
    let mut checker_entries = Vec::new();
    let mut decl_deps: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut expected_vals: BTreeMap<String, u64> = BTreeMap::new();

    for wave in 0u32..3 {
        for lane in 0u32..8 {
            let sym = format!("ParDag.w{wave}_l{lane}");
            let name = Name::from_components(["ParDag", &format!("w{wave}_l{lane}")]);
            let val_num = u64::from(lane + 100);
            let (body, deps) = if wave == 0 {
                (
                    Expr::lit(Literal::Nat(NatLit::from_u64(val_num))),
                    Vec::new(),
                )
            } else {
                let parent_sym = format!("ParDag.w{}_l{lane}", wave - 1);
                let parent_name =
                    Name::from_components(["ParDag", &format!("w{}_l{lane}", wave - 1)]);
                (Expr::const_(parent_name, vec![]), vec![parent_sym])
            };
            k1_env = k1_env
                .add_decl(ConstantInfo::Defn(DefinitionVal {
                    base: ConstantVal {
                        name: name.clone(),
                        level_params: vec![],
                        type_: nat.clone(),
                    },
                    value: body.clone(),
                    hints: ReducibilityHints::Regular(wave + 1),
                    safety: DefinitionSafety::Safe,
                    all: vec![name.clone()],
                }))
                .expect("add_decl");
            checker_entries.push(ConstantEntry::new(
                checker_name(&sym),
                ConstantDeclaration::definition(
                    vec![],
                    to_wire_expr(&nat),
                    ConstantSafety::Safe,
                    DefinitionBody::new(
                        to_wire_expr(&body),
                        CheckerHint::Regular(wave + 1),
                        CheckerDefSafety::Safe,
                        vec![checker_name(&sym)],
                    ),
                ),
            ));
            decl_deps.insert(sym.clone(), deps);
            expected_vals.insert(sym, val_num);
        }
    }

    // Deterministic Kahn topological wave scheduler.
    let mut indegree: BTreeMap<String, usize> = BTreeMap::new();
    let mut children: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (node, deps) in &decl_deps {
        indegree.insert(node.clone(), deps.len());
        for d in deps {
            children.entry(d.clone()).or_default().insert(node.clone());
        }
    }
    let mut waves: Vec<Vec<String>> = Vec::new();
    let mut frontier: BTreeSet<String> = indegree
        .iter()
        .filter(|&(_, &deg)| deg == 0)
        .map(|(k, _)| k.clone())
        .collect();
    while !frontier.is_empty() {
        let wave: Vec<String> = frontier.iter().cloned().collect();
        let mut next_frontier = BTreeSet::new();
        for node in &wave {
            if let Some(kids) = children.get(node) {
                for kid in kids {
                    if let Some(deg) = indegree.get_mut(kid) {
                        *deg -= 1;
                        if *deg == 0 {
                            next_frontier.insert(kid.clone());
                        }
                    }
                }
            }
        }
        waves.push(wave);
        frontier = next_frontier;
    }
    assert_eq!(waves.len(), 3);
    assert!(waves.iter().all(|w| w.len() == 8));

    let shared_k1 = Arc::new(k1_env);
    let EnvironmentOutcome::Complete {
        environment: shared_checker_env,
        ..
    } = ConstantEnvironment::build(checker_entries, EnvironmentBudget::unlimited())
    else {
        panic!("expected checker ConstantEnvironment");
    };

    let run_with_threads = |thread_count: usize| -> BTreeMap<String, (Vec<u8>, usize, u64)> {
        let mut results: BTreeMap<String, (Vec<u8>, usize, u64)> = BTreeMap::new();
        for wave in &waves {
            let chunk_size = wave.len().div_ceil(thread_count).max(1);
            let mut handles = Vec::new();
            for chunk in wave.chunks(chunk_size) {
                let items: Vec<(String, u64)> = chunk
                    .iter()
                    .map(|s| (s.clone(), expected_vals[s]))
                    .collect();
                let env_ref = Arc::clone(&shared_k1);
                let checker_env_ref = shared_checker_env.clone();
                handles.push(std::thread::spawn(move || {
                    let ctx_local = WhnfContext::new(vec![], vec![], checker_env_ref);
                    let mut local = Vec::with_capacity(items.len());
                    for (sym, expected) in items {
                        let parts: Vec<&str> = sym.split('.').collect();
                        let lhs = Expr::const_(Name::from_components(parts), vec![]);
                        let rhs = Expr::lit(Literal::Nat(NatLit::from_u64(expected)));
                        let (outcome, log) = fln_kernel::check_def_eq_with_witness(
                            &env_ref,
                            &[],
                            &sym,
                            &lhs,
                            &rhs,
                            Budget::for_stack_bytes(2 * 1024 * 1024),
                            WitnessBudget::default(),
                        );
                        assert!(matches!(
                            outcome,
                            Outcome::Complete(Verdict::Accepted { .. })
                        ));
                        let bytes = log.encode_bytes();
                        let rep = verify_conversion_witness_with_fallback(
                            &to_wire_expr(&lhs),
                            &to_wire_expr(&rhs),
                            Some(&bytes),
                            &ctx_local,
                            DefEqBudget::unlimited(),
                            || false,
                        );
                        assert!(rep.verified_by_witness);
                        assert_eq!(rep.fallback_count, 0);
                        assert!(matches!(rep.outcome, DefEqOutcome::Equal(_)));
                        local.push((sym, (bytes, rep.steps_replayed, rep.fallback_count)));
                    }
                    local
                }));
            }
            for handle in handles {
                for (sym, rec) in handle.join().expect("worker thread must not panic") {
                    results.insert(sym, rec);
                }
            }
        }
        results
    };

    let r1 = run_with_threads(1);
    let r8 = run_with_threads(8);
    let r32 = run_with_threads(32);
    assert_eq!(r1.len(), 24);
    assert_eq!(
        r1, r8,
        "FL-INV-01 violation: 8 threads diverged from 1 thread"
    );
    assert_eq!(
        r1, r32,
        "FL-INV-01 violation: 32 threads diverged from 1 thread"
    );
}

#[test]
fn verify_witness_replay_e2e_python_harness_passes() {
    use std::process::Command;

    let manifest_dir = fln_conformance::checked_manifest_dir!();
    let repo_root = manifest_dir
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root above crates/fln-conformance");
    let script = repo_root.join("scripts/tribunal/verify_witness_replay_e2e.py");
    let out = Command::new("python3")
        .arg("-I")
        .arg("-S")
        .arg(&script)
        .current_dir(repo_root)
        .output()
        .expect("spawn verify_witness_replay_e2e.py");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "verify_witness_replay_e2e.py failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let lines: Vec<&str> = stdout.lines().filter(|l| !l.trim().is_empty()).collect();
    assert!(lines.len() >= 4, "expected >= 4 NDJSON rows, got {stdout}");
    for line in &lines {
        assert!(
            line.contains("\"schema\":\"fln.witness-replay-e2e/1\"")
                && line.contains("\"passed\":true"),
            "unexpected NDJSON row: {line}"
        );
    }
}

#[test]
fn same_invocation_witness_replay_vs_blind_def_eq_ab_telemetry() {
    use std::time::Instant;

    const DEPTH: usize = 64;
    const TRIALS: usize = 9;

    let nat = Expr::const_(Name::from_components(["Nat"]), vec![]);
    let target_lit = Expr::lit(Literal::Nat(NatLit::from_u64(42_4242)));
    let mut k1_env = Environment::new();
    let mut checker_entries = Vec::with_capacity(DEPTH);
    let mut prev_name: Option<Name> = None;
    let mut chain_names = Vec::with_capacity(DEPTH);

    for depth in 0..DEPTH {
        let sym = format!("AbChain.d{depth}");
        let name = Name::from_components(["AbChain", &format!("d{depth}")]);
        let val = match &prev_name {
            None => target_lit.clone(),
            Some(prev) => Expr::const_(prev.clone(), vec![]),
        };
        let height = (depth as u32) + 1;
        k1_env = k1_env
            .add_decl(ConstantInfo::Defn(DefinitionVal {
                base: ConstantVal {
                    name: name.clone(),
                    level_params: vec![],
                    type_: nat.clone(),
                },
                value: val.clone(),
                hints: ReducibilityHints::Regular(height),
                safety: DefinitionSafety::Safe,
                all: vec![name.clone()],
            }))
            .expect("k1 add_decl");
        checker_entries.push(ConstantEntry::new(
            checker_name(&sym),
            ConstantDeclaration::definition(
                vec![],
                to_wire_expr(&nat),
                ConstantSafety::Safe,
                DefinitionBody::new(
                    to_wire_expr(&val),
                    CheckerHint::Regular(height),
                    CheckerDefSafety::Safe,
                    vec![checker_name(&sym)],
                ),
            ),
        ));
        prev_name = Some(name);
        chain_names.push(sym);
    }
    let EnvironmentOutcome::Complete {
        environment: checker_env,
        ..
    } = ConstantEnvironment::build(checker_entries, EnvironmentBudget::unlimited())
    else {
        panic!("expected checker ConstantEnvironment");
    };

    // Generate real K1 Hindsight witnesses for every node in the chain.
    let rhs_expr = target_lit.clone();
    let rhs_wire = to_wire_expr(&rhs_expr);
    let mut cases: Vec<(fln_checker::wire::WireExpr, Vec<u8>)> = Vec::with_capacity(DEPTH);
    for (depth, sym) in chain_names.iter().enumerate() {
        let lhs_expr = Expr::const_(
            Name::from_components(["AbChain", &format!("d{depth}")]),
            vec![],
        );
        let (outcome, log) = fln_kernel::check_def_eq_with_witness(
            &k1_env,
            &[],
            sym,
            &lhs_expr,
            &rhs_expr,
            Budget::for_stack_bytes(2 * 1024 * 1024),
            WitnessBudget::default(),
        );
        assert!(
            matches!(outcome, Outcome::Complete(Verdict::Accepted { .. })),
            "K1 must accept {sym} == 424242"
        );
        cases.push((to_wire_expr(&lhs_expr), log.encode_bytes()));
    }

    let mut blind_ns = Vec::with_capacity(TRIALS);
    let mut replay_ns = Vec::with_capacity(TRIALS);
    let mut total_replayed_steps = 0usize;
    let mut total_fallbacks = 0u64;

    // Interleaved A/B pairs in the SAME invocation to cancel drift (RULE 0.5).
    for trial in 0..TRIALS {
        let run_blind = || {
            let ctx = WhnfContext::new(vec![], vec![], checker_env.clone());
            let t0 = Instant::now();
            for (lhs, _) in &cases {
                let outcome =
                    fln_checker::defeq::def_eq(lhs, &rhs_wire, &ctx, DefEqBudget::unlimited());
                assert!(matches!(outcome, DefEqOutcome::Equal(_)));
            }
            t0.elapsed().as_nanos()
        };
        let mut run_replay = || {
            let ctx = WhnfContext::new(vec![], vec![], checker_env.clone());
            let t0 = Instant::now();
            for (lhs, witness) in &cases {
                let rep = verify_conversion_witness_with_fallback(
                    lhs,
                    &rhs_wire,
                    Some(witness),
                    &ctx,
                    DefEqBudget::unlimited(),
                    || false,
                );
                assert!(matches!(rep.outcome, DefEqOutcome::Equal(_)));
                assert!(rep.verified_by_witness);
                total_replayed_steps += rep.steps_replayed;
                total_fallbacks += rep.fallback_count;
            }
            t0.elapsed().as_nanos()
        };
        if trial % 2 == 0 {
            blind_ns.push(run_blind());
            replay_ns.push(run_replay());
        } else {
            replay_ns.push(run_replay());
            blind_ns.push(run_blind());
        }
    }

    blind_ns.sort_unstable();
    replay_ns.sort_unstable();
    let median_blind = blind_ns[TRIALS / 2];
    let median_replay = replay_ns[TRIALS / 2];
    assert_eq!(
        total_fallbacks, 0,
        "valid K1 witnesses must never fall back"
    );
    assert!(total_replayed_steps > 0, "must replay non-zero steps");
    println!(
        "{{\"schema\":\"fln.witness-replay-ab/1\",\"depth\":{DEPTH},\"trials\":{TRIALS},\"median_blind_ns\":{median_blind},\"median_replay_ns\":{median_replay},\"total_replayed_steps\":{total_replayed_steps},\"total_fallbacks\":{total_fallbacks}}}"
    );
}
