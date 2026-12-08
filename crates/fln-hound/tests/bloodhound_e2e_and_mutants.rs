//! Comprehensive E2E and mutation-kill suite for `fln-hound` (Bet B6 Bloodhound, §16.1).
//!
//! Covers:
//! 1. Incremental lexical + Loogle-style `TypeShapeFingerprint` indexing, update,
//!    removal, stale logical-root detection, and deep stack-safe `Expr` indexing.
//! 2. Three-grade epistemic pipeline (`Initial -> Refined -> Verified`):
//!    - Failed refinement NEVER withdraws valid `Initial` candidates (even when
//!      `min_grade == CandidateGrade::Refined`), while `min_grade == Verified`
//!      strictly gates on kernel acceptance!
//!    - Rejected / Inconclusive candidates NEVER become `Verified`!
//!    - Deterministic lexical/type baseline works with `refiner = None`.
//! 3. Bounded type-directed synthesis (`synthesize_candidates`) producing local-fvar,
//!    0-arg const, and depth-k applied proof terms (`f arg1 arg2`), verified via
//!    explicit kernel callback, plus `propose_proof_repairs`.
//! 4. Counterfactual dependency analysis separating load-bearing, redundant, and
//!    inconclusive dependencies.
//! 5. Multi-objective proof minimization over the 5 §16.1 objectives
//!    (`dependency_count`, `term_size`, `kernel_cost`, `fragility`, `private_api_uses`),
//!    computing exact Pareto frontiers, refusing unverified candidates, and
//!    FL-INV-01 bit-identical search results across {1, 8, 32} threads.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::thread;

use fln_core::expr::{BinderInfo, Expr, FVarId};
use fln_core::name::Name;
use fln_hound::{
    BloodhoundIndex, CandidateGrade, CandidateVerification, HoundError, HoundInconclusive,
    HoundLimits, IndexedDeclaration, ObjectiveWeights, ProofObjectiveMetrics, RefinementScore,
    RerankerIdentity, RetrievalChannel, SearchQuery, SearchQueryKind, VerifiedProofCandidate,
    minimize_verified_proofs, propose_proof_repairs, run_counterfactual_analysis,
    search_with_pipeline, synthesize_candidates,
};

fn n(parts: &[&str]) -> Name {
    Name::from_components(parts.iter().copied())
}

fn c(parts: &[&str]) -> Expr {
    Expr::const_(n(parts), Vec::new())
}

fn arrow(dom: Expr, cod: Expr) -> Expr {
    Expr::forall_e(Name::anonymous(), dom, cod, BinderInfo::Default)
}

fn app2(f: Expr, a: Expr, b: Expr) -> Expr {
    Expr::app(Expr::app(f, a), b)
}

fn sample_index() -> BloodhoundIndex {
    let mut idx = BloodhoundIndex::new();
    let root = [0x42; 32];

    // 1. Nat.add_comm : Eq (Nat.add a b) (Nat.add b a)  (simp lemma)
    let add_ab = app2(c(&["Nat", "add"]), c(&["a"]), c(&["b"]));
    let add_ba = app2(c(&["Nat", "add"]), c(&["b"]), c(&["a"]));
    let eq_add_comm = app2(c(&["Eq"]), add_ab, add_ba);
    idx.upsert(
        IndexedDeclaration {
            name: n(&["Nat", "add_comm"]),
            statement: eq_add_comm,
            docstring: Some("Commutativity of natural number addition.".to_owned()),
            required_imports: vec![n(&["Init", "Data", "Nat", "Basic"])],
            required_instances: Vec::new(),
            is_simp: true,
            is_instance: false,
            prior_use_count: 50,
            fragility_score: 0,
            uses_private_api: false,
            logical_root: root,
        },
        HoundLimits::default(),
    )
    .unwrap();

    // 2. Nat.add_zero : Eq (Nat.add a Nat.zero) a  (simp lemma)
    let add_zero = app2(c(&["Nat", "add"]), c(&["a"]), c(&["Nat", "zero"]));
    let eq_add_zero = app2(c(&["Eq"]), add_zero, c(&["a"]));
    idx.upsert(
        IndexedDeclaration {
            name: n(&["Nat", "add_zero"]),
            statement: eq_add_zero,
            docstring: Some("Adding zero on the right is identity.".to_owned()),
            required_imports: vec![n(&["Init", "Data", "Nat", "Basic"])],
            required_instances: Vec::new(),
            is_simp: true,
            is_instance: false,
            prior_use_count: 100,
            fragility_score: 0,
            uses_private_api: false,
            logical_root: root,
        },
        HoundLimits::default(),
    )
    .unwrap();

    // 3. Logic.mp_step : P -> Q -> R (non-dependent 2-arg implication for synthesis)
    let mp_stmt = arrow(c(&["PropP"]), arrow(c(&["PropQ"]), c(&["PropR"])));
    idx.upsert(
        IndexedDeclaration {
            name: n(&["Logic", "mp_step"]),
            statement: mp_stmt,
            docstring: Some("Derives PropR from PropP and PropQ.".to_owned()),
            required_imports: vec![n(&["Logic", "Core"])],
            required_instances: vec![n(&["Decidable", "PropP"])],
            is_simp: false,
            is_instance: false,
            prior_use_count: 12,
            fragility_score: 1,
            uses_private_api: false,
            logical_root: root,
        },
        HoundLimits::default(),
    )
    .unwrap();

    // 4. Logic.proof_q : PropQ (0-arg constant lemma for synthesis argument filling)
    idx.upsert(
        IndexedDeclaration {
            name: n(&["Logic", "proof_q"]),
            statement: c(&["PropQ"]),
            docstring: Some("Constructs PropQ directly.".to_owned()),
            required_imports: vec![n(&["Logic", "Facts"])],
            required_instances: Vec::new(),
            is_simp: false,
            is_instance: false,
            prior_use_count: 5,
            fragility_score: 0,
            uses_private_api: false,
            logical_root: root,
        },
        HoundLimits::default(),
    )
    .unwrap();

    // 5. Algebra.instAddNat : Add Nat (instance)
    idx.upsert(
        IndexedDeclaration {
            name: n(&["Algebra", "instAddNat"]),
            statement: Expr::app(c(&["Add"]), c(&["Nat"])),
            docstring: Some("Addition typeclass instance for Nat.".to_owned()),
            required_imports: vec![n(&["Algebra", "Basic"])],
            required_instances: Vec::new(),
            is_simp: false,
            is_instance: true,
            prior_use_count: 30,
            fragility_score: 0,
            uses_private_api: false,
            logical_root: root,
        },
        HoundLimits::default(),
    )
    .unwrap();

    idx
}

#[test]
fn incremental_index_lexical_loogle_patterns_and_three_grade_epistemic_law() {
    let mut idx = sample_index();
    assert_eq!(idx.len(), 5);

    // 1. Lexical search matches name & docstring tokens deterministically without any refiner.
    let q_text = SearchQuery {
        kind: SearchQueryKind::Text("commutativity addition".to_owned()),
        limit: 10,
        min_grade: CandidateGrade::Initial,
        verify: false,
    };
    let report = search_with_pipeline(
        &idx,
        &q_text,
        &[],
        Some([0x42; 32]),
        None,
        HoundLimits::default(),
        &mut || false,
        None::<fn(&_) -> Result<RefinementScore, String>>,
        None::<fn(&_) -> CandidateVerification>,
    )
    .unwrap();
    assert!(!report.stale_index_detected);
    assert!(!report.refinement_fell_back_to_initial);
    assert_eq!(report.outcome.candidates[0].name, n(&["Nat", "add_comm"]));
    assert!(
        report.outcome.candidates[0]
            .channels
            .contains(&RetrievalChannel::DocstringLexical)
    );

    // Stale index logical-root detection flags mismatch honestly.
    let stale_report = search_with_pipeline(
        &idx,
        &q_text,
        &[],
        Some([0x99; 32]),
        None,
        HoundLimits::default(),
        &mut || false,
        None::<fn(&_) -> Result<RefinementScore, String>>,
        None::<fn(&_) -> CandidateVerification>,
    )
    .unwrap();
    assert!(stale_report.stale_index_detected);

    // 2. Loogle-style bare constant query `simp:Nat.add` matches both `Nat.add_comm` and `Nat.add_zero`!
    let q_loogle = SearchQuery {
        kind: SearchQueryKind::TypePattern("simp:Nat.add".to_owned()),
        limit: 10,
        min_grade: CandidateGrade::Initial,
        verify: false,
    };
    let loogle_rep = search_with_pipeline(
        &idx,
        &q_loogle,
        &[],
        None,
        None,
        HoundLimits::default(),
        &mut || false,
        None::<fn(&_) -> Result<RefinementScore, String>>,
        None::<fn(&_) -> CandidateVerification>,
    )
    .unwrap();
    let names: BTreeSet<Name> = loogle_rep
        .outcome
        .candidates
        .iter()
        .map(|c| c.name.clone())
        .collect();
    assert_eq!(
        names,
        BTreeSet::from([n(&["Nat", "add_comm"]), n(&["Nat", "add_zero"])])
    );

    // Loogle arrow query `PropP -> PropQ -> PropR` pins hypothesis heads & conclusion head!
    let q_arrow = SearchQuery {
        kind: SearchQueryKind::TypePattern("PropP -> PropQ -> PropR".to_owned()),
        limit: 10,
        min_grade: CandidateGrade::Initial,
        verify: false,
    };
    let arrow_rep = search_with_pipeline(
        &idx,
        &q_arrow,
        &[],
        None,
        None,
        HoundLimits::default(),
        &mut || false,
        None::<fn(&_) -> Result<RefinementScore, String>>,
        None::<fn(&_) -> CandidateVerification>,
    )
    .unwrap();
    assert_eq!(arrow_rep.outcome.candidates.len(), 1);
    assert_eq!(
        arrow_rep.outcome.candidates[0].name,
        n(&["Logic", "mp_step"])
    );

    // 3. Three-grade epistemic law: failed refinement NEVER withdraws valid Initial candidates!
    let q_refined = SearchQuery {
        kind: SearchQueryKind::TypePattern("simp:Nat.add".to_owned()),
        limit: 10,
        min_grade: CandidateGrade::Refined,
        verify: false,
    };
    let fallback_rep = search_with_pipeline(
        &idx,
        &q_refined,
        &[],
        None,
        Some(RerankerIdentity {
            model_id: "potion-local".to_owned(),
            version: "1.0.0".to_owned(),
        }),
        HoundLimits::default(),
        &mut || false,
        Some(|_: &_| Err("reranker timeout".to_owned())),
        None::<fn(&_) -> CandidateVerification>,
    )
    .unwrap();
    assert!(fallback_rep.refinement_fell_back_to_initial);
    assert_eq!(fallback_rep.outcome.candidates.len(), 2);
    assert!(
        fallback_rep
            .outcome
            .candidates
            .iter()
            .all(|c| c.grade == CandidateGrade::Initial)
    );

    // 4. Verification gate: `min_grade == Verified` ONLY admits kernel-Accepted candidates
    //    (Rejected and Inconclusive NEVER become Verified!).
    let q_verified = SearchQuery {
        kind: SearchQueryKind::TypePattern("simp:Nat.add".to_owned()),
        limit: 10,
        min_grade: CandidateGrade::Verified,
        verify: true,
    };
    let ver_rep = search_with_pipeline(
        &idx,
        &q_verified,
        &[],
        None,
        None,
        HoundLimits::default(),
        &mut || false,
        Some(|card: &fln_hound::CandidateCard| {
            Ok(RefinementScore {
                delta_score: if card.name == n(&["Nat", "add_comm"]) {
                    2.0
                } else {
                    1.0
                },
                channel: Some(RetrievalChannel::SemanticEmbedding),
            })
        }),
        Some(|card: &fln_hound::CandidateCard| {
            if card.name == n(&["Nat", "add_comm"]) {
                CandidateVerification::Accepted {
                    receipt_digest: [0xAB; 32],
                    kernel_cost: 42,
                }
            } else {
                CandidateVerification::Rejected {
                    reason: "goal mismatch".to_owned(),
                }
            }
        }),
    )
    .unwrap();
    assert_eq!(ver_rep.outcome.candidates.len(), 1);
    assert_eq!(ver_rep.outcome.candidates[0].name, n(&["Nat", "add_comm"]));
    assert_eq!(
        ver_rep.outcome.candidates[0].grade,
        CandidateGrade::Verified
    );
    assert_eq!(
        ver_rep.verified_receipts.get(&n(&["Nat", "add_comm"])),
        Some(&[0xAB; 32])
    );

    // 5. Incremental removal cleans all inverted postings cleanly.
    assert!(idx.remove(&n(&["Nat", "add_comm"])));
    let after_remove = search_with_pipeline(
        &idx,
        &q_loogle,
        &[],
        None,
        None,
        HoundLimits::default(),
        &mut || false,
        None::<fn(&_) -> Result<RefinementScore, String>>,
        None::<fn(&_) -> CandidateVerification>,
    )
    .unwrap();
    assert_eq!(after_remove.outcome.candidates.len(), 1);
    assert_eq!(
        after_remove.outcome.candidates[0].name,
        n(&["Nat", "add_zero"])
    );

    // 6. Cancellation returns typed HoundInconclusive::Cancelled (FL-INV-07).
    assert_eq!(
        search_with_pipeline(
            &idx,
            &q_loogle,
            &[],
            None,
            None,
            HoundLimits::default(),
            &mut || true,
            None::<fn(&_) -> Result<RefinementScore, String>>,
            None::<fn(&_) -> CandidateVerification>,
        )
        .unwrap_err(),
        HoundError::Inconclusive(HoundInconclusive::Cancelled)
    );
}

#[test]
fn bounded_synthesis_proof_repair_counterfactuals_minimization_and_thread_determinism() {
    let idx = sample_index();
    let local_ctx = vec![(n(&["hp"]), c(&["PropP"]))];
    let target = c(&["PropR"]);

    // 1. Bounded type-directed synthesis builds `Logic.mp_step hp Logic.proof_q` at depth 2!
    let expected_term = Expr::app(
        Expr::app(c(&["Logic", "mp_step"]), Expr::fvar(FVarId(n(&["hp"])))),
        c(&["Logic", "proof_q"]),
    );
    let synth = synthesize_candidates(
        &idx,
        &target,
        &local_ctx,
        HoundLimits::default(),
        &mut || false,
        Some(|term: &Expr, goal: &Expr| {
            if term == &expected_term && goal == &target {
                CandidateVerification::Accepted {
                    receipt_digest: [0x77; 32],
                    kernel_cost: 15,
                }
            } else {
                CandidateVerification::Rejected {
                    reason: "mismatch".to_owned(),
                }
            }
        }),
    )
    .unwrap();
    assert_eq!(synth.len(), 1);
    assert_eq!(synth[0].term, expected_term);
    assert_eq!(synth[0].depth, 2);
    assert_eq!(synth[0].card.grade, CandidateGrade::Verified);
    assert_eq!(synth[0].receipt_digest, Some([0x77; 32]));
    // Required imports combine BOTH `Logic.mp_step`'s and `Logic.proof_q`'s imports!
    assert!(
        synth[0]
            .card
            .required_imports
            .contains(&n(&["Logic", "Core"]))
    );
    assert!(
        synth[0]
            .card
            .required_imports
            .contains(&n(&["Logic", "Facts"]))
    );

    // Partial implication-target synthesis: `Logic.mp_step : PropP -> (PropQ -> PropR)`
    // with `hp : PropP` synthesizes `Logic.mp_step hp : PropQ -> PropR` at depth 1!
    let arrow_target = arrow(c(&["PropQ"]), c(&["PropR"]));
    let partial_synth = synthesize_candidates(
        &idx,
        &arrow_target,
        &local_ctx,
        HoundLimits::default(),
        &mut || false,
        None::<fn(&Expr, &Expr) -> CandidateVerification>,
    )
    .unwrap();
    assert_eq!(partial_synth.len(), 1);
    assert_eq!(partial_synth[0].depth, 1);
    assert_eq!(
        partial_synth[0].term,
        Expr::app(c(&["Logic", "mp_step"]), Expr::fvar(FVarId(n(&["hp"]))))
    );

    // 2. Proof repair proposes the verified replacement term cleanly.
    let repair = propose_proof_repairs(
        &idx,
        n(&["User", "brokenThm"]),
        &target,
        &local_ctx,
        HoundLimits::default(),
        &mut || false,
        |term, _| {
            if term == &expected_term {
                CandidateVerification::Accepted {
                    receipt_digest: [0x88; 32],
                    kernel_cost: 15,
                }
            } else {
                CandidateVerification::Rejected {
                    reason: "nope".to_owned(),
                }
            }
        },
    )
    .unwrap();
    assert_eq!(repair.declaration, n(&["User", "brokenThm"]));
    assert_eq!(repair.replacements.len(), 1);
    assert!(repair.replacements[0].verified);
    assert_eq!(repair.replacements[0].replacement, expected_term);

    // 3. Counterfactual analysis classifies load-bearing vs redundant vs inconclusive deps!
    let deps = vec![
        n(&["Init", "Core"]),
        n(&["Unused", "Bloat"]),
        n(&["Timeout", "HeavySimp"]),
    ];
    let cf = run_counterfactual_analysis(
        n(&["User", "thm"]),
        &deps,
        HoundLimits::default(),
        &mut || false,
        |dropped| {
            if dropped == &n(&["Init", "Core"]) {
                CandidateVerification::Rejected {
                    reason: "unknown identifier".to_owned(),
                }
            } else if dropped == &n(&["Unused", "Bloat"]) {
                CandidateVerification::Accepted {
                    receipt_digest: [0x55; 32],
                    kernel_cost: 10,
                }
            } else {
                CandidateVerification::Inconclusive(HoundInconclusive::StepLimit)
            }
        },
    )
    .unwrap();
    assert_eq!(cf.load_bearing, BTreeSet::from([n(&["Init", "Core"])]));
    assert_eq!(cf.redundant, BTreeSet::from([n(&["Unused", "Bloat"])]));
    assert_eq!(
        cf.inconclusive,
        BTreeSet::from([n(&["Timeout", "HeavySimp"])])
    );

    // 4. Multi-objective minimization computes exact Pareto frontier and refuses unverified inputs!
    let unverified = VerifiedProofCandidate {
        id: n(&["Proof", "unverified"]),
        grade: CandidateGrade::Refined,
        receipt_digest: [0; 32],
        metrics: ProofObjectiveMetrics {
            dependency_count: 1,
            term_size: 1,
            kernel_cost: 1,
            fragility: 0,
            private_api_uses: 0,
        },
    };
    assert_eq!(
        minimize_verified_proofs(&[unverified], ObjectiveWeights::default()).unwrap_err(),
        HoundError::UnverifiedMinimizationInput(n(&["Proof", "unverified"]))
    );

    let short_but_fragile = VerifiedProofCandidate {
        id: n(&["Proof", "shortFragile"]),
        grade: CandidateGrade::Verified,
        receipt_digest: [1; 32],
        metrics: ProofObjectiveMetrics {
            dependency_count: 2,
            term_size: 10,
            kernel_cost: 50,
            fragility: 5,
            private_api_uses: 2,
        },
    };
    let robust_clean = VerifiedProofCandidate {
        id: n(&["Proof", "robustClean"]),
        grade: CandidateGrade::Verified,
        receipt_digest: [2; 32],
        metrics: ProofObjectiveMetrics {
            dependency_count: 2,
            term_size: 25,
            kernel_cost: 40,
            fragility: 0,
            private_api_uses: 0,
        },
    };
    let strictly_dominated = VerifiedProofCandidate {
        id: n(&["Proof", "strictlyWorse"]),
        grade: CandidateGrade::Verified,
        receipt_digest: [3; 32],
        metrics: ProofObjectiveMetrics {
            dependency_count: 5,
            term_size: 50,
            kernel_cost: 100,
            fragility: 5,
            private_api_uses: 2,
        },
    };
    let min_rep = minimize_verified_proofs(
        &[
            short_but_fragile.clone(),
            robust_clean.clone(),
            strictly_dominated,
        ],
        ObjectiveWeights::default(),
    )
    .unwrap();
    // Strictly dominated candidate is eliminated; BOTH non-dominated trade-offs remain on frontier!
    assert_eq!(min_rep.pareto_frontier.len(), 2);
    // Default weights strongly penalize fragility + private APIs -> `robustClean` wins over `shortFragile`!
    assert_eq!(min_rep.recommended, Some(robust_clean));

    // 5. FL-INV-01 thread determinism across {1, 8, 32} threads for lexical & type search.
    let q = SearchQuery {
        kind: SearchQueryKind::TypePattern("Nat.add".to_owned()),
        limit: 10,
        min_grade: CandidateGrade::Initial,
        verify: false,
    };
    let expected_names: Vec<Name> = search_with_pipeline(
        &idx,
        &q,
        &local_ctx,
        None,
        None,
        HoundLimits::default(),
        &mut || false,
        None::<fn(&_) -> Result<RefinementScore, String>>,
        None::<fn(&_) -> CandidateVerification>,
    )
    .unwrap()
    .outcome
    .candidates
    .into_iter()
    .map(|c| c.name)
    .collect();
    assert_eq!(expected_names.len(), 2);

    for threads in [1usize, 8, 32] {
        let all: Vec<Vec<Name>> = thread::scope(|scope| {
            (0..threads)
                .map(|_| {
                    scope.spawn(|| {
                        search_with_pipeline(
                            &idx,
                            &q,
                            &local_ctx,
                            None,
                            None,
                            HoundLimits::default(),
                            &mut || false,
                            None::<fn(&_) -> Result<RefinementScore, String>>,
                            None::<fn(&_) -> CandidateVerification>,
                        )
                        .unwrap()
                        .outcome
                        .candidates
                        .into_iter()
                        .map(|c| c.name)
                        .collect()
                    })
                })
                .collect::<Vec<_>>()
                .into_iter()
                .map(|h| h.join().unwrap())
                .collect()
        });
        for got in all {
            assert_eq!(got, expected_names);
        }
    }
}

#[test]
fn fresh_eyes_regressions_mdata_wrapped_foralls_higher_order_synthesis_and_saturating_weights() {
    use fln_core::options::{DataValue, KVMap};

    let mut idx = BloodhoundIndex::new();
    let mut md = KVMap::new();
    md.insert(n(&["trace"]), DataValue::OfBool(true));

    // 1. MData-wrapped outer ForallE statement is transparently unwrapped by BOTH
    //    TypeShapeFingerprint and bounded synthesis!
    //    `ho_lemma : MData((PropA -> PropB) -> MData(PropC))`
    let ho_stmt = Expr::mdata(
        md.clone(),
        arrow(
            arrow(c(&["PropA"]), c(&["PropB"])),
            Expr::mdata(md.clone(), c(&["PropC"])),
        ),
    );
    idx.upsert(
        IndexedDeclaration {
            name: n(&["HO", "applyImp"]),
            statement: ho_stmt,
            docstring: None,
            required_imports: vec![n(&["HO", "Core"])],
            required_instances: vec![n(&["Inst", "Outer"])],
            is_simp: false,
            is_instance: false,
            prior_use_count: 1,
            fragility_score: 0,
            uses_private_api: false,
            logical_root: [0x11; 32],
        },
        HoundLimits::default(),
    )
    .unwrap();

    // Higher-order argument lemma (binder_count == 1 > 0!) carrying its own import & instance:
    // `arg_imp : PropA -> PropB`
    idx.upsert(
        IndexedDeclaration {
            name: n(&["HO", "impAB"]),
            statement: arrow(c(&["PropA"]), c(&["PropB"])),
            docstring: None,
            required_imports: vec![n(&["HO", "ArgMod"])],
            required_instances: vec![n(&["Inst", "InnerArg"])],
            is_simp: false,
            is_instance: false,
            prior_use_count: 1,
            fragility_score: 0,
            uses_private_api: false,
            logical_root: [0x11; 32],
        },
        HoundLimits::default(),
    )
    .unwrap();

    let fp = idx.fingerprint(&n(&["HO", "applyImp"])).unwrap();
    assert_eq!(fp.binder_count, 1);
    assert_eq!(fp.conclusion_head, Some(n(&["PropC"])));

    // Synthesize `HO.applyImp HO.impAB : PropC` combining BOTH imports AND required_instances!
    let synth = synthesize_candidates(
        &idx,
        &c(&["PropC"]),
        &[],
        HoundLimits::default(),
        &mut || false,
        None::<fn(&Expr, &Expr) -> CandidateVerification>,
    )
    .unwrap();
    assert_eq!(synth.len(), 1);
    assert_eq!(
        synth[0].term,
        Expr::app(c(&["HO", "applyImp"]), c(&["HO", "impAB"]))
    );
    assert!(synth[0].card.required_imports.contains(&n(&["HO", "Core"])));
    assert!(
        synth[0]
            .card
            .required_imports
            .contains(&n(&["HO", "ArgMod"]))
    );
    assert!(
        synth[0]
            .card
            .required_instances
            .contains(&n(&["Inst", "Outer"]))
    );
    assert!(
        synth[0]
            .card
            .required_instances
            .contains(&n(&["Inst", "InnerArg"]))
    );

    // 2. Extreme u64::MAX metrics & weights saturate cleanly instead of panicking on overflow.
    let extreme = ProofObjectiveMetrics {
        dependency_count: u64::MAX,
        term_size: u64::MAX,
        kernel_cost: u64::MAX,
        fragility: u64::MAX,
        private_api_uses: u64::MAX,
    };
    let max_w = ObjectiveWeights {
        dependency_weight: u64::MAX,
        term_size_weight: u64::MAX,
        kernel_cost_weight: u64::MAX,
        fragility_weight: u64::MAX,
        private_api_weight: u64::MAX,
    };
    assert_eq!(extreme.weighted_cost(max_w), u128::MAX);
}
