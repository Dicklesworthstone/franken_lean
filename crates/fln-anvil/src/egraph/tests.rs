#![cfg(test)]

use std::collections::BTreeMap;
use std::sync::Arc;
use std::thread;

use fln_core::expr::Expr;
use fln_core::level::Level;
use fln_core::name::Name;

use super::*;

fn nm(parts: &[&str]) -> Name {
    Name::from_components(parts.iter().copied())
}

fn atom(name: &str) -> GroundTerm {
    GroundTerm::atom(nm(&[name]))
}

fn app(head: &str, args: Vec<GroundTerm>) -> GroundTerm {
    GroundTerm::app(nm(&[head]), args)
}

fn pvar(v: u32) -> Pattern {
    Pattern::Var(v)
}

fn pconst(name: &str) -> Pattern {
    Pattern::constant(nm(&[name]))
}

fn papp(head: &str, args: Vec<Pattern>) -> Pattern {
    Pattern::app(nm(&[head]), args)
}

fn check_roundtrip_and_replay(
    rules: &[EGraphRule],
    lhs: &GroundTerm,
    rhs: &GroundTerm,
    cert: &EGraphCertificate,
) -> Vec<u8> {
    let checked = check_certificate(rules, lhs, rhs, cert).expect("certificate checks");
    assert!(checked.step_count >= 1);
    let bytes = encode_certificate(cert).expect("encode succeeds");
    let decoded = decode_certificate(&bytes).expect("decode succeeds");
    assert_eq!(&decoded, cert);
    check_certificate(rules, lhs, rhs, &decoded).expect("decoded certificate checks");
    bytes
}

#[test]
fn pure_congruence_closure_with_rerooting_produces_valid_certificate() {
    // Ground hypotheses:
    //   h1 : a = b
    //   h2 : f(a) = c
    //   h3 : g(c, b) = d
    // Goal: g(f(b), a) = d
    let rules = vec![
        EGraphRule::ground(nm(&["h1"]), atom("a"), atom("b"), None),
        EGraphRule::ground(nm(&["h2"]), app("f", vec![atom("a")]), atom("c"), None),
        EGraphRule::ground(
            nm(&["h3"]),
            app("g", vec![atom("c"), atom("b")]),
            atom("d"),
            None,
        ),
    ];
    let lhs = app("g", vec![app("f", vec![atom("b")]), atom("a")]);
    let rhs = atom("d");

    let outcome = prove_equality(&rules, &lhs, &rhs);
    let EGraphProveOutcome::Proved {
        certificate,
        justifications,
        ..
    } = outcome
    else {
        panic!("expected Proved, got {outcome:?}");
    };
    assert!(!justifications.is_empty());
    check_roundtrip_and_replay(&rules, &lhs, &rhs, &certificate);

    // Reverse direction also succeeds and replays cleanly.
    let rev = prove_equality(&rules, &rhs, &lhs);
    let EGraphProveOutcome::Proved {
        certificate: rev_cert,
        ..
    } = rev
    else {
        panic!("expected reverse Proved, got {rev:?}");
    };
    check_roundtrip_and_replay(&rules, &rhs, &lhs, &rev_cert);

    // Cascading binary child merges (`a = a2`, `b = b2`) must clean stale hashcons keys
    // so `enodes` equals the exact canonical node count (5: a, b, a2, b2, f(e_a, e_b)).
    let cascade_rules = vec![
        EGraphRule::ground(nm(&["ha"]), atom("a"), atom("a2"), None),
        EGraphRule::ground(nm(&["hb"]), atom("b"), atom("b2"), None),
    ];
    let c_lhs = app("f", vec![atom("a"), atom("b")]);
    let c_rhs = app("f", vec![atom("a2"), atom("b2")]);
    let EGraphProveOutcome::Proved {
        certificate: c_cert,
        enodes,
        ..
    } = prove_equality(&cascade_rules, &c_lhs, &c_rhs)
    else {
        panic!("expected cascading congruence Proved");
    };
    assert_eq!(
        enodes, 5,
        "cascading merges leaked stale non-canonical hashcons e-nodes: got {enodes}"
    );
    check_roundtrip_and_replay(&cascade_rules, &c_lhs, &c_rhs, &c_cert);
}

#[test]
fn reflexive_and_unidirectional_backward_paths_produce_valid_certificates() {
    // Reflexive goal with zero rules.
    let t = app("f", vec![atom("a"), atom("b")]);
    let refl = prove_equality(&[], &t, &t);
    let EGraphProveOutcome::Proved {
        certificate,
        iterations,
        ..
    } = refl
    else {
        panic!("expected reflexive Proved, got {refl:?}");
    };
    assert_eq!(iterations, 0);
    check_roundtrip_and_replay(&[], &t, &t, &certificate);

    // Unidirectional rule `add(x, zero) -> x` MUST still prove `f(a) = f(add(a, zero))`
    // because the proof forest records `add(a, zero) -> a` and traverses it backward via Symm.
    let rules = vec![EGraphRule {
        name: nm(&["add_zero"]),
        var_count: 1,
        lhs: papp("add", vec![pvar(0), pconst("zero")]),
        rhs: pvar(0),
        proof_head: None,
        bidirectional: false,
    }];
    let lhs = app("f", vec![atom("a")]);
    let rhs = app("f", vec![app("add", vec![atom("a"), atom("zero")])]);
    let outcome = prove_equality(&rules, &lhs, &rhs);
    let EGraphProveOutcome::Proved { certificate, .. } = outcome else {
        panic!("expected Proved with backward unidirectional traversal, got {outcome:?}");
    };
    assert!(
        certificate
            .steps
            .iter()
            .any(|s| matches!(s, EGraphStep::Symm { .. })),
        "backward traversal of unidirectional rule must emit Symm"
    );
    check_roundtrip_and_replay(&rules, &lhs, &rhs, &certificate);
}

#[test]
fn nonlinear_patterns_and_ac_distributivity_saturation_prove_and_replay() {
    // Non-linear pattern: `sub(?0, ?0) = zero` + `add(?0, zero) = ?0` + `add_comm`.
    let rules = vec![
        EGraphRule {
            name: nm(&["sub_self"]),
            var_count: 1,
            lhs: papp("sub", vec![pvar(0), pvar(0)]),
            rhs: pconst("zero"),
            proof_head: None,
            bidirectional: false,
        },
        EGraphRule {
            name: nm(&["add_zero"]),
            var_count: 1,
            lhs: papp("add", vec![pvar(0), pconst("zero")]),
            rhs: pvar(0),
            proof_head: None,
            bidirectional: false,
        },
        EGraphRule {
            name: nm(&["add_comm"]),
            var_count: 2,
            lhs: papp("add", vec![pvar(0), pvar(1)]),
            rhs: papp("add", vec![pvar(1), pvar(0)]),
            proof_head: None,
            bidirectional: false,
        },
        EGraphRule {
            name: nm(&["add_assoc"]),
            var_count: 3,
            lhs: papp("add", vec![papp("add", vec![pvar(0), pvar(1)]), pvar(2)]),
            rhs: papp("add", vec![pvar(0), papp("add", vec![pvar(1), pvar(2)])]),
            proof_head: None,
            bidirectional: true,
        },
        EGraphRule {
            name: nm(&["mul_add"]),
            var_count: 3,
            lhs: papp("mul", vec![pvar(0), papp("add", vec![pvar(1), pvar(2)])]),
            rhs: papp(
                "add",
                vec![
                    papp("mul", vec![pvar(0), pvar(1)]),
                    papp("mul", vec![pvar(0), pvar(2)]),
                ],
            ),
            proof_head: None,
            bidirectional: false,
        },
        EGraphRule {
            name: nm(&["mul_comm"]),
            var_count: 2,
            lhs: papp("mul", vec![pvar(0), pvar(1)]),
            rhs: papp("mul", vec![pvar(1), pvar(0)]),
            proof_head: None,
            bidirectional: false,
        },
    ];

    // Non-linear match across equivalent subterms: sub(add(a, b), add(b, a)) = zero.
    let nl_lhs = app(
        "sub",
        vec![
            app("add", vec![atom("a"), atom("b")]),
            app("add", vec![atom("b"), atom("a")]),
        ],
    );
    let nl_rhs = atom("zero");
    let nl_out = prove_equality(&rules, &nl_lhs, &nl_rhs);
    let EGraphProveOutcome::Proved {
        certificate: nl_cert,
        ..
    } = nl_out
    else {
        panic!("expected non-linear Proved, got {nl_out:?}");
    };
    check_roundtrip_and_replay(&rules, &nl_lhs, &nl_rhs, &nl_cert);

    // Distributivity + commutativity + identity + congruence:
    //   f(add(mul(a, add(b, c)), zero)) = f(add(mul(c, a), mul(a, b)))
    let dist_lhs = app(
        "f",
        vec![app(
            "add",
            vec![
                app(
                    "mul",
                    vec![atom("a"), app("add", vec![atom("b"), atom("c")])],
                ),
                atom("zero"),
            ],
        )],
    );
    let dist_rhs = app(
        "f",
        vec![app(
            "add",
            vec![
                app("mul", vec![atom("c"), atom("a")]),
                app("mul", vec![atom("a"), atom("b")]),
            ],
        )],
    );
    let dist_out = prove_equality(&rules, &dist_lhs, &dist_rhs);
    let EGraphProveOutcome::Proved {
        certificate: dist_cert,
        ..
    } = dist_out
    else {
        panic!("expected distributivity+AC Proved, got {dist_out:?}");
    };
    check_roundtrip_and_replay(&rules, &dist_lhs, &dist_rhs, &dist_cert);
}

#[test]
fn unprovable_goal_saturates_cleanly() {
    let rules = vec![EGraphRule {
        name: nm(&["add_comm"]),
        var_count: 2,
        lhs: papp("add", vec![pvar(0), pvar(1)]),
        rhs: papp("add", vec![pvar(1), pvar(0)]),
        proof_head: None,
        bidirectional: false,
    }];
    let lhs = app("add", vec![atom("a"), atom("b")]);
    let rhs = app("add", vec![atom("a"), atom("c")]);
    let out = prove_equality(&rules, &lhs, &rhs);
    assert!(
        matches!(out, EGraphProveOutcome::Saturated { .. }),
        "expected Saturated, got {out:?}"
    );
    assert!(matches!(out.to_outcome(), EGraphOutcome::Saturated { .. }));
}

#[test]
fn certificate_checker_and_codec_kill_all_tampering_and_framing_mutants() {
    let rules = vec![
        EGraphRule::ground(nm(&["h1"]), atom("a"), atom("b"), None),
        EGraphRule::ground(nm(&["h2"]), atom("b"), atom("c"), None),
    ];
    let lhs = app("f", vec![atom("a")]);
    let rhs = app("f", vec![atom("c")]);
    let EGraphProveOutcome::Proved { certificate, .. } = prove_equality(&rules, &lhs, &rhs) else {
        panic!("expected Proved");
    };
    let encoded = check_roundtrip_and_replay(&rules, &lhs, &rhs, &certificate);

    // 1. Unsupported version (check, encode, decode).
    let mut bad_ver = certificate.clone();
    bad_ver.version = EGRAPH_CERTIFICATE_VERSION + 1;
    assert_eq!(
        check_certificate(&rules, &lhs, &rhs, &bad_ver),
        Err(EGraphCertificateError::UnsupportedVersion(
            EGRAPH_CERTIFICATE_VERSION + 1
        ))
    );
    assert_eq!(
        encode_certificate(&bad_ver),
        Err(EGraphCertificateError::UnsupportedVersion(
            EGRAPH_CERTIFICATE_VERSION + 1
        ))
    );
    let mut bad_ver_bytes = encoded.clone();
    bad_ver_bytes[8..12].copy_from_slice(&(EGRAPH_CERTIFICATE_VERSION + 7).to_le_bytes());
    assert_eq!(
        decode_certificate(&bad_ver_bytes),
        Err(EGraphCertificateError::UnsupportedVersion(
            EGRAPH_CERTIFICATE_VERSION + 7
        ))
    );

    // 2. Wrong expected endpoints -> InputMismatch (even when `max_terms == certificate.terms.len()`).
    let exact_term_cap = EGraphLimits {
        max_terms: certificate.terms.len(),
        ..EGraphLimits::default()
    };
    assert_eq!(
        check_certificate_with_cancel(
            &rules,
            &lhs,
            &app("f", vec![atom("d")]),
            &certificate,
            exact_term_cap,
            &mut || false,
        ),
        Err(EGraphCertificateError::InputMismatch)
    );

    // 3. Term cycle (self-referencing term).
    let mut cycle = certificate.clone();
    cycle.terms[0].args.push(0);
    assert_eq!(
        check_certificate(&rules, &lhs, &rhs, &cycle),
        Err(EGraphCertificateError::TermCycle { term: 0, child: 0 })
    );
    assert_eq!(
        encode_certificate(&cycle),
        Err(EGraphCertificateError::TermCycle { term: 0, child: 0 })
    );

    // 4. Out-of-range rule index -> InvalidRule.
    let bad_rule = EGraphCertificate {
        version: EGRAPH_CERTIFICATE_VERSION,
        terms: vec![EGraphCertTerm {
            head: nm(&["a"]),
            args: Vec::new(),
        }],
        lhs: 0,
        rhs: 0,
        steps: vec![EGraphStep::Rule {
            rule_index: 99,
            substitution: Vec::new(),
        }],
        conclusion: 0,
    };
    assert_eq!(
        check_certificate(&rules, &atom("a"), &atom("a"), &bad_rule),
        Err(EGraphCertificateError::InvalidRule {
            step: 0,
            rule_index: 99
        })
    );

    // 5. Wrong substitution arity -> SubstitutionArity.
    let bad_subst = EGraphCertificate {
        version: EGRAPH_CERTIFICATE_VERSION,
        terms: vec![EGraphCertTerm {
            head: nm(&["a"]),
            args: Vec::new(),
        }],
        lhs: 0,
        rhs: 0,
        steps: vec![EGraphStep::Rule {
            rule_index: 0,
            substitution: vec![0],
        }],
        conclusion: 0,
    };
    assert_eq!(
        check_certificate(&rules, &atom("a"), &atom("a"), &bad_subst),
        Err(EGraphCertificateError::SubstitutionArity {
            step: 0,
            expected: 0,
            actual: 1
        })
    );

    // 6. Forward/self parent reference -> Parent.
    let bad_parent = EGraphCertificate {
        version: EGRAPH_CERTIFICATE_VERSION,
        terms: vec![EGraphCertTerm {
            head: nm(&["a"]),
            args: Vec::new(),
        }],
        lhs: 0,
        rhs: 0,
        steps: vec![EGraphStep::Symm { step: 0 }],
        conclusion: 0,
    };
    assert_eq!(
        check_certificate(&rules, &atom("a"), &atom("a"), &bad_parent),
        Err(EGraphCertificateError::Parent { step: 0, parent: 0 })
    );

    // 7. Mismatched Trans endpoints -> TransitivityMismatch.
    let bad_trans = EGraphCertificate {
        version: EGRAPH_CERTIFICATE_VERSION,
        terms: vec![
            EGraphCertTerm {
                head: nm(&["a"]),
                args: Vec::new(),
            },
            EGraphCertTerm {
                head: nm(&["c"]),
                args: Vec::new(),
            },
        ],
        lhs: 0,
        rhs: 1,
        steps: vec![
            EGraphStep::Refl { term: 0 },
            EGraphStep::Refl { term: 1 },
            EGraphStep::Trans { left: 0, right: 1 },
        ],
        conclusion: 2,
    };
    assert_eq!(
        check_certificate(&rules, &atom("a"), &atom("c"), &bad_trans),
        Err(EGraphCertificateError::TransitivityMismatch { step: 2 })
    );

    // 8. Valid steps concluding the wrong pair -> Conclusion.
    let wrong_concl = EGraphCertificate {
        version: EGRAPH_CERTIFICATE_VERSION,
        terms: vec![
            EGraphCertTerm {
                head: nm(&["a"]),
                args: Vec::new(),
            },
            EGraphCertTerm {
                head: nm(&["b"]),
                args: Vec::new(),
            },
        ],
        lhs: 0,
        rhs: 1,
        steps: vec![EGraphStep::Refl { term: 0 }],
        conclusion: 0,
    };
    assert_eq!(
        check_certificate(&rules, &atom("a"), &atom("b"), &wrong_concl),
        Err(EGraphCertificateError::Conclusion)
    );

    // 9. Bad magic, truncation, trailing bytes, unknown step tag.
    let mut bad_magic = encoded.clone();
    bad_magic[0] ^= 0xff;
    assert_eq!(
        decode_certificate(&bad_magic),
        Err(EGraphCertificateError::Encoding("certificate magic"))
    );

    let mut truncated = encoded.clone();
    truncated.pop();
    assert_eq!(
        decode_certificate(&truncated),
        Err(EGraphCertificateError::Encoding("unexpected eof"))
    );

    let mut trailing = encoded.clone();
    trailing.push(0x42);
    assert_eq!(
        decode_certificate(&trailing),
        Err(EGraphCertificateError::Encoding("trailing bytes"))
    );

    // Unknown step tag on minimal 1-term, 1-step certificate.
    let single = EGraphCertificate {
        version: EGRAPH_CERTIFICATE_VERSION,
        terms: vec![EGraphCertTerm {
            head: nm(&["a"]),
            args: Vec::new(),
        }],
        lhs: 0,
        rhs: 0,
        steps: vec![EGraphStep::Refl { term: 0 }],
        conclusion: 0,
    };
    let mut bad_tag = encode_certificate(&single).expect("encode single");
    // Step 0 starts 5 bytes from the end (`tag: u8` + `term: u32`).
    let tag_pos = bad_tag.len() - 5;
    bad_tag[tag_pos] = 0xfe;
    assert_eq!(
        decode_certificate(&bad_tag),
        Err(EGraphCertificateError::Encoding("unknown step tag"))
    );
}

#[test]
fn resource_and_cancellation_stops_yield_typed_inconclusive_and_recover() {
    // Classic cyclic e-graph property: `x = f(x)` saturates finitely into a cyclic e-class.
    let cyclic_rules = vec![EGraphRule {
        name: nm(&["cycle"]),
        var_count: 1,
        lhs: pvar(0),
        rhs: papp("f", vec![pvar(0)]),
        proof_head: None,
        bidirectional: false,
    }];
    assert!(matches!(
        prove_equality(&cyclic_rules, &atom("a"), &atom("b")),
        EGraphProveOutcome::Saturated { .. }
    ));

    // Genuinely non-saturating rule: `f(x) = f(s(x))` introduces a fresh e-class `s^k(a)` each iteration.
    let rules = vec![EGraphRule {
        name: nm(&["grow"]),
        var_count: 1,
        lhs: papp("f", vec![pvar(0)]),
        rhs: papp("f", vec![papp("s", vec![pvar(0)])]),
        proof_head: None,
        bidirectional: false,
    }];
    let lhs = app("f", vec![atom("a")]);
    let rhs = app("f", vec![atom("b")]);

    // Cancellation stops immediately with Cancelled.
    let cancelled =
        prove_equality_with_cancel(&rules, &lhs, &rhs, EGraphLimits::default(), &mut || true);
    assert!(matches!(
        cancelled,
        EGraphProveOutcome::Inconclusive {
            reason: EGraphInconclusive::Cancelled,
            ..
        }
    ));

    // Tiny iteration cap yields typed IterationLimit.
    let iter_capped = prove_equality_with_cancel(
        &rules,
        &lhs,
        &rhs,
        EGraphLimits {
            max_iterations: 2,
            ..EGraphLimits::default()
        },
        &mut || false,
    );
    assert!(matches!(
        iter_capped,
        EGraphProveOutcome::Inconclusive {
            reason: EGraphInconclusive::IterationLimit,
            ..
        }
    ));

    // Tiny enode cap yields typed ENodeLimit.
    let enode_capped = prove_equality_with_cancel(
        &rules,
        &lhs,
        &rhs,
        EGraphLimits {
            max_iterations: 100,
            max_enodes: 8,
            ..EGraphLimits::default()
        },
        &mut || false,
    );
    assert!(matches!(
        enode_capped,
        EGraphProveOutcome::Inconclusive {
            reason: EGraphInconclusive::ENodeLimit,
            ..
        }
    ));

    // Tight byte cap rejects oversized certificate bytes before decoding.
    let ok_rules = vec![EGraphRule::ground(nm(&["h"]), atom("a"), atom("b"), None)];
    let EGraphProveOutcome::Proved { certificate, .. } =
        prove_equality(&ok_rules, &atom("a"), &atom("b"))
    else {
        panic!("expected Proved");
    };
    let bytes = encode_certificate(&certificate).expect("encode");
    let tiny = EGraphLimits {
        max_cert_bytes: 4,
        ..EGraphLimits::default()
    };
    assert_eq!(
        certificate::decode(&bytes, tiny, &mut || false),
        Err(EGraphCertificateError::Inconclusive(
            EGraphInconclusive::ByteLimit
        ))
    );
    // Clean recovery on next call with default limits.
    assert!(check_certificate(&ok_rules, &atom("a"), &atom("b"), &certificate).is_ok());
}

#[test]
fn proof_synthesis_rejects_missing_rule_proof_and_open_signatures() {
    let rules = vec![EGraphRule::ground(nm(&["h"]), atom("a"), atom("b"), None)];
    let EGraphProveOutcome::Proved { certificate, .. } =
        prove_equality(&rules, &atom("a"), &atom("b"))
    else {
        panic!("expected Proved");
    };
    let mut sigs = BTreeMap::new();
    let nat = Expr::const_(nm(&["Nat"]), Vec::new());
    sigs.insert(
        nm(&["a"]),
        SymbolSignature::atom(
            Expr::const_(nm(&["a"]), Vec::new()),
            nat.clone(),
            Level::one(),
        ),
    );
    sigs.insert(
        nm(&["b"]),
        SymbolSignature::atom(Expr::const_(nm(&["b"]), Vec::new()), nat, Level::one()),
    );

    assert!(matches!(
        synthesize_proof(
            &rules,
            &sigs,
            &atom("a"),
            &atom("b"),
            &certificate,
            EGraphLimits::default(),
            &mut || false,
        ),
        Err(EGraphProofError::MissingRuleProof { rule_index: 0, .. })
    ));

    // Open signature type (loose BVar) is refused before lifting.
    let mut open_sigs = sigs.clone();
    open_sigs.insert(
        nm(&["a"]),
        SymbolSignature::atom(
            Expr::const_(nm(&["a"]), Vec::new()),
            Expr::bvar(0).expect("bvar"),
            Level::one(),
        ),
    );
    assert!(matches!(
        synthesize_proof(
            &rules,
            &open_sigs,
            &atom("a"),
            &atom("b"),
            &certificate,
            EGraphLimits::default(),
            &mut || false,
        ),
        Err(EGraphProofError::OpenSignatureType(_))
    ));
}

#[test]
fn fl_inv_01_thread_determinism_across_1_8_32_threads() {
    let rules = Arc::new(vec![
        EGraphRule {
            name: nm(&["add_comm"]),
            var_count: 2,
            lhs: papp("add", vec![pvar(0), pvar(1)]),
            rhs: papp("add", vec![pvar(1), pvar(0)]),
            proof_head: None,
            bidirectional: false,
        },
        EGraphRule {
            name: nm(&["add_assoc"]),
            var_count: 3,
            lhs: papp("add", vec![papp("add", vec![pvar(0), pvar(1)]), pvar(2)]),
            rhs: papp("add", vec![pvar(0), papp("add", vec![pvar(1), pvar(2)])]),
            proof_head: None,
            bidirectional: true,
        },
        EGraphRule {
            name: nm(&["add_zero"]),
            var_count: 1,
            lhs: papp("add", vec![pvar(0), pconst("zero")]),
            rhs: pvar(0),
            proof_head: None,
            bidirectional: false,
        },
    ]);
    let lhs = Arc::new(app(
        "f",
        vec![app(
            "add",
            vec![
                app("add", vec![atom("a"), atom("zero")]),
                app("add", vec![atom("b"), atom("c")]),
            ],
        )],
    ));
    let rhs = Arc::new(app(
        "f",
        vec![app(
            "add",
            vec![atom("c"), app("add", vec![atom("b"), atom("a")])],
        )],
    ));

    let baseline = {
        let EGraphProveOutcome::Proved { certificate, .. } = prove_equality(&rules, &lhs, &rhs)
        else {
            panic!("baseline must prove");
        };
        encode_certificate(&certificate).expect("baseline encode")
    };

    for threads in [1usize, 8, 32] {
        let handles: Vec<_> = (0..threads)
            .map(|_| {
                let rules = Arc::clone(&rules);
                let lhs = Arc::clone(&lhs);
                let rhs = Arc::clone(&rhs);
                thread::spawn(move || {
                    let EGraphProveOutcome::Proved { certificate, .. } =
                        prove_equality(&rules, &lhs, &rhs)
                    else {
                        panic!("worker must prove");
                    };
                    encode_certificate(&certificate).expect("worker encode")
                })
            })
            .collect();
        for handle in handles {
            let bytes = handle.join().expect("thread finished");
            assert_eq!(
                bytes, baseline,
                "FL-INV-01 violation at {threads} threads: encoded certificate bytes differed"
            );
        }
    }
}
