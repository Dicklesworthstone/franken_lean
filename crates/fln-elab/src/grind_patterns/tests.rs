use super::*;
use fln_core::expr::{BinderInfo, FVarId, Literal, NatLit};
use fln_env::constants::{AxiomVal, ConstantVal};

fn n(text: &str) -> Name {
    Name::from_components(text.split('.'))
}
fn c(text: &str) -> Expr {
    Expr::const_(n(text), Vec::new())
}

fn fixture() -> (Environment, GrindPattern) {
    let forall = |label: &str, domain: Expr, body: Expr| {
        Expr::forall_e(n(label), domain, body, BinderInfo::Default)
    };
    let mut env = Environment::new();
    for (label, type_) in [
        ("A", Expr::sort(Level::one())),
        ("P", Expr::sort(Level::zero())),
        ("f", forall("x", c("A"), forall("y", c("A"), c("A")))),
        ("g", forall("x", c("A"), forall("y", c("A"), c("A")))),
        (
            "rule",
            forall(
                "x",
                c("A"),
                forall("y", c("A"), forall("h", c("P"), c("P"))),
            ),
        ),
    ] {
        env = env
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n(label),
                    level_params: vec![],
                    type_,
                },
                is_unsafe: false,
            }))
            .unwrap();
    }
    let row = GrindPattern {
        declaration: n("rule"),
        num_params: 3,
        data_params: 2,
        captured: None,
        patterns: vec![Expr::app(
            Expr::app(c("f"), Expr::bvar(2).unwrap()),
            Expr::bvar(1).unwrap(),
        )],
    };
    (env, row)
}

#[test]
fn congruence_tags_are_idempotent_and_do_not_install_theorems() {
    let (env, _) = fixture();
    let next = register_fun_cc(&env, &n("f")).unwrap();
    let twice = register_fun_cc(&next, &n("f")).unwrap();
    assert!(next.has_same_extensions(&twice));
    assert_eq!(fun_cc(&next).unwrap(), HashSet::from([n("f")]));
    assert!(read(&next).unwrap().is_empty());
    assert!(fun_cc(&env).unwrap().is_empty());
    assert_eq!(
        register_fun_cc(&next, &n("missing")).err(),
        Some(Error::UnknownDeclaration(n("missing")))
    );

    let key = fun_cc_descriptor().name;
    let mut invalid = vec![];
    crate::instances::write_name(&n("g"), &mut invalid).unwrap();
    invalid.push(0);
    let malformed = next.push_extension_entry(&key, invalid).unwrap();
    assert_eq!(fun_cc(&malformed), Err(Error::Malformed));
    assert_eq!(
        register_fun_cc(&malformed, &n("g")).err(),
        Some(Error::Malformed)
    );
}

#[test]
fn rows_remain_ordered_and_a_failed_batch_publishes_nothing() {
    let (env, first) = fixture();
    let second = GrindPattern {
        patterns: vec![Expr::app(
            Expr::app(c("g"), Expr::bvar(2).unwrap()),
            Expr::bvar(1).unwrap(),
        )],
        ..first.clone()
    };
    let registered = register(&env, &[first.clone(), second.clone(), first.clone()]).unwrap();
    assert_eq!(
        read(&registered).unwrap(),
        [first.clone(), second.clone(), first.clone()]
    );
    assert!(read(&env).unwrap().is_empty());
    let invalid = GrindPattern {
        declaration: n("missing"),
        ..second.clone()
    };
    assert_eq!(
        register(&registered, &[second, invalid]).err(),
        Some(Error::UnknownDeclaration(n("missing")))
    );
    assert_eq!(read(&registered).unwrap().len(), 3);
}

/// After every row of a history that returns to abandoned branches and declares what an import had
/// hidden, the thread that has read the earlier rows knows and has spent as much as one that has
/// not, and can tell which rows are new.
#[test]
fn rows_go_on_as_they_read_anew() {
    use crate::journal_memo::testing::{anew, exposed, random};
    let (start, row) = fixture();
    let rule = |at: usize| n(&format!("rule{at}"));
    let of = |at: usize| GrindPattern {
        declaration: rule(at),
        ..row.clone()
    };
    let declare = |env: &Environment, at: usize| {
        let Some(ConstantInfo::Axiom(axiom)) = env.find(&n("rule")) else {
            panic!("an axiom")
        };
        let mut axiom = axiom.clone();
        axiom.base.name = rule(at);
        env.add_decl(ConstantInfo::Axiom(axiom)).unwrap()
    };
    let unseen = |env: &Environment, rows: &Rows| {
        let all = env.extension(&journal_name()).map_or(0, |rows| rows.len());
        all - rows.iter().count()
    };
    for with_hidden_rows in [false, true] {
        let mut start = (0..12).fold(start.clone(), |env, at| declare(&env, at));
        if with_hidden_rows {
            start = register(&start, &(0..12).map(of).collect::<Vec<_>>()).unwrap();
            start = exposed(&start, &[journal_name()], |shown| {
                (0..12).all(|at| at % 3 != 0 || *shown != rule(at))
            });
        }
        let mut random = random();
        let mut history = vec![start];
        let mut shown = 0;
        for step in 0..300 {
            let from = if random(5) == 0 {
                random(history.len())
            } else {
                history.len() - 1
            };
            let env = &history[from];
            let before = Rows::read(env).unwrap();
            let at = random(30);
            let is_known = env.contains(&rule(at));
            let next = if is_known {
                register(env, &[of(at)]).unwrap()
            } else {
                declare(env, at)
            };
            let rows = Rows::read(&next).unwrap();
            assert_eq!(rows, anew(|| Rows::read(&next).unwrap()), "step {step}");
            if unseen(&next, &rows) < unseen(env, &before) {
                shown += 1;
                assert_eq!(rows.after(&before), None, "step {step}");
            } else {
                let new = is_known.then(|| of(at));
                let new = new.iter().collect::<Vec<_>>();
                assert_eq!(rows.after(&before), Some(new), "step {step}");
            }
            history.push(next);
        }
        assert_eq!(shown > 0, with_hidden_rows);
    }
}

#[test]
fn full_telescope_indices_open_in_original_order_and_proof_indices_refuse() {
    let (env, row) = fixture();
    let registered = register(&env, std::slice::from_ref(&row)).unwrap();
    let rows = read(&registered).unwrap();
    let read = &rows[0];
    let x = Expr::fvar(FVarId(n("left")));
    let y = Expr::fvar(FVarId(n("right")));
    assert_eq!(
        read.patterns[0]
            .subst_loose(read.num_params - read.data_params, &[x.clone(), y.clone()])
            .unwrap(),
        Expr::app(Expr::app(c("f"), x), y)
    );
    let proof = GrindPattern {
        patterns: vec![Expr::app(
            Expr::app(c("f"), Expr::bvar(2).unwrap()),
            Expr::bvar(0).unwrap(),
        )],
        ..row.clone()
    };
    assert!(matches!(
        register(&env, &[proof]),
        Err(Error::Unsupported(_))
    ));
    let uncovered = GrindPattern {
        patterns: vec![Expr::app(
            Expr::app(c("f"), Expr::bvar(2).unwrap()),
            Expr::bvar(2).unwrap(),
        )],
        ..row
    };
    assert!(matches!(
        register(&env, &[uncovered]),
        Err(Error::Unsupported(_))
    ));
}

#[test]
fn unresolved_and_unavailable_pattern_references_cannot_be_hidden() {
    let (env, row) = fixture();
    for argument in [
        Expr::fvar(FVarId(n("unclosed"))),
        Expr::bvar(row.num_params).unwrap(),
        Expr::sort(Level::param(n("undeclaredUniverse"))),
    ] {
        let invalid = GrindPattern {
            patterns: vec![Expr::app(
                Expr::app(c("f"), argument),
                Expr::bvar(1).unwrap(),
            )],
            ..row.clone()
        };
        assert!(register(&env, &[invalid]).is_err());
    }
    let invalid = GrindPattern {
        patterns: vec![Expr::app(
            Expr::app(c("privateOrUnknown"), Expr::bvar(2).unwrap()),
            Expr::bvar(1).unwrap(),
        )],
        ..row
    };
    assert_eq!(
        register(&env, &[invalid]).err(),
        Some(Error::UnknownDeclaration(n("privateOrUnknown")))
    );
}

#[test]
fn malformed_journal_prefix_cannot_be_overwritten_by_a_valid_row() {
    let (env, row) = fixture();
    let bytes = codec::encode(&row).unwrap();
    for end in 0..bytes.len() {
        assert!(codec::decode(&bytes[..end]).is_err(), "truncated at {end}");
    }
    let mut suffix = bytes.clone();
    suffix.push(0);
    assert_eq!(codec::decode(&suffix), Err(Error::Malformed));
    let corrupted = env
        .register_extension(descriptor())
        .unwrap()
        .push_extension_entry(&journal_name(), suffix)
        .unwrap();
    assert_eq!(read(&corrupted), Err(Error::Malformed));
    assert_eq!(
        register(&corrupted, std::slice::from_ref(&row)).err(),
        Some(Error::Malformed)
    );
    assert!(read(&env).unwrap().is_empty());

    let mut forward_edge = MAGIC.to_vec();
    crate::instances::write_name(&row.declaration, &mut forward_edge).unwrap();
    for value in [row.num_params, row.data_params, 1, 1] {
        forward_edge.extend(value.to_le_bytes());
    }
    forward_edge.push(3); // The only expression node is an application.
    forward_edge.extend(0u32.to_le_bytes());
    forward_edge.extend(0u32.to_le_bytes()); // Both children refer to itself.
    assert_eq!(codec::decode(&forward_edge), Err(Error::Malformed));
}

#[test]
fn codec_round_trips_shared_nodes_literals_and_named_universes() {
    let (_, mut row) = fixture();
    let universe = Level::max(Level::one(), Level::param(n("u"))).unwrap();
    let shared = Expr::app(
        Expr::const_(n("polymorphic"), vec![universe.clone()]),
        Expr::sort(universe),
    );
    row.patterns = vec![
        Expr::app(shared.clone(), shared),
        Expr::app(
            c("natural"),
            Expr::lit(Literal::Nat(NatLit::from_limbs_le(vec![]))),
        ),
        Expr::app(
            c("natural"),
            Expr::lit(Literal::Nat(NatLit::from_limbs_le(vec![1, 2]))),
        ),
        Expr::app(c("string"), Expr::lit(Literal::Str("λ\n\0".to_owned()))),
    ];
    let encoded = codec::encode(&row).unwrap();
    assert_eq!(codec::decode(&encoded).unwrap(), row);
    assert_eq!(
        codec::encode(&codec::decode(&encoded).unwrap()).unwrap(),
        encoded
    );
}

#[test]
fn equal_patterns_are_written_alike_however_they_are_shared() {
    let (_, row) = fixture();
    let part = || Expr::app(c("f"), Expr::app(c("g"), Expr::bvar(0).unwrap()));
    let pair = |left: Expr, right: Expr| Expr::app(Expr::app(c("f"), left), right);
    let encoded = |pattern: Expr| {
        let row = GrindPattern {
            patterns: vec![pattern],
            ..row.clone()
        };
        let encoded = codec::encode(&row).unwrap();
        assert_eq!(codec::decode(&encoded).unwrap(), row);
        encoded
    };
    let one = part();
    assert_eq!(
        encoded(pair(one.clone(), one)),
        encoded(pair(part(), part()))
    );
}

#[test]
fn explicit_resource_bounds_remain_typed_and_do_not_publish() {
    let (env, row) = fixture();
    let too_many_parameters = GrindPattern {
        num_params: MAX_PARAMETERS + 1,
        ..row.clone()
    };
    assert_eq!(
        register(&env, &[too_many_parameters]).err(),
        Some(Error::Limit)
    );
    let too_many_patterns = GrindPattern {
        patterns: vec![row.patterns[0].clone(); MAX_PATTERNS + 1],
        ..row
    };
    assert_eq!(
        register(&env, &[too_many_patterns]).err(),
        Some(Error::Limit)
    );
    let oversized = env
        .register_extension(descriptor())
        .unwrap()
        .push_extension_entry(&journal_name(), vec![0; MAX_ENTRY_BYTES + 1])
        .unwrap();
    assert_eq!(read(&oversized), Err(Error::Limit));
    assert!(read(&env).unwrap().is_empty());
}

#[test]
fn constant_universe_argument_limit_is_symmetric() {
    let (_, mut row) = fixture();
    row.patterns = vec![Expr::const_(
        n("polymorphic"),
        vec![Level::zero(); codec::MAX_LEVEL_ARGUMENTS],
    )];
    let bytes = codec::encode(&row).unwrap();
    assert_eq!(codec::decode(&bytes).unwrap(), row);
    row.patterns = vec![Expr::const_(
        n("polymorphic"),
        vec![Level::zero(); codec::MAX_LEVEL_ARGUMENTS + 1],
    )];
    assert_eq!(codec::encode(&row), Err(Error::Limit));
}

#[test]
fn activation_keeps_only_the_exact_validated_prefix_and_its_cumulative_cost() {
    let (env, row) = fixture();
    let batch = std::slice::from_ref(&row);
    let mut activation = Activation::default();
    let first = activation.register(&env, batch).unwrap();
    let interleaved = register_fun_cc(&first, &n("g")).unwrap();
    let key = journal_name();
    let one = activation.prefix(&interleaved, &key).unwrap();
    assert!(one.remaining < MAX_STEPS);
    assert_eq!(one.bytes, codec::encode(&row).unwrap().len());

    // Equal length, same constants, unrelated allocation. A stale budget
    // here would silently bless the bad first row and publish a second.
    let sibling = env
        .register_extension(descriptor())
        .unwrap()
        .push_extension_entry(&key, vec![0])
        .unwrap();
    assert!(activation.prefix(&sibling, &key).is_none());
    assert_eq!(
        activation.register(&sibling, batch).err(),
        Some(Error::Malformed)
    );
    let second = activation.register(&interleaved, batch).unwrap();
    let both = activation.prefix(&second, &key).unwrap();
    assert_eq!(both.bytes, 2 * one.bytes);
    assert_eq!(MAX_STEPS - both.remaining, 2 * (MAX_STEPS - one.remaining));
    assert_eq!(read(&second).unwrap(), [row.clone(), row.clone()]);
    assert_eq!(read(&first).unwrap(), [row]);
}

#[test]
fn cumulative_registration_never_publishes_an_unreadable_journal() {
    let (env, row) = fixture();
    // Repeated expression handles share work during pre-encoding validation;
    // decoding reconstructs each pattern and must validate the full journal.
    let dense = GrindPattern {
        patterns: vec![row.patterns[0].clone(); MAX_PATTERNS],
        ..row
    };
    let admitted = register(&env, &vec![dense.clone(); 64]).unwrap();
    assert_eq!(read(&admitted).unwrap().len(), 64);
    let mut activation = Activation::default();
    let chunk = vec![dense.clone(); 128];
    let mut prefix = env.clone();
    for _ in 0..MAX_ROWS / chunk.len() {
        match activation.register(&prefix, &chunk) {
            Ok(next) => prefix = next,
            Err(Error::Limit) => break,
            Err(error) => panic!("unexpected registration error: {error}"),
        }
    }
    let count = read(&prefix).unwrap().len();
    assert!(count >= chunk.len() && count + chunk.len() < MAX_ROWS);
    assert_eq!(register(&prefix, &chunk).err(), Some(Error::Limit));
    assert_eq!(
        register(&env, &vec![dense; MAX_ROWS / 2]).err(),
        Some(Error::Limit)
    );
    assert!(read(&env).unwrap().is_empty());
}

#[test]
fn captured_journals_preserve_legacy_rows_and_wire_selection_metadata() {
    let (env, legacy) = fixture();
    let mut captured = legacy.clone();
    captured.captured = Some(CapturedPatterns {
        patterns: captured.patterns.clone(),
        symbols: vec![n("f")],
    });
    let first = codec::encode(&legacy).unwrap();
    let second = codec::encode(&captured).unwrap();
    assert!(first.starts_with(MAGIC));
    assert!(second.starts_with(CAPTURED_MAGIC));
    assert_eq!(codec::decode(&first).unwrap().captured, None);
    assert_eq!(codec::decode(&second).unwrap(), captured);
    let registered = register(&env, &[legacy.clone(), captured.clone(), legacy.clone()]).unwrap();
    assert_eq!(
        read(&registered).unwrap(),
        [legacy.clone(), captured, legacy]
    );

    // Wire gadgets are metadata, never declarations supplied to the kernel.
    let mut wire = read(&registered).unwrap().remove(1);
    let raw = Expr::app(Expr::app(c("g"), c("P")), Expr::bvar(1).unwrap());
    wire.patterns.push(raw);
    wire.captured.as_mut().unwrap().patterns.push(Expr::app(
        Expr::app(c("g"), mark_ground(c("P"))),
        wildcard(),
    ));
    wire.captured.as_mut().unwrap().symbols.push(n("g"));
    let bytes = codec::encode(&wire).unwrap();
    assert_eq!(codec::decode(&bytes).unwrap(), wire);
    assert!(!env.contains(&n("[grind_dontcare]")));
}

#[test]
fn captured_journals_reject_forged_annotations_symbols_and_witnesses() {
    let (env, row) = fixture();
    let valid = GrindPattern {
        captured: Some(CapturedPatterns {
            patterns: row.patterns.clone(),
            symbols: vec![n("f")],
        }),
        ..row
    };
    register(&env, std::slice::from_ref(&valid)).unwrap();
    let mut invalid = valid.clone();
    invalid.captured.as_mut().unwrap().symbols.clear();
    assert_eq!(register(&env, &[invalid]).err(), Some(Error::Malformed));
    let mut invalid = valid.clone();
    invalid.captured.as_mut().unwrap().symbols.push(n("f"));
    assert_eq!(register(&env, &[invalid]).err(), Some(Error::Malformed));
    let mut invalid = valid.clone();
    invalid.captured.as_mut().unwrap().patterns[0] = Expr::app(
        Expr::app(c("g"), Expr::bvar(2).unwrap()),
        Expr::bvar(1).unwrap(),
    );
    invalid.captured.as_mut().unwrap().symbols = vec![n("g")];
    assert_eq!(register(&env, &[invalid]).err(), Some(Error::Malformed));
    let mut invalid = valid.clone();
    invalid.captured.as_mut().unwrap().patterns[0] = Expr::app(
        Expr::app(c("f"), mark_ground(Expr::bvar(2).unwrap())),
        Expr::bvar(1).unwrap(),
    );
    assert_eq!(register(&env, &[invalid]).err(), Some(Error::Malformed));
    assert!(read(&env).unwrap().is_empty());
}
