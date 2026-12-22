//! Execution selectors must not turn a generated field into a metadata bypass.
use super::*;
use std::sync::OnceLock;

fn engine() -> &'static Engine {
    static ENGINE: OnceLock<Engine> = OnceLock::new();
    ENGINE.get_or_init(|| {
        let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
        Engine::with_source_seed(limits)
            .unwrap()
            .into_complete()
            .unwrap()
            .check_source_files(
                &[br#"
structure Projection (n : Nat) where
  value : Nat
def replacement (n : Nat) (r : Projection n) : Nat := n + r.value
class Weight (n : Nat) where
  weight : Nat
instance fiveWeight : Weight 5 := { weight := 42 }
structure ProjectionWitness (n : Nat) where
  property : n = n
  value : Nat
abbrev ProjectionAlias (n : Nat) : Type := ProjectionWitness n
structure ProjectionPredicate (p : Nat -> Prop) where
  value : Nat
  property : p value
"#],
                &KVMap::new(),
                SourceCheckLimits::new(limits),
            )
            .unwrap()
            .into_complete()
            .unwrap()
            .engine
    })
}
fn head() -> Expr {
    Expr::const_(name("Projection.value"), vec![])
}
fn args() -> [Expr; 2] {
    [
        nat::literal(5),
        Expr::app(
            Expr::app(Expr::const_(name("Projection.mk"), vec![]), nat::literal(5)),
            nat::literal(42),
        ),
    ]
}
#[test]
fn partial_projection_keeps_one_receiver_and_full_projection_is_idempotent() {
    let environment = engine().environment();
    let mut preparation = Preparation::new(environment, IngressLimits::default());
    let arguments = args();
    let partial = preparation
        .inline_generated_projection(&head(), &arguments[..1])
        .unwrap()
        .unwrap();
    assert!(matches!(partial.node(), ExprNode::Lam { body, .. }
        if matches!(body.node(), ExprNode::Proj { expr, .. } if matches!(expr.node(), ExprNode::BVar { idx: 0 }))));
    let complete = preparation
        .inline_generated_projection(&head(), &arguments)
        .unwrap()
        .unwrap();
    assert_eq!(
        complete,
        Expr::proj(name("Projection"), 0, arguments[1].clone())
    );
    assert!(
        preparation
            .inline_generated_projection(&complete, &[])
            .unwrap()
            .is_none()
    );
}
/// A class projection takes its structure instance-implicitly and stays an application:
/// inlined, `pure ()` and `(1.5 : Float)` left `inst.1` for an ingress that lowers class
/// methods only through the application.
#[test]
fn a_class_projection_is_not_inlined() {
    let environment = engine().environment();
    let mut preparation = Preparation::new(environment, IngressLimits::default());
    let head = Expr::const_(name("Weight.weight"), vec![]);
    let arguments = [nat::literal(5), Expr::const_(name("fiveWeight"), vec![])];
    assert_eq!(
        preparation
            .inline_generated_projection(&head, &arguments)
            .unwrap(),
        None
    );
}
#[test]
fn forwarded_nat_method_resolves_the_imported_homogeneous_dictionary() {
    let Some(library) = std::env::var_os("FLN_REFERENCE_LIB").map(std::path::PathBuf::from) else {
        assert!(std::env::var_os("FLN_REQUIRE_REFERENCE").is_none());
        eprintln!("SKIP: pinned Reference lib/lean is absent");
        return;
    };
    let path = library.join("Init/Prelude.olean");
    let decoded = crate::decode_olean_module_artifacts(
        &std::fs::read(&path).unwrap(),
        &std::fs::read(path.with_extension("olean.server")).unwrap(),
        &std::fs::read(path.with_extension("olean.private")).unwrap(),
        crate::OleanDecodeLimits::new(256 * 1024 * 1024),
    )
    .unwrap();
    let environment = decoded
        .constants
        .into_iter()
        .fold(Environment::new(), |env, info| env.add_decl(info).unwrap());
    let mut preparation = Preparation::new(&environment, IngressLimits::default());
    let c = |label| Expr::const_(name(label), vec![]);
    let operator = Expr::const_(name("HAdd.hAdd"), vec![Level::zero(); 3]);
    let dictionary = Expr::app(
        Expr::app(
            Expr::const_(name("instHAdd"), vec![Level::zero()]),
            c("Nat"),
        ),
        c("instAddNat"),
    );
    let args = [
        c("Nat"),
        c("Nat"),
        c("Nat"),
        dictionary,
        nat::literal(20),
        nat::literal(22),
    ];
    // The raw constants do not include the module extern journal. Without
    // that selection the recursive companion still owns execution.
    assert_eq!(
        preparation.forwarded_nat_method(&operator, &args).unwrap(),
        None
    );
    let environment = fln_elab::externs::register(
        &environment,
        &name("Nat.add"),
        vec![fln_elab::externs::ExternEntry::Standard {
            backend: name("all"),
            symbol: "lean_nat_add".into(),
        }],
    )
    .unwrap();
    let mut preparation = Preparation::new(&environment, IngressLimits::default());
    assert_eq!(preparation.instance_factory_value(&args[3]).unwrap(), None);
    let actual = preparation
        .inline_generated_projection(&operator, &args)
        .unwrap();
    let initialized = BTreeSet::from([name("Nat.add")]);
    let mut blocked = Preparation::new(&environment, IngressLimits::default())
        .with_runtime_initializers(&initialized);
    assert_eq!(
        blocked.forwarded_nat_method(&operator, &args).unwrap(),
        None
    );
    assert_eq!(
        actual,
        Some(Expr::app(
            Expr::app(c("Nat.add"), nat::literal(20)),
            nat::literal(22)
        ))
    );
}

#[test]
fn forwarded_nat_methods_preserve_operands_and_refuse_nontrivial_wrappers() {
    let environment = engine().environment();
    let nat = Expr::const_(name("Nat"), vec![]);
    let add = Expr::const_(name("Nat.add"), vec![]);
    let operator = Expr::const_(name("HAdd.hAdd"), vec![Level::zero(); 3]);
    let x = Expr::bvar(1).unwrap();
    let y = Expr::bvar(0).unwrap();
    let call = |f, a, b| Expr::app(Expr::app(f, a), b);
    let lambda = |body| Expr::lam(Name::anonymous(), nat.clone(), body, BinderInfo::Default);
    let args = |body| {
        let method = lambda(lambda(body));
        let dictionary = [nat.clone(), nat.clone(), nat.clone(), method]
            .into_iter()
            .fold(
                Expr::const_(name("HAdd.mk"), vec![Level::zero(); 3]),
                Expr::app,
            );
        [
            nat.clone(),
            nat.clone(),
            nat.clone(),
            dictionary,
            x.clone(),
            call(add.clone(), y.clone(), nat::literal(1)),
        ]
    };
    let good = args(call(add.clone(), x.clone(), y.clone()));
    let mut preparation = Preparation::new(environment, IngressLimits::default());
    assert_eq!(
        preparation.forwarded_nat_method(&operator, &good).unwrap(),
        Some(call(add.clone(), good[4].clone(), good[5].clone()))
    );
    for other in [
        call(add.clone(), y.clone(), x.clone()),
        call(add.clone(), x.clone(), x.clone()),
        call(add.clone(), x.clone(), nat::literal(0)),
        call(Expr::const_(name("Nat.sub"), vec![]), x.clone(), y.clone()),
    ] {
        assert_eq!(
            preparation
                .forwarded_nat_method(&operator, &args(other))
                .unwrap(),
            None
        );
    }
    for label in ["HAdd.hAdd", "HAdd.mk", "Nat.add"] {
        let initialized = BTreeSet::from([name(label)]);
        let mut blocked = Preparation::new(environment, IngressLimits::default())
            .with_runtime_initializers(&initialized);
        assert_eq!(
            blocked.forwarded_nat_method(&operator, &good).unwrap(),
            None,
            "{label}"
        );
    }
    let external = fln_elab::externs::register(
        environment,
        &name("HAdd.mk"),
        vec![fln_elab::externs::ExternEntry::Standard {
            backend: name("all"),
            symbol: "foreign_constructor".into(),
        }],
    )
    .unwrap();
    let mut blocked = Preparation::new(&external, IngressLimits::default());
    assert_eq!(
        blocked.forwarded_nat_method(&operator, &good).unwrap(),
        None
    );
    let mut limited = Preparation::new(
        environment,
        IngressLimits {
            max_nodes: 1,
            ..IngressLimits::default()
        },
    );
    assert!(
        limited
            .forwarded_nat_method(&operator, &good)
            .unwrap_err()
            .is_resource_exhaustion()
    );
}

#[test]
fn initialized_and_overridden_projections_never_inline_their_logical_body() {
    let environment = engine().environment();
    let initialized = BTreeSet::from([name("Projection.value")]);
    let mut preparation = Preparation::new(environment, IngressLimits::default())
        .with_runtime_initializers(&initialized);
    assert_eq!(
        preparation
            .inline_generated_projection(&head(), &args())
            .unwrap(),
        None
    );
    let overridden = fln_elab::implemented_by::register(
        environment,
        &name("Projection.value"),
        &name("replacement"),
    )
    .unwrap();
    let mut preparation = Preparation::new(&overridden, IngressLimits::default());
    assert_eq!(
        preparation
            .inline_generated_projection(&head(), &args())
            .unwrap(),
        None
    );
}
#[test]
fn unsupported_extern_and_corrupt_metadata_cannot_fall_back_to_projection_erasure() {
    let environment = engine().environment();
    let foreign = fln_elab::externs::register(
        environment,
        &name("Projection.value"),
        vec![fln_elab::externs::ExternEntry::Opaque],
    )
    .unwrap();
    let mut preparation = Preparation::new(&foreign, IngressLimits::default());
    assert!(matches!(
        preparation.inline_generated_projection(&head(), &args()),
        Err(IngressError::UnsupportedNode { .. })
    ));
    let overridden = fln_elab::implemented_by::register(
        environment,
        &name("Projection.value"),
        &name("replacement"),
    )
    .unwrap();
    let corrupt = overridden
        .push_extension_entry(
            &fln_elab::implemented_by::journal_name(),
            b"broken".to_vec(),
        )
        .unwrap();
    let mut preparation = Preparation::new(&corrupt, IngressLimits::default());
    assert!(matches!(
        preparation.inline_generated_projection(&head(), &args()),
        Err(IngressError::UnsupportedNode { .. })
    ));
}
#[test]
fn every_metered_prefix_stops_without_a_result_and_fresh_retry_is_identical() {
    let environment = engine().environment();
    let root = environment.logical_root(&KVMap::new());
    let mut full = Preparation::new(environment, IngressLimits::default());
    let expected = full.inline_generated_projection(&head(), &args()).unwrap();
    let required = full.visited;
    assert!(expected.is_some() && required > 1);
    for max_nodes in 0..required {
        let mut limited = Preparation::new(
            environment,
            IngressLimits {
                max_nodes,
                ..IngressLimits::default()
            },
        );
        assert!(
            matches!(
                limited.inline_generated_projection(&head(), &args()),
                Err(IngressError::ResourceLimit { .. })
            ),
            "limit {max_nodes}"
        );
    }
    let mut retry = Preparation::new(environment, IngressLimits::default());
    assert_eq!(
        retry.inline_generated_projection(&head(), &args()).unwrap(),
        expected
    );
    assert_eq!(retry.visited, required);
    assert_eq!(environment.logical_root(&KVMap::new()), root);
}

fn large_parameter() -> Expr {
    (0..2048).fold(nat::literal(0), |n, _| {
        Expr::app(Expr::const_(name("Nat.succ"), vec![]), n)
    })
}

#[test]
fn field_type_preserves_value_parameters_through_family_head_reductions() {
    let environment = engine().environment();
    let parameter = large_parameter();
    let nat = Expr::const_(name("Nat"), vec![]);
    let family = name("ProjectionWitness");
    let receiver = Expr::bvar(0).unwrap();
    let applied = |n| Expr::app(Expr::const_(family.clone(), vec![]), n);
    let expected = [nat.clone(), parameter.clone(), parameter.clone()]
        .into_iter()
        .fold(Expr::const_(name("Eq"), vec![Level::one()]), Expr::app);
    let sources = [
        applied(parameter.clone()),
        Expr::mdata(KVMap::new(), applied(parameter.clone())),
        Expr::app(
            Expr::const_(name("ProjectionAlias"), vec![]),
            parameter.clone(),
        ),
        Expr::app(
            Expr::lam(
                Name::anonymous(),
                nat.clone(),
                applied(receiver.clone()),
                BinderInfo::Default,
            ),
            parameter.clone(),
        ),
        Expr::let_e(
            Name::anonymous(),
            nat.clone(),
            parameter,
            applied(receiver.clone()),
            false,
        ),
    ];
    for source in sources {
        let mut preparation = Preparation::new(
            environment,
            IngressLimits {
                max_nodes: 512,
                ..IngressLimits::default()
            },
        );
        assert_eq!(
            preparation
                .original_projection_type(&source, &family, 0, &receiver)
                .unwrap(),
            Some(expected.clone())
        );
        assert_eq!(
            preparation
                .original_projection_type(&source, &family, 1, &receiver)
                .unwrap(),
            Some(nat.clone())
        );
    }
}

#[test]
fn field_type_preserves_subtype_predicates_without_normalizing_their_values() {
    let environment = engine().environment();
    let nat = Expr::const_(name("Nat"), vec![]);
    let receiver = Expr::bvar(0).unwrap();
    let equality = [nat.clone(), receiver.clone(), large_parameter()]
        .into_iter()
        .fold(Expr::const_(name("Eq"), vec![Level::one()]), Expr::app);
    let predicate = Expr::lam(
        Name::anonymous(),
        nat.clone(),
        equality,
        BinderInfo::Default,
    );
    let family = name("ProjectionPredicate");
    let source = Expr::app(Expr::const_(family.clone(), vec![]), predicate.clone());
    let expected = Expr::app(predicate, Expr::proj(family.clone(), 0, receiver.clone()));
    let mut preparation = Preparation::new(
        environment,
        IngressLimits {
            max_nodes: 512,
            ..IngressLimits::default()
        },
    );
    assert_eq!(
        preparation
            .original_projection_type(&source, &family, 0, &receiver)
            .unwrap(),
        Some(nat)
    );
    assert_eq!(
        preparation
            .original_projection_type(&source, &family, 1, &receiver)
            .unwrap(),
        Some(expected)
    );
    assert_eq!(
        preparation.original_projection_type(&source, &family, 2, &receiver),
        Err(unsupported(
            "projection field outside constructor telescope"
        ))
    );
}

#[test]
fn field_layout_erases_value_parameters_before_normalizing_the_receiver() {
    let environment = engine().environment();
    let nat = Expr::const_(name("Nat"), vec![]);
    let family = name("ProjectionWitness");
    let applied = |n| Expr::app(Expr::const_(family.clone(), vec![]), n);
    for source in [
        applied(nat::literal(0)),
        applied(large_parameter()),
        Expr::app(
            Expr::const_(name("ProjectionAlias"), vec![]),
            large_parameter(),
        ),
    ] {
        let mut preparation = Preparation::new(
            environment,
            IngressLimits {
                max_nodes: 4096,
                ..IngressLimits::default()
            },
        );
        let (shape, field) = preparation
            .projection_slot(&source, &family, 1)
            .unwrap()
            .unwrap();
        assert_eq!(field, nat);
        assert_eq!(
            shape.constructors[0].fields,
            vec![erased_type(), nat.clone()]
        );
        let (_, again) = preparation
            .projection_slot(&source, &shape.name, 1)
            .unwrap()
            .unwrap();
        assert_eq!(again, nat);
        assert!(matches!(
            preparation.projection_slot(&source, &name("Projection"), 1),
            Err(IngressError::UnsupportedNode {
                kind: "projection receiver family mismatch"
            })
        ));
        assert!(matches!(
            preparation.projection_slot(&source, &family, 2),
            Err(IngressError::UnsupportedNode {
                kind: "projection field outside constructor telescope"
            })
        ));
    }
}

#[test]
fn noncallable_class_projection_returns_none_without_evaluating_large_receiver() {
    let environment = engine().environment();
    let head = Expr::const_(name("Weight.weight"), vec![]);
    let arguments = [nat::literal(5), large_parameter()];
    let mut preparation = Preparation::new(
        environment,
        IngressLimits {
            max_nodes: 256,
            ..IngressLimits::default()
        },
    );
    assert_eq!(
        preparation
            .inline_generated_projection(&head, &arguments)
            .unwrap(),
        None
    );
    assert_eq!(
        preparation
            .inline_generated_projection_for_execution(&head, &arguments)
            .unwrap(),
        None
    );
    assert!(preparation.visited < 256, "{}", preparation.visited);
}
