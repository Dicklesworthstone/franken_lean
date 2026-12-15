use super::*;
use fln_env::constants::{ConstantVal, DefinitionSafety, OpaqueVal, ReducibilityHints};

fn c(label: &str) -> Expr {
    Expr::const_(name(label), Vec::new())
}

fn b(index: u32) -> Expr {
    Expr::bvar(index).unwrap()
}

fn app(head: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(head, Expr::app)
}

fn vector(element: Expr, index: Expr) -> Expr {
    app(c("CacheVec"), [element, index])
}

fn engine() -> &'static Engine {
    static ENGINE: std::sync::OnceLock<Engine> = std::sync::OnceLock::new();
    ENGINE.get_or_init(|| {
        let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
        let mut engine = Engine::with_source_seed(limits)
            .unwrap()
            .into_complete()
            .unwrap()
            .check_source_files(
                &[br#"
inductive CacheVec (A : Type) : Nat -> Type where
  | nil : CacheVec A 0
  | cons (n : Nat) (head : A) (tail : CacheVec A n) : CacheVec A (Nat.succ n)
def cacheIndexAlias (A : Type) (n : Nat) : Type := CacheVec A n
class CacheGet (C A : Type) (valid : C -> Nat -> Prop) where
  get : (xs : C) -> (i : Nat) -> valid xs i -> A
  unused : Nat
structure CachePayload where
  flag : Bool
  value : if flag then Nat else String
inductive CacheBad where
  | mk (callback : Nat -> CacheBad) (payload : CachePayload)
"#],
                &KVMap::new(),
                SourceCheckLimits::new(limits),
            )
            .unwrap()
            .into_complete()
            .unwrap()
            .engine;

        // Partial source authoring is a separate frontend boundary. Admit
        // both checked halves directly so the erased index still contains
        // a genuinely nonreturning native computation.
        let logical = name("cacheIndexLoop");
        let executable = Name::str(logical.clone(), "_unsafe_rec");
        let type_ = Expr::forall_e(name("n"), c("Nat"), c("Nat"), BinderInfo::Default);
        for declaration in [
            Declaration::Opaque(OpaqueVal {
                base: ConstantVal {
                    name: logical.clone(),
                    level_params: vec![],
                    type_: type_.clone(),
                },
                value: Expr::lam(name("n"), c("Nat"), nat::literal(0), BinderInfo::Default),
                is_unsafe: false,
                all: vec![logical],
            }),
            Declaration::Mutual(vec![DefinitionVal {
                base: ConstantVal {
                    name: executable.clone(),
                    level_params: vec![],
                    type_,
                },
                value: Expr::lam(
                    name("n"),
                    c("Nat"),
                    Expr::app(Expr::const_(executable.clone(), vec![]), b(0)),
                    BinderInfo::Default,
                ),
                hints: ReducibilityHints::Opaque,
                safety: DefinitionSafety::Partial,
                all: vec![executable],
            }]),
        ] {
            engine = engine
                .admit_declaration(declaration, &KVMap::new(), limits)
                .unwrap()
                .into_complete()
                .unwrap()
                .engine;
        }
        engine
    })
}

fn nodes_error<T>(result: Result<T, IngressError>, limit: usize) {
    assert_eq!(
        result.err(),
        Some(IngressError::ResourceLimit {
            resource: IngressResource::Nodes,
            limit,
            observed: limit + 1,
        })
    );
}

#[test]
fn universe_syntax_needs_one_visit_and_no_cache_row() {
    let environment = Environment::new();
    for level in [Level::zero(), Level::one()] {
        let source = Expr::sort(level);
        let mut preparation = Preparation::new(
            &environment,
            IngressLimits {
                max_nodes: 1,
                max_context_depth: 0,
                max_application_args: 0,
                ..IngressLimits::default()
            },
        );
        assert_eq!(preparation.erase_data_indices(&source).unwrap(), source);
        assert_eq!(preparation.visited, 1);
        assert!(preparation.specializations.index_types.entries.is_empty());
        nodes_error(preparation.erase_data_indices(&source), 1);
    }
}

#[test]
fn unchanged_deep_types_retain_allocation_sharing_and_bounded_work() {
    // Source admission uses its normal stack; only the heap-backed runtime
    // traversal and destruction run on the deliberately small worker stack.
    let engine = engine();
    std::thread::Builder::new()
        .stack_size(128 * 1024)
        .spawn(move || {
            let depth = 2_048;
            let budget = depth * 32 + 128;
            let domain = c("Nat");
            let family = c("CacheVec");
            let binder = name("kept");
            let mut telescope = domain.clone();
            let mut type_function = domain.clone();
            let mut data = domain.clone();
            for _ in 0..depth {
                telescope = Expr::forall_e(
                    binder.clone(),
                    domain.clone(),
                    telescope,
                    BinderInfo::Default,
                );
                type_function = Expr::lam(
                    binder.clone(),
                    domain.clone(),
                    type_function,
                    BinderInfo::Default,
                );
                // The index has already been erased, as in a runtime layout
                // key. Head normalization still rebuilds this one-argument
                // spine unless erasure preserves the original allocation.
                data = Expr::app(family.clone(), data);
            }
            for source in [telescope, type_function, data] {
                let mut preparation = Preparation::new(
                    &engine.environment,
                    IngressLimits {
                        max_nodes: budget,
                        ..IngressLimits::default()
                    },
                );
                let result = preparation.erase_data_indices(&source).unwrap();
                // A visit bound alone misses uncharged equality work. Sharing
                // proves that equal suffixes were not rebuilt at every level.
                assert_eq!(result.allocation_identity(), source.allocation_identity());
                let needed = preparation.visited;
                let mut limited = Preparation::new(
                    &engine.environment,
                    IngressLimits {
                        max_nodes: needed - 1,
                        ..IngressLimits::default()
                    },
                );
                nodes_error(limited.erase_data_indices(&source), needed - 1);
                assert!(limited.specializations.index_types.entries.is_empty());
                limited.limits.max_nodes = budget * 2 + 1;
                let retried = limited.erase_data_indices(&source).unwrap();
                assert_eq!(retried.allocation_identity(), source.allocation_identity());
                let before = limited.visited;
                let cached = limited.erase_data_indices(&source).unwrap();
                assert_eq!(cached.allocation_identity(), source.allocation_identity());
                assert_eq!(limited.visited, before + 1);
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn completed_exact_types_reuse_results_without_conflating_static_arguments_or_running_indices() {
    let engine = engine();
    let root = engine.logical_root(&KVMap::new());
    let mut preparation = Preparation::new(&engine.environment, IngressLimits::default());
    let nat_vector = Expr::app(c("CacheVec"), c("Nat"));
    let string_vector = Expr::app(c("CacheVec"), c("String"));
    let zero = vector(c("Nat"), nat::literal(0));
    let cases = [
        (zero.clone(), nat_vector.clone()),
        (vector(c("Nat"), nat::literal(42)), nat_vector.clone()),
        (vector(c("String"), nat::literal(0)), string_vector),
        (
            vector(c("Nat"), Expr::app(c("cacheIndexLoop"), nat::literal(0))),
            nat_vector.clone(),
        ),
        (Expr::mdata(KVMap::new(), zero), nat_vector.clone()),
        (
            Expr::forall_e(name("kept"), c("Nat"), nat_vector, BinderInfo::Implicit),
            Expr::forall_e(
                name("kept"),
                c("Nat"),
                Expr::app(c("CacheVec"), c("Nat")),
                BinderInfo::Implicit,
            ),
        ),
    ];
    for (source, expected) in &cases {
        let original = source.clone();
        assert_eq!(preparation.erase_data_indices(source).unwrap(), *expected);
        assert_eq!(*source, original);
        assert!(
            preparation
                .specializations
                .index_types
                .entries
                .contains_key(source)
        );
    }
    assert_eq!(
        preparation.specializations.index_types.entries.len(),
        cases.len()
    );
    for (source, expected) in &cases {
        let before = preparation.visited;
        assert_eq!(preparation.erase_data_indices(source).unwrap(), *expected);
        assert_eq!(preparation.visited, before + 1);
    }
    assert_eq!(engine.logical_root(&KVMap::new()), root);
}

#[test]
fn open_inputs_and_results_do_not_publish_closed_type_evidence() {
    let engine = engine();
    let mut preparation = Preparation::new(&engine.environment, IngressLimits::default());
    let open_element = vector(b(0), nat::literal(7));
    let open_index = vector(c("Nat"), b(0));
    for (source, expected) in [
        (open_element, Expr::app(c("CacheVec"), b(0))),
        (open_index, Expr::app(c("CacheVec"), c("Nat"))),
    ] {
        assert!(!specialize::closed(&source));
        assert_eq!(preparation.erase_data_indices(&source).unwrap(), expected);
        assert!(
            !preparation
                .specializations
                .index_types
                .entries
                .contains_key(&source)
        );
        // Re-evaluating the same exact open syntax reuses `open_entries` in
        // one charged visit without ever polluting closed `entries`.
        assert!(
            preparation
                .specializations
                .index_types
                .open_entries
                .contains_key(&source)
        );
        let before = preparation.visited;
        assert_eq!(preparation.erase_data_indices(&source).unwrap(), expected);
        assert_eq!(preparation.visited, before + 1);
    }
    assert!(preparation.specializations.index_types.entries.is_empty());

    // Changing limits invalidates an `open_entries` hit and recomputes cleanly.
    let open_sample = vector(c("Nat"), b(0));
    preparation.limits.max_application_args =
        preparation.limits.max_application_args.saturating_sub(1);
    let before = preparation.visited;
    assert_eq!(
        preparation.erase_data_indices(&open_sample).unwrap(),
        Expr::app(c("CacheVec"), c("Nat"))
    );
    assert!(preparation.visited > before + 1);
    assert!(preparation.specializations.index_types.entries.is_empty());

    // Combined closed + open entries obey `max_nodes`.
    let mut bounded = Preparation::new(
        &engine.environment,
        IngressLimits {
            max_nodes: 2048,
            ..IngressLimits::default()
        },
    );
    let first_open = vector(b(0), nat::literal(1));
    assert_eq!(
        bounded.erase_data_indices(&first_open).unwrap(),
        Expr::app(c("CacheVec"), b(0))
    );
    assert_eq!(bounded.specializations.index_types.open_entries.len(), 1);
    let second_open = vector(b(1), nat::literal(2));
    // Lower limit to 1 after filling 1 entry -> attempting to remember a second
    // distinct open entry refuses cleanly without exceeding `max_nodes`.
    bounded.limits.max_nodes = 1;
    assert!(matches!(
        bounded.erase_data_indices(&second_open),
        Err(IngressError::ResourceLimit {
            resource: IngressResource::Nodes,
            ..
        })
    ));
    assert_eq!(bounded.specializations.index_types.open_entries.len(), 1);
}

#[test]
fn nested_index_erasure_closes_later_predicate_domains_before_layout_selection() {
    let engine = engine();
    let root = engine.logical_root(&KVMap::new());
    let mut preparation = Preparation::new(&engine.environment, IngressLimits::default());
    let dictionary = |element| {
        let container = vector(element, b(0));
        let predicate = Expr::lam(
            name("xs"),
            container.clone(),
            Expr::lam(
                name("i"),
                c("Nat"),
                app(
                    Expr::const_(name("Eq"), vec![Level::one()]),
                    [c("Nat"), b(2), b(2)],
                ),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        app(c("CacheGet"), [container, c("Nat"), predicate])
    };
    let source = dictionary(c("Nat"));
    assert!(source.has_loose_bvars());
    let erased = preparation.erase_data_indices(&source).unwrap();
    assert!(!erased.has_loose_bvars(), "{erased:?}");
    assert!(!erased.has_fvar());
    assert_eq!(preparation.erase_data_indices(&erased).unwrap(), erased);
    assert_eq!(
        preparation.value_type(&source).unwrap(),
        Some(ValueType::Constructor)
    );
    // A real runtime type parameter cannot acquire a guessed carrier through
    // the same retry. Only the family's proved uniform indices disappear.
    let unknown = app(c("CacheGet"), [b(0), c("Nat"), b(1)]);
    assert!(
        preparation
            .erase_data_indices(&unknown)
            .unwrap()
            .has_loose_bvars()
    );
    assert_eq!(preparation.value_type(&unknown).unwrap(), None);
    // Closing a predicate is not evidence for the carrier's layout. A real
    // checked record whose payload type varies with a stored Bool still
    // cannot inhabit a uniform container, even after this same retry closes
    // its index-dependent predicate.
    let nonuniform = dictionary(c("CachePayload"));
    assert!(
        !preparation
            .erase_data_indices(&nonuniform)
            .unwrap()
            .has_loose_bvars()
    );
    assert_eq!(preparation.value_type(&nonuniform).unwrap(), None);
    assert_eq!(engine.logical_root(&KVMap::new()), root);
}

#[test]
fn canonical_definition_and_native_carrier_generations_invalidate_completed_results() {
    let engine = engine();
    let mut preparation = Preparation::new(&engine.environment, IngressLimits::default());
    let future = Expr::const_(Name::num(name("_fln_runtime_specialization"), 0), vec![]);
    let source = Expr::app(future.clone(), nat::literal(7));
    assert_eq!(preparation.erase_data_indices(&source).unwrap(), source);
    assert_eq!(
        preparation.specializations.index_types.entries[&source]
            .generation
            .definitions,
        0
    );
    assert_eq!(
        preparation
            .specialize_call(&c("cacheIndexAlias"), &[c("Nat")])
            .unwrap()
            .unwrap(),
        future
    );
    let expected = Expr::app(c("CacheVec"), c("Nat"));
    assert_eq!(preparation.erase_data_indices(&source).unwrap(), expected);
    assert_eq!(
        preparation.specializations.index_types.entries[&source]
            .generation
            .definitions,
        1
    );

    // Native contract owners can register scalar carrier descriptions later
    // in preparation. This private metadata fixture checks invalidation, not
    // source or native-operation authorization.
    preparation.value_types.native.insert(
        c("_fln_test_index_scalar"),
        (ValueType::Bool, CallableResultOwnership::Scalar),
    );
    let before = preparation.visited;
    assert_eq!(preparation.erase_data_indices(&source).unwrap(), expected);
    assert!(preparation.visited > before + 1);
    assert_eq!(
        preparation.specializations.index_types.entries[&source]
            .generation
            .native,
        1
    );
    let before = preparation.visited;
    assert_eq!(preparation.erase_data_indices(&source).unwrap(), expected);
    assert_eq!(preparation.visited, before + 1);
}

#[test]
fn cached_erasure_preserves_tighter_application_and_telescope_limits() {
    let engine = engine();
    let mut preparation = Preparation::new(&engine.environment, IngressLimits::default());
    let source = vector(c("Nat"), nat::literal(99));
    let expected = preparation.erase_data_indices(&source).unwrap();
    preparation.limits.max_application_args = 1;
    assert_eq!(
        preparation.erase_data_indices(&source),
        Err(IngressError::ResourceLimit {
            resource: IngressResource::ApplicationArguments,
            limit: 1,
            observed: 2,
        })
    );
    preparation.limits.max_application_args = IngressLimits::default().max_application_args;
    preparation.limits.max_context_depth = 0;
    assert_eq!(
        preparation.erase_data_indices(&source),
        Err(IngressError::ResourceLimit {
            resource: IngressResource::ProgramTables,
            limit: 0,
            observed: 1,
        })
    );
    preparation.limits.max_context_depth = IngressLimits::default().max_context_depth;
    assert_eq!(preparation.erase_data_indices(&source).unwrap(), expected);
}

#[test]
fn failed_computations_and_bounded_insertions_remain_retryable() {
    let engine = engine();
    let source = vector(c("Nat"), nat::literal(42));
    let mut baseline = Preparation::new(&engine.environment, IngressLimits::default());
    let expected = baseline.erase_data_indices(&source).unwrap();
    let needed = baseline.visited;
    let mut preparation = Preparation::new(
        &engine.environment,
        IngressLimits {
            max_nodes: needed - 1,
            ..IngressLimits::default()
        },
    );
    nodes_error(preparation.erase_data_indices(&source), needed - 1);
    assert!(preparation.specializations.index_types.entries.is_empty());
    preparation.limits.max_nodes = IngressLimits::default().max_nodes;
    assert_eq!(preparation.erase_data_indices(&source).unwrap(), expected);
    let before = preparation.visited;
    preparation.limits.max_nodes = before + 1;
    assert_eq!(preparation.erase_data_indices(&source).unwrap(), expected);
    assert_eq!(preparation.visited, before + 1);
    nodes_error(preparation.erase_data_indices(&source), before + 1);

    let entry = |definitions| Entry {
        generation: Generation {
            definitions,
            native: 0,
        },
        limits: Limits::from(IngressLimits::default()),
        result: expected.clone(),
    };
    let mut store = Store::default();
    store.remember(source.clone(), entry(0), 1).unwrap();
    nodes_error(store.remember(c("anotherKey"), entry(0), 1), 1);
    assert_eq!(store.entries.len(), 1);
    store.remember(source.clone(), entry(1), 1).unwrap();
    assert_eq!(store.entries.len(), 1);
    assert_eq!(store.entries[&source].generation.definitions, 1);
}

#[test]
fn completed_type_syntax_survives_unrelated_layout_rollback() {
    let engine = engine();
    let root = engine.logical_root(&KVMap::new());
    let mut preparation = Preparation::new(&engine.environment, IngressLimits::default());
    let source = vector(c("Nat"), nat::literal(42));
    let expected = preparation.erase_data_indices(&source).unwrap();
    let interfaces = preparation.interfaces.len();
    let constructors = preparation.constructors.len();
    assert_eq!(preparation.value_type(&c("CacheBad")).unwrap(), None);
    assert_eq!(preparation.interfaces.len(), interfaces);
    assert_eq!(preparation.constructors.len(), constructors);
    assert!(!preparation.value_types.records.contains(&c("CacheBad")));
    assert!(
        preparation.value_types.closures.values().all(
            |value| matches!(value, ValueType::Closure(id) if (id.get() as usize) < interfaces)
        )
    );
    let before = preparation.visited;
    assert_eq!(preparation.erase_data_indices(&source).unwrap(), expected);
    assert_eq!(preparation.visited, before + 1);
    assert_eq!(engine.logical_root(&KVMap::new()), root);
}
