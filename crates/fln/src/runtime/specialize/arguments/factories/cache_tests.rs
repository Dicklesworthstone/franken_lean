use super::*;

fn c(label: &str) -> Expr {
    Expr::const_(name(label), Vec::new())
}

fn call(label: &str, arguments: impl IntoIterator<Item = Expr>) -> Expr {
    application(c(label), arguments)
}

fn engine() -> Engine {
    let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
    Engine::with_source_seed(limits)
        .unwrap()
        .into_complete()
        .unwrap()
        .check_source_files(
            &[br#"
structure CacheDictionary where
  first : Nat
  second : Nat
def cacheFactory (n : Nat) : CacheDictionary := CacheDictionary.mk n n
def cacheRuntimeWork (n : Nat) : Nat := n + 1
inductive CacheTree where
  | leaf : Nat -> CacheTree
  | pair : CacheTree -> CacheTree -> CacheTree
def cacheLeafFactory (n : Nat) : CacheTree := CacheTree.leaf n
structure CacheLayer (A : Type) where
  first : A
  second : A
def cacheLayer (A : Type) (x : A) : CacheLayer A := { first := x, second := x }
"#],
            &KVMap::new(),
            SourceCheckLimits::new(limits),
        )
        .unwrap()
        .into_complete()
        .unwrap()
        .engine
}

#[test]
fn exact_closed_factory_reuse_is_metered_and_preserves_original_arguments() {
    let engine = engine();
    let root = engine.logical_root(&KVMap::new());
    let input = call("cacheFactory", [nat::literal(42)]);
    let original = input.clone();
    let expected = call("CacheDictionary.mk", [nat::literal(42), nat::literal(42)]);
    let mut preparation = Preparation::new(&engine.environment, IngressLimits::default());
    assert_eq!(
        preparation.instance_factory_value(&input).unwrap(),
        Some(expected.clone())
    );
    let work = preparation.visited;
    assert!(work > 1);
    assert_eq!(preparation.specializations.factory_values.len(), 1);
    preparation.limits.max_nodes = work + 1;
    // Independently rebuilt syntax has the same key; no pointer identity or
    // substitution of the caller's original specialization argument is used.
    assert_eq!(
        preparation
            .instance_factory_value(&call("cacheFactory", [nat::literal(42)]))
            .unwrap(),
        Some(expected)
    );
    assert_eq!(preparation.visited, work + 1);
    assert!(matches!(
        preparation.instance_factory_value(&input),
        Err(IngressError::ResourceLimit {
            resource: IngressResource::Nodes,
            limit,
            observed,
        }) if limit == work + 1 && observed == work + 2
    ));
    assert_eq!(input, original);
    assert!(preparation.specializations.instances.is_empty());
    assert!(preparation.specializations.definitions.is_empty());
    assert_eq!(engine.logical_root(&KVMap::new()), root);
}

#[test]
fn cached_factories_cannot_hide_changed_discarded_operands_or_open_inputs() {
    let engine = engine();
    let mut preparation = Preparation::new(&engine.environment, IngressLimits::default());
    let result = call("CacheDictionary.mk", [nat::literal(42), nat::literal(42)]);
    let ignoring = Expr::lam(
        name("ignored"),
        c("Nat"),
        result.clone(),
        BinderInfo::Default,
    );
    let inert = Expr::app(ignoring.clone(), nat::literal(0));
    assert_eq!(
        preparation.instance_factory_value(&inert).unwrap(),
        Some(result.clone())
    );
    let entries = preparation.specializations.factory_values.len();
    let computed = call("cacheRuntimeWork", [nat::literal(0)]);
    for input in [
        Expr::app(ignoring, computed.clone()),
        Expr::let_e(name("ignored"), c("Nat"), computed.clone(), result, false),
        call("CacheDictionary.mk", [nat::literal(42), computed]),
        call("cacheFactory", [Expr::bvar(0).unwrap()]),
        Expr::app(
            Expr::const_(name("cacheFactory"), vec![Level::one()]),
            nat::literal(42),
        ),
    ] {
        assert!(
            preparation
                .instance_factory_value(&input)
                .unwrap()
                .is_none()
        );
        assert!(
            !preparation
                .specializations
                .factory_values
                .contains_key(&input)
        );
    }
    assert_eq!(preparation.specializations.factory_values.len(), entries);
    let different = call("cacheFactory", [nat::literal(7)]);
    assert_eq!(
        preparation.instance_factory_value(&different).unwrap(),
        Some(call(
            "CacheDictionary.mk",
            [nat::literal(7), nat::literal(7)]
        ))
    );
    assert_eq!(
        preparation.specializations.factory_values.len(),
        entries + 1
    );
}

#[test]
fn unfinished_factory_evaluation_does_not_publish_and_can_retry() {
    let engine = engine();
    let input = call("cacheFactory", [nat::literal(42)]);
    let mut fresh = Preparation::new(&engine.environment, IngressLimits::default());
    let expected = fresh.instance_factory_value(&input).unwrap();
    let complete_work = fresh.visited;
    assert!(complete_work > 1);
    let mut limited = Preparation::new(
        &engine.environment,
        IngressLimits {
            max_nodes: complete_work - 1,
            ..IngressLimits::default()
        },
    );
    // Stop at the completed-result insertion, after the evaluator has done its
    // administrative work. An exhausted publication must not create a hit.
    assert!(matches!(
        limited.instance_factory_value(&input),
        Err(IngressError::ResourceLimit {
            resource: IngressResource::Nodes,
            limit,
            observed,
        }) if limit == complete_work - 1 && observed == complete_work
    ));
    assert!(limited.specializations.factory_values.is_empty());
    limited.limits = IngressLimits::default();
    assert_eq!(limited.instance_factory_value(&input).unwrap(), expected);
    assert_eq!(limited.specializations.factory_values.len(), 1);
}

fn nested_factory(value: Expr, depth: usize) -> (Expr, Expr, Expr) {
    let mut type_ = c("Nat");
    let mut input = value.clone();
    let mut expected = value;
    for _ in 0..depth {
        input = call("cacheLayer", [type_.clone(), input]);
        expected = call("CacheLayer.mk", [type_.clone(), expected.clone(), expected]);
        type_ = call("CacheLayer", [type_]);
    }
    (input, expected, type_)
}

#[test]
fn nested_factories_reuse_completed_operands_with_bounded_work() {
    let engine = engine();
    let root = engine.logical_root(&KVMap::new());
    // Each source-admitted factory duplicates an inert dictionary. Without
    // local reuse, beta reduction makes the evaluator validate the same tree
    // twice at every layer, even though every operand was already checked.
    for (leaf, scoped) in [
        (nat::literal(42), false),
        (nat::literal(42), true),
        (Expr::bvar(0).unwrap(), true),
        (Expr::bvar(3).unwrap(), true),
    ] {
        let (input, expected, _) = nested_factory(leaf, 16);
        let original = input.clone();
        let mut preparation = Preparation::new(
            &engine.environment,
            IngressLimits {
                max_nodes: 20_000,
                ..IngressLimits::default()
            },
        );
        let result = if scoped {
            preparation.scoped_instance_factory_value(&input)
        } else {
            preparation.instance_factory_value(&input)
        };
        assert_eq!(result.unwrap(), Some(expected));
        assert_eq!(input, original);
        if scoped {
            assert!(preparation.specializations.factory_values.is_empty());
        }
        assert!(preparation.specializations.instances.is_empty());
        assert!(preparation.specializations.definitions.is_empty());
    }
    assert_eq!(engine.logical_root(&KVMap::new()), root);
}

#[test]
fn scoped_factory_reuse_has_identical_fuel_for_shared_and_rebuilt_syntax() {
    let engine = engine();
    let (operand, result, type_) = nested_factory(Expr::bvar(2).unwrap(), 8);
    let shared = call("CacheLayer.mk", [type_.clone(), operand.clone(), operand]);
    let rebuilt = call(
        "CacheLayer.mk",
        [
            type_.clone(),
            nested_factory(Expr::bvar(2).unwrap(), 8).0,
            nested_factory(Expr::bvar(2).unwrap(), 8).0,
        ],
    );
    let expected = call("CacheLayer.mk", [type_, result.clone(), result]);
    for budget in [0, 64, 1_000, 20_000] {
        let limits = IngressLimits {
            max_nodes: budget,
            ..IngressLimits::default()
        };
        let mut left = Preparation::new(&engine.environment, limits);
        let mut right = Preparation::new(&engine.environment, limits);
        let left_result = left.scoped_instance_factory_value(&shared);
        let right_result = right.scoped_instance_factory_value(&rebuilt);
        assert_eq!(left_result, right_result);
        assert_eq!(left.visited, right.visited);
        if budget == 20_000 {
            assert_eq!(left_result.unwrap(), Some(expected.clone()));
        }
        assert!(left.specializations.factory_values.is_empty());
        assert!(right.specializations.factory_values.is_empty());
    }
}

#[test]
fn local_factory_reuse_keeps_different_captures_and_computed_siblings_distinct() {
    let engine = engine();
    let mut preparation = Preparation::new(&engine.environment, IngressLimits::default());
    let (first, first_value, type_) = nested_factory(Expr::bvar(0).unwrap(), 8);
    let (second, second_value, _) = nested_factory(Expr::bvar(1).unwrap(), 8);
    let input = call("CacheLayer.mk", [type_.clone(), first.clone(), second]);
    assert_eq!(
        preparation.scoped_instance_factory_value(&input).unwrap(),
        Some(call(
            "CacheLayer.mk",
            [type_.clone(), first_value, second_value]
        ))
    );

    // The first field populates the invocation-local table. The second has
    // the same returned dictionary but a computed initializer; its complete
    // syntax differs, and reusing the first result must not erase that work.
    let computed = Expr::let_e(
        name("unused"),
        c("Nat"),
        call("cacheRuntimeWork", [nat::literal(0)]),
        first.clone(),
        false,
    );
    let input = call("CacheLayer.mk", [type_, first, computed]);
    assert!(
        preparation
            .scoped_instance_factory_value(&input)
            .unwrap()
            .is_none()
    );
    assert!(preparation.specializations.factory_values.is_empty());
    assert!(preparation.specializations.instances.is_empty());
    assert!(preparation.specializations.definitions.is_empty());
}

#[test]
fn interrupted_scoped_factory_evaluation_can_retry_without_publishing_partial_values() {
    let engine = engine();
    let (input, expected, _) = nested_factory(Expr::bvar(1).unwrap(), 8);
    let mut complete = Preparation::new(&engine.environment, IngressLimits::default());
    assert_eq!(
        complete.scoped_instance_factory_value(&input).unwrap(),
        Some(expected.clone())
    );
    let limit = complete.visited / 2;
    assert!(limit > 0);
    let mut limited = Preparation::new(
        &engine.environment,
        IngressLimits {
            max_nodes: limit,
            ..IngressLimits::default()
        },
    );
    assert!(matches!(
        limited.scoped_instance_factory_value(&input),
        Err(IngressError::ResourceLimit {
            resource: IngressResource::Nodes,
            limit: actual,
            observed,
        }) if actual == limit && observed == limit + 1
    ));
    assert!(limited.specializations.factory_values.is_empty());
    assert!(limited.specializations.instances.is_empty());
    assert!(limited.specializations.definitions.is_empty());

    limited.limits = IngressLimits::default();
    assert_eq!(
        limited.scoped_instance_factory_value(&input).unwrap(),
        Some(expected)
    );
    assert!(limited.specializations.factory_values.is_empty());
}

#[test]
fn shared_factory_subterms_fit_the_bound_for_completed_administrative_work() {
    fn tree(mut leaf: Expr) -> Expr {
        for _ in 0..25 {
            leaf = call("CacheTree.pair", [leaf.clone(), leaf]);
        }
        leaf
    }
    let engine = engine();
    let root = engine.logical_root(&KVMap::new());
    let source = tree(call("cacheLeafFactory", [nat::literal(42)]));
    let separate = call(
        "CacheTree.pair",
        [
            tree(call("cacheLeafFactory", [nat::literal(42)])),
            tree(call("cacheLeafFactory", [nat::literal(42)])),
        ],
    );
    let shared = call("CacheTree.pair", [source.clone(), source]);
    let expected = tree(call("CacheTree.leaf", [nat::literal(42)]));
    let expected = call("CacheTree.pair", [expected.clone(), expected]);
    let limits = IngressLimits {
        max_nodes: 2048,
        ..IngressLimits::default()
    };
    let mut left = Preparation::new(&engine.environment, limits);
    let mut right = Preparation::new(&engine.environment, limits);
    assert_eq!(
        left.instance_factory_value(&shared).unwrap(),
        Some(expected.clone())
    );
    assert_eq!(
        right.instance_factory_value(&separate).unwrap(),
        Some(expected)
    );
    assert_eq!(left.visited, right.visited);
    assert_eq!(engine.logical_root(&KVMap::new()), root);

    let mut limited = Preparation::new(
        &engine.environment,
        IngressLimits {
            max_nodes: 32,
            ..IngressLimits::default()
        },
    );
    assert!(matches!(
        limited.instance_factory_value(&separate),
        Err(IngressError::ResourceLimit {
            resource: IngressResource::Nodes,
            limit: 32,
            observed: 33
        })
    ));
    assert!(limited.specializations.factory_values.is_empty());
}

#[test]
fn local_factory_reuse_keeps_unselected_computations_and_callers_separate() {
    let engine = engine();
    let branch = call("cacheLeafFactory", [Expr::bvar(0).unwrap()]);
    let input = call("CacheTree.pair", [branch.clone(), branch]);
    let expected_branch = call("CacheTree.leaf", [Expr::bvar(0).unwrap()]);
    let expected = call("CacheTree.pair", [expected_branch.clone(), expected_branch]);
    let mut preparation = Preparation::new(&engine.environment, IngressLimits::default());
    assert_eq!(
        preparation.scoped_instance_factory_value(&input).unwrap(),
        Some(expected)
    );
    assert!(preparation.specializations.factory_values.is_empty());
    assert!(
        preparation
            .instance_factory_value(&input)
            .unwrap()
            .is_none()
    );
    let before = preparation.visited;
    assert!(
        preparation
            .scoped_instance_factory_value(&input)
            .unwrap()
            .is_some()
    );
    assert!(
        preparation.visited > before + 1,
        "caller-relative factory results cannot be reused across invocations"
    );
    let shared = call("cacheLeafFactory", [nat::literal(42)]);
    let computed = call(
        "cacheLeafFactory",
        [call("cacheRuntimeWork", [nat::literal(0)])],
    );
    let input = call(
        "CacheTree.pair",
        [
            shared.clone(),
            call("CacheTree.pair", [shared, computed.clone()]),
        ],
    );
    assert!(
        preparation
            .instance_factory_value(&input)
            .unwrap()
            .is_none()
    );
    assert!(
        !preparation
            .specializations
            .factory_values
            .contains_key(&input)
    );

    // Completed closed subexpressions inside a successful scoped evaluation
    // publish into `scoped_factory_values` (never `factory_values`) and reuse
    // in one visit on later scoped queries, while failed/None runs publish none.
    let closed_leaf = call("cacheLeafFactory", [nat::literal(99)]);
    let open_pair = call(
        "CacheTree.pair",
        [
            closed_leaf.clone(),
            call("cacheLeafFactory", [Expr::bvar(0).unwrap()]),
        ],
    );
    let mut scoped = Preparation::new(&engine.environment, IngressLimits::default());
    assert!(
        scoped
            .scoped_instance_factory_value(&open_pair)
            .unwrap()
            .is_some()
    );
    assert!(scoped.specializations.factory_values.is_empty());
    assert!(
        scoped
            .specializations
            .scoped_factory_values
            .contains_key(&closed_leaf)
    );
    let before = scoped.visited;
    assert_eq!(
        scoped.scoped_instance_factory_value(&closed_leaf).unwrap(),
        Some(call("CacheTree.leaf", [nat::literal(99)]))
    );
    assert_eq!(scoped.visited, before + 1);

    // A scoped evaluation that returns `None` due to a computed sibling must
    // not publish any completed closed subexpression.
    let mut rejected = Preparation::new(&engine.environment, IngressLimits::default());
    let mixed = call("CacheTree.pair", [closed_leaf.clone(), computed]);
    assert!(
        rejected
            .scoped_instance_factory_value(&mixed)
            .unwrap()
            .is_none()
    );
    assert!(
        !rejected
            .specializations
            .scoped_factory_values
            .contains_key(&closed_leaf)
    );
}

/// A prepared body spells its static arguments as values with reduced types, so a recursive call
/// in it names the same specialization by other syntax. Arguments that differ in value or in type
/// still get their own.
#[test]
fn another_spelling_of_a_static_argument_is_the_same_specialization() {
    let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
    let engine = Engine::with_source_seed(limits)
        .unwrap()
        .into_complete()
        .unwrap()
        .check_source_files(
            &[br#"
def Plain (A : Type) : Type := A
class Stepper where
  step : Nat -> Nat
def steps : Stepper := Stepper.mk (fun (x : Plain Nat) => Nat.succ x)
def twice [s : Stepper] (n : Nat) : Nat := Stepper.step (Stepper.step n)
def keep (A : Type) (x : A) : A := x
"#],
            &KVMap::new(),
            SourceCheckLimits::new(limits),
        )
        .unwrap()
        .into_complete()
        .unwrap()
        .engine;
    let stepper = |body: Expr| {
        call(
            "Stepper.mk",
            [Expr::lam(name("x"), c("Nat"), body, BinderInfo::Default)],
        )
    };
    let argument = || Expr::bvar(0).unwrap();
    let mut preparation = Preparation::new(&engine.environment, IngressLimits::default());
    let mut head = |function: &str, argument: Expr| {
        let call = preparation
            .specialize_call(&c(function), &[argument, nat::literal(40)])
            .unwrap()
            .unwrap();
        let head = preparation.spine(&call).unwrap().0;
        (head, preparation.specializations.definitions.len())
    };
    let (named, _) = head("twice", c("steps"));
    let written_out = stepper(call("Nat.succ", [argument()]));
    assert_eq!(head("twice", written_out.clone()), (named.clone(), 1));
    assert_eq!(head("twice", written_out), (named.clone(), 1));
    let (other, count) = head("twice", stepper(argument()));
    assert_ne!(other, named, "a different value is a different function");
    assert_eq!(count, 2);

    let (alias, _) = head("keep", call("Plain", [c("Nat")]));
    assert_eq!(head("keep", c("Nat")), (alias.clone(), 3));
    let nested = call("Plain", [call("Plain", [c("Nat")])]);
    assert_eq!(head("keep", nested), (alias.clone(), 3));
    let (text, count) = head("keep", c("String"));
    assert_ne!(text, alias, "a different type is a different function");
    assert_eq!(count, 4);
    // The origin of a specialization is read back from this table: one row each.
    assert_eq!(preparation.specializations.instances.len(), 4);
}
