use super::*;
use fln_env::constants::ReducibilityHints;

fn c(label: &str) -> Expr {
    Expr::const_(name(label), Vec::new())
}

fn arrow(domain: Expr, result: Expr) -> Expr {
    Expr::forall_e(Name::anonymous(), domain, result, BinderInfo::Default)
}

fn engine() -> Engine {
    let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
    Engine::with_source_seed(limits)
        .unwrap()
        .into_complete()
        .unwrap()
        .check_source_files(
            &[br#"
def memoKeep (A : Type) (h : 0 = 0) (value : A) : A := value
def memoPlain (A : Type) (value : A) : A := value
def memoGround (h : 0 = 0) (value : Nat) : Nat := value
structure MemoBox (A : Type) where
  value : A
structure MemoPayload where
  flag : Bool
  value : if flag then Nat else String
inductive MemoBad where
  | mk (callback : Nat -> MemoBad) (payload : MemoPayload)
"#],
            &KVMap::new(),
            SourceCheckLimits::new(limits),
        )
        .unwrap()
        .into_complete()
        .unwrap()
        .engine
}

fn specialization(preparation: &mut Preparation<'_>, label: &str, argument: Expr) -> DefinitionVal {
    let value = preparation
        .specialize_call(&c(label), &[argument])
        .unwrap()
        .unwrap();
    let ExprNode::Const { name, levels } = value.node() else {
        panic!("static arguments leave a canonical function constant")
    };
    assert!(levels.is_empty());
    preparation.specialized_definition(name).unwrap()
}

fn with_result(definition: &DefinitionVal, result: Expr) -> DefinitionVal {
    let mut body = definition.value.clone();
    let mut binders = Vec::new();
    while let ExprNode::Lam {
        binder_name,
        binder_type,
        body: next,
        binder_info,
    } = body.node()
    {
        binders.push((binder_name.clone(), binder_type.clone(), *binder_info));
        body = next.clone();
    }
    let mut changed = definition.clone();
    changed.value = binders
        .into_iter()
        .rev()
        .fold(result, |body, (name, type_, info)| {
            Expr::lam(name, type_, body, info)
        });
    changed
}

fn admitted(engine: &Engine, label: &str) -> DefinitionVal {
    let Some(ConstantInfo::Defn(definition)) = engine.environment.find(&name(label)) else {
        panic!("missing admitted definition {label}")
    };
    definition.clone()
}

#[test]
fn completed_admitted_normalization_reuses_work_and_preserves_the_source_body() {
    let engine = engine();
    let root = engine.logical_root(&KVMap::new());
    let original = admitted(&engine, "memoGround");
    let mut preparation = Preparation::new(&engine.environment, IngressLimits::default());
    let before = preparation.visited;
    let normalized = preparation
        .normalize_definition_signature(&original)
        .unwrap();
    assert!(preparation.visited > before + 1);
    assert_ne!(normalized.base.type_, original.base.type_);
    assert_ne!(normalized.value, original.value);

    // There is no compiler specialization for this ordinary admitted global.
    // The result must still fit a one-visit remainder at another call site.
    assert!(
        preparation
            .specialized_definition(&original.base.name)
            .is_none()
    );
    let before = preparation.visited;
    preparation.limits.max_nodes = before + 1;
    assert_eq!(
        preparation
            .normalize_definition_signature(&original)
            .unwrap(),
        normalized
    );
    assert_eq!(preparation.visited, before + 1);
    assert!(matches!(
        preparation.normalize_definition_signature(&original),
        Err(IngressError::ResourceLimit {
            resource: IngressResource::Nodes,
            limit,
            observed,
        }) if limit == before + 1 && observed == before + 2
    ));
    assert_eq!(admitted(&engine, "memoGround"), original);
    assert_eq!(engine.logical_root(&KVMap::new()), root);
}

#[test]
fn admitted_name_reuse_does_not_cache_modified_or_caller_local_signatures() {
    let engine = engine();
    let original = admitted(&engine, "memoGround");
    let mut preparation = Preparation::new(&engine.environment, IngressLimits::default());
    let normalized = preparation
        .normalize_definition_signature(&original)
        .unwrap();
    let changed = with_result(&original, nat::literal(42));
    let local = with_result(&original, Expr::bvar(2).unwrap());
    let mut polymorphic = original.clone();
    polymorphic.base.level_params.push(name("u"));
    for candidate in [&changed, &local, &polymorphic] {
        let mut fresh = Preparation::new(&engine.environment, IngressLimits::default());
        let expected = fresh.normalize_definition_signature(candidate);
        assert_eq!(
            preparation.normalize_definition_signature(candidate),
            expected
        );
        let entry = &preparation.specializations.normalized_definitions[&original.base.name];
        assert_eq!(entry.original, original);
        assert_eq!(entry.normalized, normalized);
        assert_eq!(preparation.specializations.normalized_definitions.len(), 1);
        assert!(fresh.specializations.normalized_definitions.is_empty());
    }
}

#[test]
fn admitted_normalization_never_crosses_environment_boundaries() {
    let first = engine();
    let source = "def memoGround (h : 0 = 0) (value : Nat) : Nat := 42";
    let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
    let second = Engine::with_source_seed(limits)
        .unwrap()
        .into_complete()
        .unwrap()
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits),
        )
        .unwrap()
        .into_complete()
        .unwrap()
        .engine;
    let first_definition = admitted(&first, "memoGround");
    let second_definition = admitted(&second, "memoGround");
    assert_eq!(first_definition.base.type_, second_definition.base.type_);
    assert_ne!(first_definition.value, second_definition.value);
    let mut first_preparation = Preparation::new(&first.environment, IngressLimits::default());
    let mut second_preparation = Preparation::new(&second.environment, IngressLimits::default());
    let first_normalized = first_preparation
        .normalize_definition_signature(&first_definition)
        .unwrap();
    let second_normalized = second_preparation
        .normalize_definition_signature(&second_definition)
        .unwrap();
    assert_ne!(first_normalized.value, second_normalized.value);
    // A same-named definition from another environment is not a stable origin
    // here and must not replace this preparation's completed entry.
    assert_eq!(
        first_preparation
            .normalize_definition_signature(&second_definition)
            .unwrap(),
        second_normalized
    );
    assert_eq!(
        first_preparation.specializations.normalized_definitions[&first_definition.base.name]
            .normalized,
        first_normalized
    );
    assert_eq!(
        first_preparation
            .normalize_definition_signature(&first_definition)
            .unwrap(),
        first_normalized
    );
}

#[test]
fn completed_canonical_normalization_reuses_work_without_changing_logical_syntax() {
    let engine = engine();
    let root = engine.logical_root(&KVMap::new());
    let mut preparation = Preparation::new(&engine.environment, IngressLimits::default());
    let original = specialization(&mut preparation, "memoKeep", c("Nat"));
    let before = preparation.visited;
    let normalized = preparation
        .normalize_definition_signature(&original)
        .unwrap();
    assert!(preparation.visited > before + 1);
    // The proof binder is represented by an inert scalar only in the result.
    assert_ne!(normalized.base.type_, original.base.type_);
    assert_eq!(
        preparation.specialized_definition(&original.base.name),
        Some(original.clone())
    );
    assert_eq!(preparation.specializations.normalized_definitions.len(), 1);

    // Growing the canonical registry must not require the earlier source body
    // to be erased again, or confuse two concrete carrier specializations.
    let other = specialization(&mut preparation, "memoKeep", c("Bool"));
    let other_normalized = preparation.normalize_definition_signature(&other).unwrap();
    assert_ne!(normalized.base.type_, other_normalized.base.type_);
    assert_eq!(preparation.specializations.normalized_definitions.len(), 2);
    let before = preparation.visited;
    preparation.limits.max_nodes = before + 1;
    assert_eq!(
        preparation
            .normalize_definition_signature(&original)
            .unwrap(),
        normalized
    );
    assert_eq!(preparation.visited, before + 1);
    assert!(matches!(
        preparation.normalize_definition_signature(&original),
        Err(IngressError::ResourceLimit {
            resource: IngressResource::Nodes,
            limit,
            observed,
        }) if limit == before + 1 && observed == before + 2
    ));
    assert_eq!(
        preparation.specialized_definition(&original.base.name),
        Some(original)
    );
    assert_eq!(engine.logical_root(&KVMap::new()), root);
}

#[test]
fn same_name_modified_body_type_or_metadata_does_not_receive_a_cached_result() {
    let engine = engine();
    let mut preparation = Preparation::new(&engine.environment, IngressLimits::default());
    let original = specialization(&mut preparation, "memoKeep", c("Nat"));
    let normalized = preparation
        .normalize_definition_signature(&original)
        .unwrap();
    let body_changed = with_result(&original, nat::literal(42));
    let mut type_changed = specialization(&mut preparation, "memoPlain", c("Nat"));
    type_changed.base.name = original.base.name.clone();
    let mut metadata_changed = original.clone();
    metadata_changed.hints = if original.hints == ReducibilityHints::Opaque {
        ReducibilityHints::Abbrev
    } else {
        ReducibilityHints::Opaque
    };
    for changed in [&body_changed, &type_changed, &metadata_changed] {
        let mut fresh = Preparation::new(&engine.environment, IngressLimits::default());
        let expected = fresh.normalize_definition_signature(changed).unwrap();
        assert_ne!(expected, normalized);
        assert_eq!(
            preparation.normalize_definition_signature(changed).unwrap(),
            expected
        );
        let retained = &preparation.specializations.normalized_definitions[&original.base.name];
        assert_eq!(retained.original, original);
        assert_eq!(retained.normalized, normalized);
        assert_eq!(preparation.specializations.normalized_definitions.len(), 1);
        assert_eq!(
            preparation.specialized_definition(&original.base.name),
            Some(original.clone())
        );
    }

    // Production canonical entries are immutable. Retaining the exact original
    // also protects reuse if a future implementation replaces one deliberately.
    preparation
        .specializations
        .definitions
        .insert(original.base.name.clone(), body_changed.clone());
    let refreshed = preparation
        .normalize_definition_signature(&body_changed)
        .unwrap();
    assert_ne!(refreshed.value, normalized.value);
    assert_eq!(
        preparation.specializations.normalized_definitions[&original.base.name].original,
        body_changed
    );
    assert_eq!(preparation.specializations.normalized_definitions.len(), 1);
}

#[test]
fn exhausted_normalization_never_publishes_a_result_and_retry_matches_a_fresh_preparation() {
    let engine = engine();
    let root = engine.logical_root(&KVMap::new());
    let mut preparation = Preparation::new(&engine.environment, IngressLimits::default());
    let original = specialization(&mut preparation, "memoKeep", c("Nat"));
    let before = preparation.visited;
    preparation.limits.max_nodes = before + 2;
    assert!(matches!(
        preparation.normalize_definition_signature(&original),
        Err(IngressError::ResourceLimit {
            resource: IngressResource::Nodes,
            limit,
            observed,
        }) if limit == before + 2 && observed == before + 3
    ));
    assert!(
        preparation
            .specializations
            .normalized_definitions
            .is_empty()
    );
    assert_eq!(
        preparation.specialized_definition(&original.base.name),
        Some(original.clone())
    );
    preparation.limits = IngressLimits::default();
    let normalized = preparation
        .normalize_definition_signature(&original)
        .unwrap();
    assert!(preparation.visited > before + 3);
    let mut fresh = Preparation::new(&engine.environment, IngressLimits::default());
    let fresh_original = specialization(&mut fresh, "memoKeep", c("Nat"));
    assert_eq!(fresh_original, original);
    assert_eq!(
        fresh
            .normalize_definition_signature(&fresh_original)
            .unwrap(),
        normalized
    );
    assert_eq!(preparation.specializations.normalized_definitions.len(), 1);
    assert_eq!(engine.logical_root(&KVMap::new()), root);
}

#[test]
fn completed_normalization_entries_obey_the_program_table_budget() {
    let engine = engine();
    let mut preparation = Preparation::new(&engine.environment, IngressLimits::default());
    let first = specialization(&mut preparation, "memoKeep", c("Nat"));
    let second = specialization(&mut preparation, "memoKeep", c("Bool"));
    // Both canonical sources already exist. This limit exercises the completed
    // normalization table, not the independent specialization creation gate.
    preparation.limits.fir.max_functions = 1;
    let first_normalized = preparation.normalize_definition_signature(&first).unwrap();
    assert!(matches!(
        preparation.normalize_definition_signature(&second),
        Err(IngressError::ResourceLimit {
            resource: IngressResource::ProgramTables,
            limit: 1,
            observed: 2,
        })
    ));
    assert_eq!(preparation.specializations.normalized_definitions.len(), 1);
    assert!(
        !preparation
            .specializations
            .normalized_definitions
            .contains_key(&second.base.name)
    );
    assert_eq!(
        preparation.normalize_definition_signature(&first).unwrap(),
        first_normalized
    );
    preparation.limits = IngressLimits::default();
    preparation.normalize_definition_signature(&second).unwrap();
    assert_eq!(preparation.specializations.normalized_definitions.len(), 2);
}

#[test]
fn cached_closure_and_projection_normalization_survives_later_layout_rollback() {
    let engine = engine();
    let root = engine.logical_root(&KVMap::new());
    let mut preparation = Preparation::new(&engine.environment, IngressLimits::default());
    let callback = arrow(c("Nat"), c("Nat"));
    let original = specialization(&mut preparation, "MemoBox.value", callback);
    let normalized = preparation
        .normalize_definition_signature(&original)
        .unwrap();
    let before_signature = preparation
        .prepared_signature(&normalized, false)
        .unwrap()
        .unwrap();
    assert!(matches!(before_signature.result, ValueType::Closure(_)));
    assert!(!preparation.interfaces.is_empty());
    assert!(!preparation.constructors.is_empty());
    let ExprNode::Lam { body, .. } = normalized.value.node() else {
        panic!("project retains its real receiver lambda")
    };
    let ExprNode::Proj { struct_name, .. } = body.node() else {
        panic!("project retains a checked primitive field selection")
    };
    assert_ne!(struct_name, &name("MemoBox"));

    // Register another independent layout and callback after the cached result.
    let unrelated = Expr::app(c("MemoBox"), arrow(c("Bool"), c("Bool")));
    assert_eq!(
        preparation.value_type(&unrelated).unwrap(),
        Some(ValueType::Constructor)
    );
    let constructors = preparation.constructors.clone();
    let interfaces = preparation.interfaces.clone();
    assert_eq!(preparation.value_type(&c("MemoBad")).unwrap(), None);
    assert_eq!(preparation.constructors, constructors);
    assert_eq!(preparation.interfaces, interfaces);
    assert!(!preparation.value_types.records.contains(&c("MemoBad")));

    let before = preparation.visited;
    preparation.limits.max_nodes = before + 1;
    assert_eq!(
        preparation
            .normalize_definition_signature(&original)
            .unwrap(),
        normalized
    );
    assert_eq!(preparation.visited, before + 1);
    preparation.limits = IngressLimits::default();
    let after_signature = preparation
        .prepared_signature(&normalized, false)
        .unwrap()
        .unwrap();
    assert_eq!(after_signature.parameters, before_signature.parameters);
    assert_eq!(after_signature.result, before_signature.result);
    assert_eq!(
        after_signature.result_ownership,
        before_signature.result_ownership
    );
    assert_eq!(after_signature.body, before_signature.body);
    assert_eq!(
        preparation.specialized_definition(&original.base.name),
        Some(original)
    );
    assert_eq!(engine.logical_root(&KVMap::new()), root);
}

#[test]
fn indexed_motive_equates_unnormalized_universe_levels_on_record_recursors() {
    let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
    let engine = Engine::with_source_seed(limits)
        .unwrap()
        .into_complete()
        .unwrap()
        .check_source_files(
            &[br#"
structure Subtype {alpha : Sort u} (p : alpha -> Prop) where
  val : alpha
  property : p val
"#],
            &KVMap::new(),
            SourceCheckLimits::new(limits),
        )
        .unwrap()
        .into_complete()
        .unwrap()
        .engine;
    let mut preparation = Preparation::new(&engine.environment, IngressLimits::default());
    let pred = Expr::lam(
        name("n"),
        c("Nat"),
        Expr::const_(name("True"), vec![]),
        BinderInfo::Default,
    );
    let max_one = Level::max(Level::one(), Level::one()).unwrap();
    assert_ne!(max_one, Level::one());
    let unnormalized = Expr::app(
        Expr::app(
            Expr::const_(name("Subtype"), vec![max_one.clone()]),
            c("Nat"),
        ),
        pred.clone(),
    );
    let canonical = Expr::app(
        Expr::app(Expr::const_(name("Subtype"), vec![Level::one()]), c("Nat")),
        pred.clone(),
    );
    assert!(
        preparation
            .same_type_up_to_level_norm(&unnormalized, &canonical)
            .unwrap()
    );
    assert!(
        preparation
            .same_type_up_to_level_norm(&Expr::sort(max_one), &Expr::sort(Level::one()))
            .unwrap()
    );
    assert!(
        !preparation
            .same_type_up_to_level_norm(&Expr::sort(Level::zero()), &Expr::sort(Level::one()))
            .unwrap()
    );
    // `Subtype.rec` with a motive whose binder carries `Subtype.{max 1 1}` must
    // match `recursor_shape`'s level-normalized `Subtype.{1}` family.
    let motive = Expr::lam(name("x"), unnormalized, c("Nat"), BinderInfo::Default);
    let minor = Expr::lam(
        name("val"),
        c("Nat"),
        Expr::lam(
            name("h"),
            Expr::const_(name("True"), vec![]),
            Expr::bvar(1).unwrap(),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );
    let major = Expr::app(
        Expr::app(
            Expr::app(
                Expr::app(
                    Expr::const_(name("Subtype.mk"), vec![Level::one()]),
                    c("Nat"),
                ),
                pred.clone(),
            ),
            nat::literal(7),
        ),
        Expr::const_(name("True.intro"), vec![]),
    );
    let reduced = preparation
        .record_recursor(
            &name("Subtype.rec"),
            &[Level::one(), Level::one()],
            &[c("Nat"), pred.clone(), motive, minor.clone(), major.clone()],
        )
        .unwrap();
    assert!(reduced.is_some());

    // Both `Subtype.{1}` and `Subtype.{max 1 1}` discover valid constructor
    // value types without colliding in `value_types.records`.
    let unnormalized_family = Expr::app(
        Expr::app(
            Expr::const_(
                name("Subtype"),
                vec![Level::max(Level::one(), Level::one()).unwrap()],
            ),
            c("Nat"),
        ),
        pred.clone(),
    );
    assert_eq!(
        preparation.value_type(&canonical).unwrap(),
        Some(fln_comp::fir::ValueType::Constructor)
    );
    assert_eq!(
        preparation.value_type(&unnormalized_family).unwrap(),
        Some(fln_comp::fir::ValueType::Constructor)
    );
    assert!(
        preparation
            .same_type_up_to_level_norm(&canonical, &unnormalized_family)
            .unwrap()
    );

    // A genuinely mismatched motive domain must still be refused.
    let bad_motive = Expr::lam(name("x"), c("Bool"), c("Nat"), BinderInfo::Default);
    assert!(matches!(
        preparation.record_recursor(
            &name("Subtype.rec"),
            &[Level::one(), Level::one()],
            &[c("Nat"), pred, bad_motive, minor, major],
        ),
        Err(IngressError::UnsupportedNode {
            kind: "dependent record recursor result"
        })
    ));
}

#[test]
fn opaque_subtype_identity_projection_reduces_only_safe_non_extern_verified_identities() {
    let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
    let engine = Engine::with_source_seed(limits)
        .unwrap()
        .into_complete()
        .unwrap()
        .check_source_files(
            &[br#"
structure Subtype {alpha : Sort u} (p : alpha -> Prop) where
  val : alpha
  property : p val
opaque safeIdOpaque {A : Sort u} : Subtype (fun f : A -> A => Eq f (fun x => x)) :=
  Subtype.mk (fun x => x) (Eq.refl (fun x => x))
def altIdOpaque {A : Sort u} : Subtype (fun f : A -> A => Eq f (fun x => x)) :=
  Subtype.mk (fun x => x) (Eq.refl (fun x => x))
opaque constNatOpaque : Subtype (fun f : Type -> Type => Eq f (fun _ => Nat)) :=
  Subtype.mk (fun _ => Nat) (Eq.refl (fun _ => Nat))
def TestShrink (A : Type) : Type := (safeIdOpaque (A := Type)).val A
def TestShrink.inflate (A : Type) (x : TestShrink A) : A :=
  Eq.rec (motive := fun g _ => g A) x (safeIdOpaque (A := Type)).property
def TestShrink.deflate (A : Type) (x : A) : TestShrink A :=
  Eq.rec (motive := fun g _ => g A -> TestShrink A) (fun a => a)
    (safeIdOpaque (A := Type)).property x
"#],
            &KVMap::new(),
            SourceCheckLimits::new(limits),
        )
        .unwrap()
        .into_complete()
        .unwrap()
        .engine;
    let shrink_nat = Expr::app(c("TestShrink"), c("Nat"));
    let mut preparation = Preparation::new(&engine.environment, IngressLimits::default());
    assert_eq!(preparation.normalize_type(&shrink_nat).unwrap(), c("Nat"));

    // End-to-end execution through `Eq.rec` deflate/inflate transport works cleanly.
    let options = KVMap::new();
    let completed = engine
        .execute_source_definitions(
            &[b"#eval TestShrink.inflate Nat (TestShrink.deflate Nat 42)"],
            &options,
            EngineExecutionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024)),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(completed.executions.len(), 1);
    assert_eq!(
        closed_vm_value(&completed.executions[0].exit).unwrap(),
        Some(ClosedVmValue::Scalar(42))
    );

    // Negative 1: a non-identity subtype opaque (`fun _ => Nat`) does NOT reduce.
    let const_proj = Expr::app(
        Expr::proj(
            name("Subtype"),
            0,
            Expr::const_(name("constNatOpaque"), vec![]),
        ),
        c("Bool"),
    );
    assert_ne!(preparation.normalize_type(&const_proj).unwrap(), c("Nat"));

    // Negative 2: an `@[extern]` opaque refuses reduction with a typed error.
    let with_extern = fln_elab::externs::register(
        &engine.environment,
        &name("safeIdOpaque"),
        vec![fln_elab::externs::ExternEntry::Opaque],
    )
    .unwrap();
    let mut ext_prep = Preparation::new(&with_extern, IngressLimits::default());
    assert!(matches!(
        ext_prep.normalize_type(&shrink_nat),
        Err(IngressError::UnsupportedNode { .. })
    ));

    // Negative 3: an `implemented_by`-overridden opaque refuses reduction.
    let with_impl = fln_elab::implemented_by::register(
        &engine.environment,
        &name("safeIdOpaque"),
        &name("altIdOpaque"),
    )
    .unwrap();
    let mut impl_prep = Preparation::new(&with_impl, IngressLimits::default());
    assert_ne!(impl_prep.normalize_type(&shrink_nat).unwrap(), c("Nat"));

    // Negative 4: an unsafe opaque refuses reduction.
    let Some(ConstantInfo::Opaque(mut unsafe_op)) =
        engine.environment.find(&name("safeIdOpaque")).cloned()
    else {
        panic!("expected safeIdOpaque");
    };
    unsafe_op.is_unsafe = true;
    unsafe_op.base.name = name("unsafeIdOpaque");
    unsafe_op.all = vec![name("unsafeIdOpaque")];
    let with_unsafe = engine
        .environment
        .add_decl(ConstantInfo::Opaque(unsafe_op))
        .unwrap();
    let unsafe_proj = Expr::app(
        Expr::proj(
            name("Subtype"),
            0,
            Expr::app(
                Expr::const_(
                    name("unsafeIdOpaque"),
                    vec![Level::succ(Level::one()).unwrap()],
                ),
                Expr::sort(Level::one()),
            ),
        ),
        c("Nat"),
    );
    let mut unsafe_prep = Preparation::new(&with_unsafe, IngressLimits::default());
    assert_ne!(unsafe_prep.normalize_type(&unsafe_proj).unwrap(), c("Nat"));

    // Negative 5: an unrelated `@[extern]` `Subtype` opaque (non-identity) must
    // simply remain unreduced (`Ok`) without raising a spurious extern-ABI error.
    let with_const_extern = fln_elab::externs::register(
        &engine.environment,
        &name("constNatOpaque"),
        vec![fln_elab::externs::ExternEntry::Opaque],
    )
    .unwrap();
    let mut const_ext_prep = Preparation::new(&with_const_extern, IngressLimits::default());
    let const_ext_out = const_ext_prep.normalize_type(&const_proj).unwrap();
    assert_ne!(const_ext_out, c("Nat"));
}
