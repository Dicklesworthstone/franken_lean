//! Source recursion reaches the IR exporter only through an admitted logical
//! interface and its exact checked executable companion. These tests use the
//! ordinary source checker; the installed Lake suite exercises physical `.ir`
//! consumers against the pinned Lean toolchain.
use super::*;
use crate::{Engine, EngineAdmissionLimits, EngineExecutionLimits, SourceCheckLimits};
use fln_comp::ingress::{IngressError, IngressResource};
use fln_core::{options::KVMap, outcome::Outcome};
use fln_env::constants::{ConstantInfo, DefinitionSafety};

const COUNT: &str = "partial def count (n : Nat) : Nat := \
    if n == 0 then 7 else count (n - 1)\n";

const ENUM_RECURSION: &str = r#"inductive Choice where | first | second | third
inductive Single where | only
partial def carryChoice (n : Nat) (value : Choice) : Choice :=
  if n == 0 then value else carryChoice (n - 1) value
partial def resetChoice (n : Nat) (value : Choice) : Choice :=
  if n == 0 then value else resetChoice (n - 1) Choice.third
partial def dropChoice (n : Nat) (ignored : Choice) : Nat :=
  if n == 0 then 7 else dropChoice (n - 1) ignored
partial def dropSingle (n : Nat) (ignored : Single) : Nat :=
  if n == 0 then 7 else dropSingle (n - 1) ignored
"#;

fn name(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

fn execution_limits() -> EngineExecutionLimits {
    let mut limits = EngineExecutionLimits::new(crate::Budget::for_stack_bytes(2 * 1024 * 1024));
    // Compilation must work without evaluating even one instruction. In
    // particular, a nonterminating partial body cannot be sampled for a value.
    limits.vm.max_steps = 0;
    limits
}

fn checked(source: &str) -> Engine {
    let admission = EngineAdmissionLimits::new(execution_limits().kernel);
    Engine::with_source_seed(admission)
        .unwrap()
        .into_complete()
        .unwrap()
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(admission),
        )
        .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
        .into_complete()
        .unwrap()
        .engine
}

fn export(
    engine: &Engine,
    entry: &str,
) -> std::result::Result<Outcome<IrModule>, DefinitionCompileError> {
    export_alias(&SourceAliases::new(engine), entry)
}

fn export_alias(
    aliases: &SourceAliases<'_>,
    entry: &str,
) -> std::result::Result<Outcome<IrModule>, DefinitionCompileError> {
    compile_checked_source_definition(
        aliases,
        &name(entry),
        &Default::default(),
        &mut Vec::new(),
        &KVMap::new(),
        execution_limits(),
        CompileLimits::default(),
    )
}

#[test]
fn private_aliases_share_only_their_predecessors_journal_validation() {
    let engine = checked("def first : Nat := 7\ndef second : Nat := 9\n");
    let aliases = SourceAliases::new(&engine);
    assert!(aliases.reducibility_valid.get().is_none());
    let original = engine.logical_root(&KVMap::new());
    for entry in ["first", "second"] {
        let compiled = export_alias(&aliases, entry)
            .unwrap()
            .into_complete()
            .unwrap();
        assert_eq!(aliases.reducibility_valid.get(), Some(&true));
        assert_eq!(
            compiled,
            export(&engine, entry).unwrap().into_complete().unwrap()
        );
        assert_eq!(engine.logical_root(&KVMap::new()), original);
    }
    // Even a warm journal still requires a fresh, budgeted admission.
    let mut bounded = execution_limits();
    bounded.declaration.max_canonical_bytes = 0;
    assert!(matches!(
        compile_checked_source_definition(
            &aliases,
            &name("second"),
            &Default::default(),
            &mut Vec::new(),
            &KVMap::new(),
            bounded,
            CompileLimits::default(),
        ),
        Ok(Outcome::Inconclusive(_))
    ));
    let changed =
        fln_elab::reducibility::register_default(engine.environment(), &name("second")).unwrap();
    assert!(!aliases.validates_reducibility(&engine, &changed));
    let imported = engine
        .environment()
        .with_imported_metadata_validation(&changed);
    assert!(!aliases.validates_reducibility(&engine, &imported));
    let other = checked("def other : Nat := 11\n");
    assert!(!aliases.validates_reducibility(&other, engine.environment()));
}

fn private_alias(engine: &Engine, entry: &str) -> fln_env::constants::DefinitionVal {
    let Some(ConstantInfo::Defn(original)) = engine.environment().find(&name(entry)) else {
        panic!("missing definition {entry}");
    };
    let mut alias = original.clone();
    alias.base.name = Name::num(Name::str(name(entry), "_fln_compile"), 0);
    alias.all = vec![alias.base.name.clone()];
    alias
}

#[test]
fn private_aliases_reuse_the_metered_overlay_without_hiding_earlier_stops() {
    let base = checked("def importedValue : Nat := 3\n");
    let engine = base
        .check_source_files(
            &[format!("{COUNT}def first : Nat := 7\ndef second : Nat := 9\n").as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(execution_limits().admission()),
        )
        .unwrap()
        .into_complete()
        .unwrap()
        .engine
        .with_checked_runtime_imports(base.environment().clone(), &base);
    let aliases = SourceAliases::new(&engine);
    let limits = execution_limits();
    let (fresh, nodes, bytes) = engine
        .runtime_environment_with_usage(limits.ingress)
        .unwrap();
    assert!(nodes > 1 && bytes > 1);
    let budget = |max_nodes, max_literal_bytes| fln_comp::ingress::IngressLimits {
        max_nodes,
        max_literal_bytes,
        ..limits.ingress
    };
    let short = |nodes, bytes| {
        let ingress = budget(nodes, bytes);
        let error = engine.runtime_environment(ingress).unwrap_err();
        assert_eq!(
            aliases.runtime_environment(&engine, ingress).unwrap_err(),
            error
        );
        error
    };
    assert_eq!(
        short(0, 0),
        IngressError::ResourceLimit {
            resource: IngressResource::Nodes,
            limit: 0,
            observed: 1,
        }
    );
    assert!(aliases.runtime.get().is_none());

    // A real private admission must populate the same overlay used for
    // companion selection. A second materialization would have distinct
    // persistent roots even though the environments compare equal.
    aliases
        .prepare_alias(&private_alias(&engine, "first"), &KVMap::new(), limits)
        .unwrap()
        .into_complete()
        .unwrap();
    let cached = &aliases.runtime.get().unwrap().0.environment;
    assert_eq!(*cached, fresh.environment);
    assert!(!cached.has_same_snapshot(&fresh.environment));
    let mut work = Budget(CompileLimits::default().max_work);
    let (_, companion_view) =
        checked_recursive_companion(&aliases, &name("count"), limits, &mut work)
            .unwrap()
            .unwrap();
    assert!(cached.has_same_snapshot(&companion_view));
    assert!(matches!(
        short(nodes - 1, bytes),
        IngressError::ResourceLimit {
            resource: IngressResource::Nodes,
            ..
        }
    ));
    assert!(matches!(
        short(nodes, bytes - 1),
        IngressError::ResourceLimit {
            resource: IngressResource::LiteralBytes,
            ..
        }
    ));
    // Both dimensions short, in opposite failure orders. The first journal
    // payload runs out before we reach the last node.
    assert!(matches!(
        short(nodes - 1, 0),
        IngressError::ResourceLimit { resource: IngressResource::LiteralBytes, observed, .. }
            if observed < bytes
    ));
    assert!(matches!(
        short(0, 0),
        IngressError::ResourceLimit {
            resource: IngressResource::Nodes,
            ..
        }
    ));
    let exact = aliases
        .runtime_environment(&engine, budget(nodes, bytes))
        .unwrap();
    assert!(cached.has_same_snapshot(&exact.environment));
    assert_eq!(
        export_alias(&aliases, "second")
            .unwrap()
            .into_complete()
            .unwrap(),
        export(&engine, "second").unwrap().into_complete().unwrap()
    );
}

#[test]
fn private_alias_overlay_never_replaces_a_successor_or_a_hidden_body() {
    let base = checked("def safeCopy : Nat := 7\nunsafe def unsafeCopy : Nat := 9\n");
    let engine = base
        .clone()
        .with_checked_runtime_imports(base.environment().clone(), &base);
    let aliases = SourceAliases::new(&engine);
    let options = KVMap::new();
    let limits = execution_limits();
    let safe = private_alias(&engine, "safeCopy");
    let imported = base
        .admit_decl(crate::Declaration::Defn(safe.clone()), limits.admission())
        .unwrap()
        .into_complete()
        .unwrap();
    let hidden = base
        .clone()
        .with_checked_runtime_imports(base.environment().clone(), &imported.engine);
    let prepared = |aliases: &SourceAliases<'_>, entry| {
        aliases.prepare_alias(&private_alias(&engine, entry), &options, limits)
    };
    let warm = prepared(&aliases, "safeCopy")
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(warm.runtime_root, base.logical_root(&options));
    let unsafe_copy = prepared(&aliases, "unsafeCopy")
        .unwrap()
        .into_complete()
        .unwrap();
    assert_ne!(unsafe_copy.runtime_root, warm.runtime_root);
    assert!(
        aliases
            .runtime_environment(&hidden, limits.ingress)
            .unwrap()
            .environment
            .contains(&safe.base.name)
    );
    let hidden_aliases = SourceAliases::new(&hidden);
    assert!(matches!(
        export_alias(&hidden_aliases, "safeCopy"),
        Err(DefinitionCompileError::Engine(
            crate::EngineExecutionError::Ingress(IngressError::UnsupportedNode {
                kind: "local declaration collides with a private runtime import",
            })
        ))
    ));
    assert!(matches!(
        prepared(&hidden_aliases, "safeCopy"),
        Err(crate::EngineExecutionError::Ingress(
            IngressError::UnsupportedNode {
                kind: "local declaration collides with a private runtime import",
            }
        ))
    ));
}

#[test]
fn private_aliases_match_rooted_preparation_in_both_execution_contexts() {
    use crate::CheckerAdmissionGround::{BodyCheckedAgainstDeclaredType, UnsafeQuarantine};

    let engine =
        checked("def safeCopy (n : Nat) : Nat := n\nunsafe def unsafeCopy (n : Nat) : Nat := n\n");
    let options = KVMap::new();
    let before = engine.logical_root(&options);
    let aliases = SourceAliases::new(&engine);
    for (entry, ground) in [
        ("safeCopy", BodyCheckedAgainstDeclaredType),
        ("unsafeCopy", UnsafeQuarantine),
    ] {
        let alias = private_alias(&engine, entry);
        let (receipt, rooted) = engine
            .prepare_definition_entry_with_helpers(
                crate::Declaration::Defn(alias.clone()),
                &[],
                &options,
                execution_limits(),
                crate::source_evaluation::Entry::SourceValue,
            )
            .unwrap()
            .into_complete()
            .unwrap();
        assert_eq!(receipt.declaration, crate::Declaration::Defn(alias.clone()));
        assert_eq!(receipt.checker.ground, ground);
        assert_eq!(receipt.admissions.len(), 1);
        assert_eq!(receipt.base_logical_root, before);
        let after = receipt.engine.logical_root(&options);
        assert_eq!(receipt.result_logical_root, after);
        assert_ne!(before, after);

        let replayed = aliases
            .prepare_alias(&alias, &options, execution_limits())
            .unwrap()
            .into_complete()
            .unwrap();
        let expected = if ground == UnsafeQuarantine {
            after
        } else {
            before
        };
        assert_eq!(replayed.runtime_root, expected);
        assert_eq!(replayed.runtime_root, rooted.runtime_root);
        assert_eq!(replayed.runtime_type, rooted.runtime_type);
        assert_eq!(replayed.fir, rooted.fir);
        assert!(!engine.environment().contains(&alias.base.name));
        assert_eq!(engine.logical_root(&options), before);
    }
}

#[test]
fn private_aliases_keep_kernel_and_checker_stops_before_publication() {
    let engine = checked("def result : Nat := 41\n");
    let aliases = SourceAliases::new(&engine);
    let options = KVMap::new();
    let alias = private_alias(&engine, "result");
    let mut limited = execution_limits();
    limited.declaration.max_canonical_bytes = 0;
    limited.checker = limited.checker.with_max_steps(0);
    assert!(matches!(
        aliases.prepare_alias(&alias, &options, limited),
        Err(crate::EngineExecutionError::CouncilNoAnswer { summary })
            if summary.contains("fln-checker")
    ));
    let mut ill_typed = alias.clone();
    ill_typed.value = fln_core::expr::Expr::const_(name("Nat"), Vec::new());
    assert!(matches!(
        aliases.prepare_alias(&ill_typed, &options, limited),
        Err(crate::EngineExecutionError::KernelRejected { .. })
    ));
    limited.kernel.steps = 0;
    assert!(matches!(
        aliases.prepare_alias(&alias, &options, limited),
        Ok(Outcome::Inconclusive(_))
    ));
    assert!(aliases.reducibility_valid.get().is_none());
    assert!(!engine.environment().contains(&alias.base.name));
    export_alias(&aliases, "result")
        .unwrap()
        .into_complete()
        .unwrap();
}

#[test]
fn a_journal_row_naming_one_alias_cannot_validate_its_sibling() {
    use fln_elab::constraint::unify::UnificationError;
    use fln_elab::reducibility::{ReducibilityError, ReducibilityTable};
    use fln_elab::source::SourceInferenceError;

    let engine = checked("def first : Nat := 7\ndef second : Nat := 9\n");
    let base = engine.environment();
    let alias = Name::num(Name::str(name("first"), "_fln_compile"), 0);
    let mut header = base.find(&name("first")).unwrap().constant_val().clone();
    header.name = alias.clone();
    let extended = engine
        .admit_decl(
            crate::Declaration::Axiom(crate::AxiomVal {
                base: header,
                is_unsafe: false,
            }),
            execution_limits().admission(),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    // Encode a genuine row, then carry only that row into the predecessor.
    let recorded =
        fln_elab::reducibility::register_default(extended.engine.environment(), &alias).unwrap();
    let (journal, state) = recorded
        .extensions()
        .find(|(name, state)| {
            base.extension(name)
                .is_some_and(|old| old.len() < state.len())
        })
        .unwrap();
    let payload = state.entries().last().unwrap().payload.clone();
    let broken = base.push_extension_entry(journal, payload).unwrap();
    assert_eq!(
        ReducibilityTable::read(&broken),
        Err(ReducibilityError::UnknownDeclaration(alias.clone()))
    );
    let engine = Engine::from_environment(broken);
    let aliases = SourceAliases::new(&engine);
    // The first successor really has this name. Its success is local to it.
    export_alias(&aliases, "first")
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(aliases.reducibility_valid.get(), Some(&false));
    let check_failure = |aliases: &SourceAliases<'_>, reason| {
        let error = export_alias(aliases, "second").unwrap_err();
        let expected = crate::EngineExecutionError::Frontend(
            crate::DefinitionFrontendError::Elaborate(fln_elab::NatDefinitionElabError::Inference(
                SourceInferenceError::Unification(Box::new(UnificationError::Reducibility(reason))),
            )),
        );
        assert!(
            matches!(&error, DefinitionCompileError::Engine(actual) if *actual == expected),
            "{error:?}"
        );
    };
    check_failure(&aliases, ReducibilityError::UnknownDeclaration(alias));
    let malformed =
        Engine::from_environment(base.push_extension_entry(journal, Vec::new()).unwrap());
    check_failure(
        &SourceAliases::new(&malformed),
        ReducibilityError::Malformed,
    );
}

fn assert_unsupported(engine: &Engine, entry: &str) {
    let error = export(engine, entry).unwrap_err();
    assert!(
        matches!(
            error,
            DefinitionCompileError::Ir(CompileError::Unsupported { .. })
                | DefinitionCompileError::Engine(crate::EngineExecutionError::Ingress(
                    IngressError::UnsupportedNode { .. }
                ))
        ),
        "expected an explicit unsupported refusal for {entry}, got {error:?}"
    );
}

#[test]
fn source_recursion_exports_logical_unary_entries_without_evaluation() {
    let engine = checked(&format!(
        r#"def structural : Nat -> Nat
  | .zero => 7
  | .succ n => structural n
def accumulating : Nat -> Nat
  | .zero => 0
  | .succ n => accumulating n + 2
{COUNT}
partial def spin (n : Nat) : Nat := spin (n + 1)
"#
    ));
    let before = engine.environment().clone();
    for label in ["count", "spin", "structural", "accumulating"] {
        let entry = name(label);
        let companion = Name::str(entry.clone(), "_unsafe_rec");
        if matches!(label, "count" | "spin") || engine.environment().contains(&companion) {
            assert!(matches!(
                engine.environment().find(&companion),
                Some(ConstantInfo::Defn(value)) if value.safety == DefinitionSafety::Partial
            ));
            assert!(
                is_checked_recursive_companion(
                    &engine,
                    &companion,
                    execution_limits(),
                    CompileLimits::default(),
                )
                .unwrap()
            );
        }
        let module = export(&engine, label)
            .unwrap_or_else(|error| panic!("{label}: {error:?}"))
            .into_complete()
            .unwrap();
        let Some(IrDecl::Function { params, result, .. }) =
            module.decls.iter().find(|decl| decl.name() == &entry)
        else {
            panic!("missing logical exported function {label}")
        };
        assert_eq!(params.len(), 1);
        assert_eq!(params[0].ty, IrType::TObject);
        assert_eq!(*result, IrType::TObject);
        assert!(module.decls.iter().all(|decl| {
            !decl.name().to_display_string().contains("_unsafe_rec")
                && decl.name() != &Name::str(entry.clone(), "_redArg")
        }));
        assert_eq!(engine.environment(), &before);
    }
    assert!(matches!(
        engine.environment().find(&name("count")),
        Some(ConstantInfo::Opaque(value)) if !value.is_unsafe
    ));
    for source in [
        "theorem leakedComputation : count 0 = 7 := by rfl",
        "def leakedBody : Nat := count._unsafe_rec 0",
    ] {
        assert!(
            engine
                .check_source_files(
                    &[source.as_bytes()],
                    &KVMap::new(),
                    SourceCheckLimits::new(EngineAdmissionLimits::new(execution_limits().kernel)),
                )
                .is_err(),
            "compilation changed logical opacity: {source}"
        );
    }
    assert_eq!(engine.environment(), &before);
}

#[test]
fn source_recursion_exports_closed_primitive_signatures_without_evaluation() {
    let engine = checked(
        r#"partial def textCount (n : Nat) : String :=
  if n == 0 then "done" else textCount (n - 1)
partial def truthCount (n : Nat) : Bool :=
  if n == 0 then true else truthCount (n - 1)
partial def flagNat (b : Bool) : Nat :=
  if b then flagNat false else 23
partial def flagText (b : Bool) : String :=
  if b then flagText false else "flag"
partial def flagBool (b : Bool) : Bool :=
  if b then flagBool false else true
partial def stringNat (s : String) : Nat := stringNat s
partial def stringText (s : String) : String := stringText s
partial def stringBool (s : String) : Bool := stringBool s
"#,
    );
    let before = engine.environment().clone();
    for (label, parameter, returned) in [
        ("textCount", IrType::TObject, IrType::Object),
        ("truthCount", IrType::TObject, IrType::UInt8),
        ("flagNat", IrType::UInt8, IrType::TObject),
        ("flagText", IrType::UInt8, IrType::Object),
        ("flagBool", IrType::UInt8, IrType::UInt8),
        ("stringNat", IrType::Object, IrType::TObject),
        ("stringText", IrType::Object, IrType::Object),
        ("stringBool", IrType::Object, IrType::UInt8),
    ] {
        let entry = name(label);
        let module = export(&engine, label)
            .unwrap_or_else(|error| panic!("{label}: {error:?}"))
            .into_complete()
            .unwrap();
        let Some(IrDecl::Function { params, result, .. }) =
            module.decls.iter().find(|decl| decl.name() == &entry)
        else {
            panic!("missing primitive recursive export {label}")
        };
        assert_eq!(params.len(), 1);
        assert_eq!(params[0].ty, parameter, "{label}");
        assert_eq!(*result, returned, "{label}");
        assert!(module.decls.iter().all(|decl| {
            !decl.name().to_display_string().contains("_unsafe_rec")
                && decl.name() != &Name::str(entry.clone(), "_redArg")
        }));
        assert_eq!(engine.environment(), &before);
    }
    // String-parameter examples deliberately do not terminate. Successful
    // compilation with zero VM fuel must never sample their runtime values.
    assert!(matches!(
        engine.environment().find(&name("textCount")),
        Some(ConstantInfo::Opaque(value)) if !value.is_unsafe
    ));
    let source = "theorem leakedText : textCount 0 = \"done\" := by rfl";
    assert!(
        engine
            .check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(EngineAdmissionLimits::new(execution_limits().kernel)),
            )
            .is_err(),
        "compilation exposed a partial implementation"
    );
    assert_eq!(engine.environment(), &before);
}

#[test]
fn recursive_source_uses_keep_checked_hidden_operator_models_and_metadata_guards() {
    use fln_env::constants::AxiomVal;
    let private = checked(
        r#"partial def hiddenAdd (n total : Nat) : Nat :=
  if n == 0 then total else hiddenAdd (n - 1) (total + 2)
partial def hiddenDrop (n ignored : Nat) : Nat :=
  if n == 0 then 7 else hiddenDrop (n - 1) (ignored + 0)
"#,
    );
    let hidden = name("Nat.add");
    let mut public = crate::Environment::new();
    for (label, declaration) in private.environment().constants() {
        public = if label == &hidden {
            assert!(matches!(declaration, ConstantInfo::Defn(_)));
            public
                .add_decl(ConstantInfo::Axiom(AxiomVal {
                    base: declaration.constant_val().clone(),
                    is_unsafe: false,
                }))
                .unwrap()
        } else {
            public
                .with_entry(private.environment().entry(label).unwrap())
                .unwrap()
        };
    }
    for (journal, state) in private.environment().extensions() {
        public = public.register_extension(state.descriptor.clone()).unwrap();
        for entry in state.entries() {
            public = public
                .push_extension_entry(journal, std::sync::Arc::clone(&entry.payload))
                .unwrap();
        }
    }
    public = public.with_imported_metadata_validation(private.environment());
    let engine = Engine::from_environment(public.clone())
        .with_checked_runtime_imports(public.clone(), &private);
    let options = KVMap::new();
    let original = engine.logical_root(&options);
    for (label, reduced) in [("hiddenAdd", false), ("hiddenDrop", true)] {
        let module = export(&engine, label)
            .unwrap_or_else(|error| panic!("{label}: {error:?}"))
            .into_complete()
            .unwrap();
        assert_eq!(
            module
                .decls
                .iter()
                .any(|decl| decl.name() == &Name::str(name(label), "_redArg")),
            reduced
        );
        assert_eq!(engine.logical_root(&options), original);
    }
    assert!(matches!(
        engine.environment().find(&hidden),
        Some(ConstantInfo::Axiom(_))
    ));
    // A header alone never grants the complete operator contract, and a local
    // executable replacement must remain visible through the checked overlay.
    assert_unsupported(&Engine::from_environment(public.clone()), "hiddenAdd");
    let replaced = fln_elab::implemented_by::register(&public, &hidden, &name("Nat.sub")).unwrap();
    let replaced =
        Engine::from_environment(replaced).with_checked_runtime_imports(public.clone(), &private);
    assert_unsupported(&replaced, "hiddenAdd");
    let mut bounded = execution_limits();
    bounded.ingress.max_nodes = 0;
    assert!(matches!(
        compile_checked_source_definition(
            &SourceAliases::new(&engine),
            &name("hiddenAdd"),
            &Default::default(),
            &mut Vec::new(),
            &options,
            bounded,
            CompileLimits::default(),
        ),
        Err(DefinitionCompileError::Ir(CompileError::Limit))
            | Err(DefinitionCompileError::Engine(
                crate::EngineExecutionError::Ingress(IngressError::ResourceLimit { .. })
            ))
    ));
    assert_eq!(engine.logical_root(&options), original);
}

#[test]
fn source_recursion_exports_checked_enum_carriers_and_reduced_entries() {
    let engine = checked(ENUM_RECURSION);
    let before = engine.environment().clone();
    for (label, argument, returned, reduced) in [
        ("carryChoice", IrType::UInt8, IrType::UInt8, false),
        ("resetChoice", IrType::UInt8, IrType::UInt8, false),
        ("dropChoice", IrType::UInt8, IrType::TObject, true),
        ("dropSingle", IrType::Tagged, IrType::TObject, true),
    ] {
        let module = export(&engine, label)
            .unwrap_or_else(|error| panic!("{label}: {error:?}"))
            .into_complete()
            .unwrap();
        let entry = name(label);
        let Some(IrDecl::Function { params, result, .. }) =
            module.decls.iter().find(|decl| decl.name() == &entry)
        else {
            panic!("missing recursive enum export {label}")
        };
        assert_eq!(
            params
                .iter()
                .map(|param| param.ty.clone())
                .collect::<Vec<_>>(),
            [IrType::TObject, argument],
            "{label}"
        );
        assert_eq!(*result, returned, "{label}");
        assert!(params.iter().all(|param| !param.borrow), "{label}");
        assert_eq!(
            module
                .decls
                .iter()
                .any(|decl| decl.name() == &Name::str(entry.clone(), "_boxed")),
            label != "dropSingle",
            "source boxing for {label}"
        );
        let helper = Name::str(entry, "_redArg");
        let actual = module.decls.iter().find_map(|decl| match decl {
            IrDecl::Function {
                name,
                params,
                result,
                ..
            } if name == &helper => Some((
                params
                    .iter()
                    .map(|param| param.ty.clone())
                    .collect::<Vec<_>>(),
                result.clone(),
            )),
            _ => None,
        });
        assert_eq!(
            actual,
            reduced.then(|| (vec![IrType::TObject], IrType::TObject)),
            "{label}"
        );
        assert!(
            module
                .decls
                .iter()
                .all(|decl| { decl.name() != &Name::str(helper.clone(), "_boxed") })
        );
        assert!(
            module
                .decls
                .iter()
                .all(|decl| { !decl.name().to_display_string().contains("_unsafe_rec") })
        );
        assert_eq!(engine.environment(), &before);
    }
}

#[test]
fn recursive_enum_exports_refuse_payloads_and_constructor_replacements() {
    use fln_elab::externs::ExternEntry;
    let engine = checked(&format!(
        "{ENUM_RECURSION}\
         inductive Payload where | wrap (n : Nat)\n\
         partial def carryPayload (n : Nat) (value : Payload) : Payload :=\n\
           if n == 0 then value else carryPayload (n - 1) value\n\
         inductive BoxedPayload where | empty | value (n : Nat)\n\
         def identityBoxed (value : BoxedPayload) : BoxedPayload := value\n\
         partial def carryBoxed (n : Nat) (value : BoxedPayload) : BoxedPayload :=\n\
           if n == 0 then value else carryBoxed (n - 1) value\n\
         def replacement : Choice := Choice.first\n"
    ));
    let before = engine.environment().clone();
    assert_unsupported(&engine, "carryPayload");
    // This layout is supported by ordinary exports. It must not enter through
    // the recursive enum path just because both use the shared data projection.
    assert!(
        export(&engine, "identityBoxed")
            .unwrap()
            .into_complete()
            .is_ok()
    );
    assert_unsupported(&engine, "carryBoxed");
    let constructor = name("Choice.third");
    let external = fln_elab::externs::register(
        engine.environment(),
        &constructor,
        vec![ExternEntry::Standard {
            backend: Name::anonymous(),
            symbol: "unbound_enum_constructor".into(),
        }],
    )
    .unwrap();
    assert_unsupported(&Engine::from_environment(external), "resetChoice");
    let replacement = fln_elab::implemented_by::register(
        engine.environment(),
        &constructor,
        &name("replacement"),
    )
    .unwrap();
    assert_unsupported(&Engine::from_environment(replacement), "resetChoice");
    assert_eq!(engine.environment(), &before);
    assert!(
        export(&engine, "resetChoice")
            .unwrap()
            .into_complete()
            .is_ok()
    );
}

#[test]
fn source_recursion_refuses_unsafe_entries_and_unverified_companions() {
    let engine = checked(&format!(
        "{COUNT}\
         unsafe opaque unsafeEntry : Nat -> Nat := fun n => n\n\
         def counterfeit (n : Nat) : Nat := n\n\
         def counterfeit._unsafe_rec (n : Nat) : Nat := n\n\
         opaque opaqueCounterfeit : Nat -> Nat := fun n => n\n\
         def opaqueCounterfeit._unsafe_rec (n : Nat) : Nat := n\n"
    ));
    for entry in [
        "count._unsafe_rec",
        "unsafeEntry",
        "counterfeit",
        "opaqueCounterfeit",
    ] {
        assert_unsupported(&engine, entry);
    }
    assert!(
        is_checked_recursive_companion(
            &engine,
            &name("counterfeit._unsafe_rec"),
            execution_limits(),
            CompileLimits::default(),
        )
        .is_err()
    );
}

#[test]
fn source_recursion_preserves_multiargument_and_reduced_abis_without_evaluation() {
    let engine = checked(
        r#"partial def accumulator (n total : Nat) : Nat :=
  if n == 0 then total else accumulator (n - 1) (total + 2)
partial def dropSecond (n ignored : Nat) : Nat :=
  if n == 0 then 7 else dropSecond (n - 1) ignored
partial def swap (n left right : Nat) : Nat :=
  if n == 0 then left else swap (n - 1) right left
partial def flags (n : Nat) (value ignored : Bool) : Bool :=
  if n == 0 then value else flags (n - 1) value ignored
partial def identityArg (n ignored : Nat) : Nat :=
  if n == 0 then 7 else identityArg (n - 1) (ignored + 0)
partial def changedArg (n ignored : Nat) : Nat :=
  if n == 0 then 7 else changedArg (n - 1) (ignored + 2)
partial def erasedProduct (n ignored : Nat) : Nat :=
  if n == 0 then 7 else erasedProduct (n - 1) (ignored * 0)
partial def subSelf (n ignored : Nat) : Nat :=
  if n == 0 then 7 else subSelf (n - 1) (ignored - ignored)
partial def eqSelf (n ignored : Nat) : Nat :=
  if ignored == ignored then n else eqSelf n ignored
partial def leSelf (n ignored : Nat) : Nat :=
  if Nat.ble ignored ignored then n else leSelf n ignored
partial def branchFact (n : Nat) (b : Bool) : Nat :=
  if (if b then b else true) then n else branchFact n b
partial def identityBool (n : Nat) (b : Bool) : Nat :=
  if n == 0 then 7 else identityBool (n - 1) (if b then true else b)
partial def spinBoth (a b : Nat) : Nat := spinBoth a b
"#,
    );
    let before = engine.environment().clone();
    // These masks match the pinned compiler's reduceArity pass. In particular,
    // changed/permuted recursive arguments count, unchanged same-slot arguments
    // do not, and an all-unused telescope lowers to `_redArg (x_1 : void)` + `_boxed (x_1 : tagged)`.
    for (label, arity, reduced, borrowed, boxed, reduced_boxed) in [
        ("accumulator", 2, None, &[][..], false, false),
        ("dropSecond", 2, Some(1), &[1][..], true, false),
        ("swap", 3, None, &[1, 2][..], true, false),
        ("flags", 3, Some(2), &[][..], true, true),
        ("identityArg", 2, Some(1), &[1][..], true, false),
        ("changedArg", 2, None, &[][..], false, false),
        ("erasedProduct", 2, Some(1), &[1][..], true, false),
        ("subSelf", 2, Some(1), &[1][..], true, false),
        ("eqSelf", 2, None, &[0, 1][..], true, false),
        ("leSelf", 2, None, &[0, 1][..], true, false),
        ("branchFact", 2, Some(1), &[0][..], true, true),
        ("identityBool", 2, Some(1), &[][..], true, false),
        ("spinBoth", 2, Some(1), &[0, 1][..], true, true),
    ] {
        let entry = name(label);
        let module = export(&engine, label)
            .unwrap_or_else(|error| panic!("{label}: {error:?}"))
            .into_complete()
            .unwrap();
        let Some(IrDecl::Function {
            params,
            result,
            body,
            ..
        }) = module.decls.iter().find(|decl| decl.name() == &entry)
        else {
            panic!("missing recursive exported function {label}")
        };
        assert_eq!(params.len(), arity, "{label}");
        assert_eq!(
            params
                .iter()
                .enumerate()
                .filter_map(|(index, param)| param.borrow.then_some(index))
                .collect::<Vec<_>>(),
            borrowed,
            "borrowed source ABI for {label}"
        );
        for &index in borrowed {
            assert!(
                body.stmts.iter().any(|statement| matches!(
                    statement,
                    IrStmt::Inc { x, n: 1, checked: true, persistent: false }
                        if *x == params[index].x
                )),
                "borrowed closure operand needs an owned donation: {label}"
            );
        }
        let boxed_entry = Name::str(entry.clone(), "_boxed");
        assert_eq!(
            module.decls.iter().any(|decl| decl.name() == &boxed_entry),
            boxed,
            "boxed source ABI for {label}"
        );
        if boxed {
            let Some(IrDecl::Function { body, .. }) =
                module.decls.iter().find(|decl| decl.name() == &boxed_entry)
            else {
                panic!("missing boxed source entry")
            };
            for &index in borrowed {
                assert!(
                    body.stmts.iter().any(|statement| matches!(
                        statement,
                        IrStmt::Dec { x, n: 1, checked: true, persistent: false }
                            if *x == params[index].x
                    )),
                    "boxed entry must release the owner's borrow: {label}"
                );
            }
        }
        assert_eq!(
            *result,
            if label == "flags" {
                IrType::UInt8
            } else {
                IrType::TObject
            },
            "{label}"
        );
        let helper = Name::str(entry.clone(), "_redArg");
        let actual = module.decls.iter().find_map(|decl| match decl {
            IrDecl::Function { name, params, .. } if name == &helper => Some(params.len()),
            _ => None,
        });
        assert_eq!(actual, reduced, "{label}");
        assert_eq!(
            module
                .decls
                .iter()
                .any(|decl| decl.name() == &Name::str(helper.clone(), "_boxed")),
            reduced_boxed,
            "boxed reduced ABI for {label}"
        );
        assert!(
            module
                .decls
                .iter()
                .all(|decl| { !decl.name().to_display_string().contains("_unsafe_rec") })
        );
        assert!(matches!(
            engine.environment().find(&entry),
            Some(ConstantInfo::Opaque(value)) if !value.is_unsafe
        ));
        assert_eq!(engine.environment(), &before);
    }
}

#[test]
fn recursive_ownership_distinguishes_tail_calls_and_reaches_a_fixed_point() {
    let engine = checked(
        r#"partial def spreadOwnership (n left right : Nat) : Nat :=
  if n == 0 then left else spreadOwnership (n - 1) right (left + 2)
partial def nestedCall (n value : Nat) : Nat :=
  if n == 0 then value else nestedCall (n - 1) value + 2
partial def consumingText (n : Nat) (left right : String) : String :=
  if n == 0 then left else consumingText (n - 1) (left ++ right) right
partial def persistentText (n : Nat) (text : String) : String :=
  if n == 0 then text else persistentText (n - 1) ("prefix" ++ text)
"#,
    );
    let before = engine.environment().clone();
    for (label, borrowed, boxed) in [
        ("spreadOwnership", &[][..], false),
        ("nestedCall", &[0, 1][..], true),
        ("consumingText", &[2][..], true),
        // The normalized DAG cannot prove whether a consumed literal shares
        // its binding with another occurrence. Keep the prior owned adapter.
        ("persistentText", &[][..], true),
    ] {
        let module = export(&engine, label)
            .unwrap_or_else(|error| panic!("{label}: {error:?}"))
            .into_complete()
            .unwrap();
        let entry = name(label);
        let Some(IrDecl::Function { params, .. }) =
            module.decls.iter().find(|decl| decl.name() == &entry)
        else {
            panic!("missing recursive ownership entry")
        };
        assert_eq!(
            params
                .iter()
                .enumerate()
                .filter_map(|(index, param)| param.borrow.then_some(index))
                .collect::<Vec<_>>(),
            borrowed,
            "{label}"
        );
        assert_eq!(
            module
                .decls
                .iter()
                .any(|decl| decl.name() == &Name::str(entry.clone(), "_boxed")),
            boxed,
            "{label}"
        );
        assert_eq!(engine.environment(), &before);
    }
}

#[test]
fn recursive_natural_operations_preserve_the_pins_reduced_argument_rules() {
    // ConstantFold.arithmeticFolders precedes ReduceArity. These pairs separate
    // mathematical identities from the exact rewrites the pin actually makes.
    let cases = [
        ("divideIdentity", "ignored / 1", true),
        ("divideZero", "ignored / 0", false),
        ("dividePower", "ignored / 2", false),
        ("divideWidePower", "ignored / 18446744073709551616", false),
        ("divideWideOther", "ignored / 18446744073709551617", false),
        ("moduloZero", "ignored % 0", true),
        ("moduloOne", "ignored % 1", true),
        ("moduloSelf", "ignored % ignored", true),
        ("maskZero", "ignored &&& 0", true),
        ("maskZeroLeft", "0 &&& ignored", true),
        ("maskSelf", "ignored &&& ignored", true),
        ("maskOne", "ignored &&& 1", false),
        ("orZero", "ignored ||| 0", true),
        ("orZeroLeft", "0 ||| ignored", true),
        ("orSelf", "ignored ||| ignored", true),
        ("xorZero", "ignored ^^^ 0", true),
        ("xorZeroLeft", "0 ^^^ ignored", true),
        ("xorSelf", "ignored ^^^ ignored", true),
        ("leftZero", "ignored <<< 0", true),
        ("rightZero", "ignored >>> 0", true),
        ("zeroLeft", "0 <<< ignored", true),
        ("zeroRight", "0 >>> ignored", true),
        ("foldDivideZero", "Nat.div 42 0", true),
        ("foldMask", "Nat.land 42 15", true),
        ("foldOr", "Nat.lor 40 2", true),
        ("foldXor", "Nat.xor 40 2", true),
        ("foldShift127", "Nat.shiftLeft 1 127", true),
        ("foldRight128", "Nat.shiftRight 42 128", true),
    ];
    let mut source = String::new();
    for (label, operation, _) in cases {
        source.push_str(&format!(
            "partial def {label} (n ignored : Nat) : Nat :=\n  \
             if n == 0 then 7 else {label} (n - 1) ({operation})\n"
        ));
    }
    let engine = checked(&source);
    let before = engine.environment().clone();
    for (label, _, reduced) in cases {
        let module = export(&engine, label)
            .unwrap_or_else(|error| panic!("{label}: {error:?}"))
            .into_complete()
            .unwrap();
        assert_eq!(
            module
                .decls
                .iter()
                .any(|decl| decl.name() == &Name::str(name(label), "_redArg")),
            reduced,
            "ReduceArity for {label}"
        );
        assert_eq!(engine.environment(), &before);
    }
}

#[test]
fn recursive_natural_ir_replays_zero_divisors_and_large_operands_exactly() {
    use crate::imported_ir::{self, EntryArgument, VerifiedPartition};

    let operations = [
        ("divide", "/"),
        ("remainder", "%"),
        ("mask", "&&&"),
        ("bitsOr", "|||"),
        ("bitsXor", "^^^"),
        ("shiftLeft", "<<<"),
        ("shiftRight", ">>>"),
    ];
    let mut source = String::new();
    for (label, operation) in operations {
        source.push_str(&format!(
            "partial def {label} (n value operand : Nat) : Nat :=\n  \
             if n == 0 then value else {label} (n - 1) (value {operation} operand) operand\n"
        ));
    }
    let engine = checked(&source);
    let big = IrNat::Big(vec![42, 0, 1]);
    let cases = [
        (
            "divide",
            IrNat::Small(2),
            "170141183460469231731687303715884105749",
        ),
        ("divide", IrNat::Small(0), "0"),
        ("divide", IrNat::Big(vec![1, 1]), "18446744073709551615"),
        (
            "remainder",
            IrNat::Small(0),
            "340282366920938463463374607431768211498",
        ),
        ("remainder", IrNat::Big(vec![1, 1]), "43"),
        ("mask", IrNat::Small(255), "42"),
        (
            "bitsOr",
            IrNat::Small(5),
            "340282366920938463463374607431768211503",
        ),
        (
            "bitsXor",
            IrNat::Small(42),
            "340282366920938463463374607431768211456",
        ),
        (
            "shiftLeft",
            IrNat::Small(65),
            "12554203470773361527671578846415332833754237391119671361536",
        ),
        ("shiftRight", IrNat::Small(65), "9223372036854775808"),
    ];
    for (label, operand, expected) in cases {
        // The exporter still has a zero-instruction execution budget. Execution
        // below happens only after emitted IR is independently revalidated and
        // lowered back to FLBC; no sampled recursive result supplies the code.
        let module = export(&engine, label)
            .unwrap_or_else(|error| panic!("{label}: {error:?}"))
            .into_complete()
            .unwrap();
        let users = module
            .decls
            .iter()
            .map(|decl| decl.name().clone())
            .collect();
        let code = imported_ir::compile(
            &[module],
            &name(label),
            &[
                EntryArgument::Nat(IrNat::Small(1)),
                EntryArgument::Nat(big.clone()),
                EntryArgument::Nat(operand),
            ],
            &VerifiedPartition::user_fixture(),
            &users,
            Default::default(),
        )
        .unwrap_or_else(|error| panic!("{label}: {error:?}"));
        let execution = code.execute(
            EngineExecutionLimits::new(execution_limits().kernel).vm,
            None,
        );
        let exit = execution.outcome.into_complete().unwrap();
        let value = match crate::closed_vm_value(&exit).unwrap().unwrap() {
            crate::ClosedVmValue::Scalar(value) => value.to_string(),
            crate::ClosedVmValue::NonnegativeMpz(value) => value,
            other => panic!("{label}: unexpected value {other:?}"),
        };
        assert_eq!(value, expected, "{label}");
        assert!(matches!(
            code.execute(execution_limits().vm, None).outcome,
            Outcome::Inconclusive(_)
        ));
    }
}

#[test]
fn recursive_natural_folding_refuses_overflow_and_effect_erasure() {
    let source = r#"partial def shift128 (n ignored : Nat) : Nat :=
  if n == 0 then 7 else shift128 (n - 1) (Nat.shiftLeft 1 128)
partial def shiftOverflow (n ignored : Nat) : Nat :=
  if n == 0 then 7 else shiftOverflow (n - 1) (Nat.shiftLeft 2 127)
partial def discardLeftCall (n ignored : Nat) : Nat :=
  if n == 0 then 7 else Nat.land 0 (discardLeftCall (n - 1) ignored)
partial def discardRightCall (n ignored : Nat) : Nat :=
  if n == 0 then 7 else Nat.land (discardRightCall (n - 1) ignored) 0
"#;
    let engine = checked(source);
    for entry in [
        "shift128",
        "shiftOverflow",
        "discardLeftCall",
        "discardRightCall",
    ] {
        assert_unsupported(&engine, entry);
    }
    let before = engine.environment().clone();
    let bounded = CompileLimits {
        max_work: 0,
        ..CompileLimits::default()
    };
    assert!(matches!(
        compile_checked_source_definition(
            &SourceAliases::new(&engine),
            &name("shift128"),
            &Default::default(),
            &mut Vec::new(),
            &KVMap::new(),
            execution_limits(),
            bounded,
        ),
        Err(DefinitionCompileError::Ir(CompileError::Limit))
    ));
    assert_eq!(engine.environment(), &before);
}

#[test]
fn recursive_natural_models_reject_executable_replacements() {
    let operations = [
        ("divide", "Nat.div"),
        ("remainder", "Nat.mod"),
        ("mask", "Nat.land"),
        ("bitsOr", "Nat.lor"),
        ("bitsXor", "Nat.xor"),
        ("shiftLeft", "Nat.shiftLeft"),
        ("shiftRight", "Nat.shiftRight"),
    ];
    let mut source = String::new();
    for (label, operation) in operations {
        source.push_str(&format!(
            "partial def {label} (n value : Nat) : Nat :=\n  \
             if n == 0 then value else {label} (n - 1) ({operation} value 2)\n"
        ));
    }
    let engine = checked(&source);
    let original = engine.environment().clone();
    for (label, operation) in operations {
        let replaced = fln_elab::implemented_by::register(
            engine.environment(),
            &name(operation),
            &name("Nat.add"),
        )
        .unwrap();
        assert_unsupported(&Engine::from_environment(replaced), label);
    }
    // The division folder introduces a shift that the source did not call.
    // Its native contract must be checked before it influences source ABI.
    let replaced = fln_elab::implemented_by::register(
        engine.environment(),
        &name("Nat.shiftRight"),
        &name("Nat.add"),
    )
    .unwrap();
    assert_unsupported(&Engine::from_environment(replaced), "divide");
    assert_eq!(engine.environment(), &original);
}

#[test]
fn source_recursion_refuses_unproved_public_signatures_and_mutual_groups() {
    let engine = checked(
        r#"partial def higherOrder (f : Nat -> Nat) (n : Nat) : Nat :=
  higherOrder f n
partial def generic (A : Type) (a : A) : A := generic A a
partial def unknownOperation (n ignored : Nat) : Nat :=
  if n == 0 then 7 else unknownOperation (n - 1) (Nat.pred ignored)
partial def recursiveInitializer (n ignored : Nat) : Nat :=
  let x := recursiveInitializer n ignored
  n
partial def conditionalArgument (n : Nat) (b : Bool) : Nat :=
  conditionalArgument n (if b then false else true)
partial def conditionalRecursion (n : Nat) (b : Bool) : Nat :=
  if b then conditionalRecursion n false else n
partial def sharedDiscriminator (n ignored : Nat) : Nat :=
  if n == 0 then (if n == 0 then ignored else 7) else sharedDiscriminator n ignored
partial def literalBeq (n x : Nat) : Nat :=
  if Nat.beq 0 0 then n else literalBeq x n
partial def literalBle (n x : Nat) : Nat :=
  if Nat.ble 0 0 then n else literalBle x n
partial def literalDictionary (n x : Nat) : Nat :=
  if 0 == 0 then n else literalDictionary x n
mutual
  partial def first (n : Nat) : Nat := second n
  partial def second (n : Nat) : Nat := first n
end
"#,
    );
    for entry in [
        "higherOrder",
        "generic",
        "unknownOperation",
        "recursiveInitializer",
        "conditionalArgument",
        "conditionalRecursion",
        "sharedDiscriminator",
        "literalBeq",
        "literalBle",
        "literalDictionary",
        "first",
        "second",
    ] {
        assert_unsupported(&engine, entry);
    }
}

#[test]
fn source_recursion_refuses_executable_metadata_on_either_half() {
    use fln_elab::externs::ExternEntry;
    let engine = checked(&format!("{COUNT}def replacement (n : Nat) : Nat := n\n"));
    for target in [name("count"), name("count._unsafe_rec")] {
        let extern_environment = fln_elab::externs::register(
            engine.environment(),
            &target,
            vec![ExternEntry::Standard {
                backend: Name::anonymous(),
                symbol: "unbound_recursive_export".into(),
            }],
        )
        .unwrap();
        assert_unsupported(&Engine::from_environment(extern_environment), "count");

        let replacement_environment =
            fln_elab::implemented_by::register(engine.environment(), &target, &name("replacement"))
                .unwrap();
        assert_unsupported(&Engine::from_environment(replacement_environment), "count");

        let noncomputable_environment =
            fln_elab::noncomputable::register(engine.environment(), &target).unwrap();
        assert_unsupported(
            &Engine::from_environment(noncomputable_environment),
            "count",
        );
    }
}

#[test]
fn source_recursion_refuses_initialized_globals_before_any_stored_body() {
    let engine = checked(&format!("{COUNT}opaque initialized : Nat := 42\n"));
    for target in [
        name("count"),
        name("count._unsafe_rec"),
        name("initialized"),
    ] {
        let mut changed = engine.clone();
        std::sync::Arc::make_mut(&mut changed.runtime_initializers).insert(target.clone());
        let entry = if target == name("initialized") {
            "initialized"
        } else {
            "count"
        };
        assert_unsupported(&changed, entry);
    }
}

#[test]
fn source_companion_probe_charges_absence_and_preserves_linkage_limits() {
    let engine = checked(&format!("{COUNT}def plain : Nat := 7\n"));
    let aliases = SourceAliases::new(&engine);
    // The IR query costs one unit. Ingress then visits the candidate name
    // and, only for count, the definition, its group member and its peer.
    for (entry, visits, expected) in [
        (name("plain"), 1, None),
        (name("count"), 4, Some(name("count._unsafe_rec"))),
    ] {
        let mut exact = Budget(1 + visits);
        let found = checked_recursive_companion(&aliases, &entry, execution_limits(), &mut exact)
            .unwrap()
            .map(|(definition, _)| definition.base.name);
        assert_eq!(found, expected);
        assert_eq!(exact.0, 0);

        let mut short = Budget(visits);
        assert!(matches!(
            checked_recursive_companion(&aliases, &entry, execution_limits(), &mut short),
            Err(DefinitionCompileError::Engine(crate::EngineExecutionError::Ingress(
                IngressError::ResourceLimit {
                    resource: IngressResource::Nodes,
                    limit,
                    observed,
                }
            ))) if observed == visits as usize && limit + 1 == observed
        ));
        assert_eq!(short.0, visits - 1);
    }
    // An initializer on either name blocks even an absent candidate. The
    // ingress visit still takes precedence when there is no budget for it.
    let mut runtime = engine
        .runtime_environment(execution_limits().ingress)
        .unwrap();
    let plain = name("plain");
    for target in [plain.clone(), name("plain._unsafe_rec")] {
        runtime.runtime_initializers = std::sync::Arc::new([target].into());
        let probe = |nodes| {
            let mut limits = execution_limits().ingress;
            limits.max_nodes = nodes;
            crate::runtime::Preparation::source_recursive_companion(&runtime, &plain, limits, None)
        };
        assert_eq!(
            probe(0),
            Err(IngressError::ResourceLimit {
                resource: IngressResource::Nodes,
                limit: 0,
                observed: 1,
            })
        );
        assert_eq!(
            probe(1),
            Err(IngressError::UnsupportedNode {
                kind: "source export requires runtime initialization",
            })
        );
    }
}

#[test]
fn source_recursion_linkage_exhaustion_remains_a_resource_nonanswer() {
    let engine = checked(COUNT);
    let before = engine.environment().clone();
    let mut execution = execution_limits();
    execution.ingress.fir.max_functions = 0;
    let error = compile_checked_source_definition(
        &SourceAliases::new(&engine),
        &name("count"),
        &Default::default(),
        &mut Vec::new(),
        &KVMap::new(),
        execution,
        CompileLimits::default(),
    )
    .unwrap_err();
    assert!(
        matches!(
            error,
            DefinitionCompileError::Engine(crate::EngineExecutionError::Ingress(
                IngressError::ResourceLimit {
                    resource: IngressResource::ProgramTables,
                    limit: 0,
                    observed: 1,
                }
            ))
        ),
        "{error:?}"
    );
    assert_eq!(engine.environment(), &before);
}
