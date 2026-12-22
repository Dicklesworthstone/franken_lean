use super::*;
use crate::{Budget, EngineAdmissionLimits, SourceCheckLimits};
use fln_comp::ingress::{IngressError, IngressLimits};

fn name(value: &str) -> Name {
    Name::from_components(value.split('.'))
}

fn fixture() -> CompilerInput {
    let admission = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
    let engine = Engine::with_source_seed(admission)
        .unwrap()
        .into_complete()
        .unwrap()
        .check_source_files(
            &[br#"
def tracked : Nat := 7
partial def selected (n : Nat) : Nat :=
  if n == 0 then tracked else selected n
"#],
            &KVMap::new(),
            SourceCheckLimits::new(admission),
        )
        .unwrap()
        .into_complete()
        .unwrap()
        .engine;
    let public_environment = engine.environment().clone();
    let artifact = Arc::new(ArtifactData {
        name: name("PhaseFixture"),
        imports: Vec::new(),
        constants: Vec::new(),
        metadata: SourceMetadata::default(),
    });
    CompilerInput {
        engine,
        public_environment,
        options: KVMap::new(),
        name: name("PhaseFixture"),
        is_module: true,
        owned_computed: Vec::new(),
        matchers: BTreeSet::new(),
        meta_names: BTreeSet::from([name("tracked")]),
        imports: Vec::new(),
        constants: Vec::new(),
        public: artifact,
        private: None,
    }
}

fn check(input: &CompilerInput, declaration: &Name) -> Result<(), DefinitionCompileError> {
    check_runtime_phase(
        input,
        declaration,
        &fln_elab::implemented_by::ImplementedByTable::read(input.engine.environment()).unwrap(),
        &fln_elab::externs::ExternTable::read(input.engine.environment()).unwrap(),
        IngressLimits::default(),
        &mut CompileLimits::default(),
    )
}

fn is_phase_refusal(result: Result<(), DefinitionCompileError>) -> bool {
    matches!(
        result,
        Err(DefinitionCompileError::Ir(CompileError::Unsupported {
            what: "runtime definition depends on compile-time parser data",
        }))
    )
}

#[test]
fn phase_guard_follows_the_actual_checked_recursive_body() {
    let input = fixture();
    let Some(ConstantInfo::Opaque(logical)) = input.engine.environment().find(&name("selected"))
    else {
        panic!("recursive partial source must have an opaque logical inhabitant");
    };
    let (logical_dependencies, _) = crate::runtime::Preparation::runtime_phase_dependencies(
        input.engine.environment(),
        &logical.value,
        &logical.base.type_,
        IngressLimits::default(),
    )
    .unwrap();
    assert!(!logical_dependencies.contains(&name("tracked")));
    let Some(ConstantInfo::Defn(companion)) = input
        .engine
        .environment()
        .find(&name("selected._unsafe_rec"))
    else {
        panic!("recursive partial source must have its checked executable companion");
    };
    let (actual_dependencies, _) = crate::runtime::Preparation::runtime_phase_dependencies(
        input.engine.environment(),
        &companion.value,
        &companion.base.type_,
        IngressLimits::default(),
    )
    .unwrap();
    assert!(actual_dependencies.contains(&name("tracked")));
    assert!(is_phase_refusal(check(&input, &name("selected"))));
}

#[test]
fn linked_companion_references_inherit_the_logical_owners_phase() {
    let mut input = fixture();
    input.meta_names = BTreeSet::from([name("selected")]);
    assert!(is_phase_refusal(check(
        &input,
        &name("selected._unsafe_rec")
    )));
}

#[test]
fn malformed_companion_linkage_cannot_fall_back_to_the_logical_body() {
    let mut input = fixture();
    // Corrupt only the relationship between previously checked halves. This
    // hostile storage fixture must fail before type queries or executable code.
    let mut changed = Environment::new();
    for spelling in ["selected", "selected._unsafe_rec", "tracked"] {
        let mut declaration = input
            .engine
            .environment()
            .find(&name(spelling))
            .unwrap()
            .clone();
        if let ConstantInfo::Defn(definition) = &mut declaration
            && spelling == "selected._unsafe_rec"
        {
            definition.all.clear();
        }
        changed = changed.add_decl(declaration).unwrap();
    }
    input.engine = Engine::builder().build_from_environment(changed);
    for (spelling, expected) in [
        ("selected", "unverified source recursive companion"),
        (
            "selected._unsafe_rec",
            "invalid recursive executable companion",
        ),
    ] {
        assert!(matches!(
            check(&input, &name(spelling)),
            Err(DefinitionCompileError::Engine(EngineExecutionError::Ingress(
                IngressError::UnsupportedNode { kind }
            ))) if kind == expected
        ));
    }
}
