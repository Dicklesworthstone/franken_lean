//! Checked-source and retained bytecode probes over actual pinned metadata.
//! Loading this small raw fixture is not admission of its library modules.
#![cfg(test)]

use super::*;
use fln_comp::flbc::{self, Instruction};
use fln_olean::source_extensions as metadata;

const STACK: usize = 256 * 1024 * 1024;

fn raw_pin_environment() -> Option<Environment> {
    let Some(library) = std::env::var_os("FLN_REFERENCE_LIB").map(std::path::PathBuf::from) else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "the pinned Reference library is required"
        );
        eprintln!("SKIP: set FLN_REFERENCE_LIB to the pinned lib/lean");
        return None;
    };
    let mut environment = Environment::new();
    for module in [
        "Init/Prelude",
        "Init/Data/String/Bootstrap",
        "Init/Data/ToString/Basic",
        "Init/System/ST",
        "Init/System/IOError",
        "Init/System/IO",
    ] {
        let path = library.join(module).with_extension("olean");
        let parts = [
            std::fs::read(&path).unwrap(),
            std::fs::read(path.with_extension("olean.server")).unwrap(),
            std::fs::read(path.with_extension("olean.private")).unwrap(),
        ];
        let decoded = decode_olean_module_artifacts(
            &parts[0],
            &parts[1],
            &parts[2],
            OleanDecodeLimits::new(STACK),
        )
        .unwrap();
        for constant in decoded.constants {
            if !environment.contains(constant.name()) {
                environment = environment.add_decl(constant).unwrap();
            }
        }
        if matches!(module, "Init/Prelude" | "Init/Data/ToString/Basic") {
            let view = if decoded.module.is_module {
                fln_olean::region::OleanView::parse_with_dependencies(
                    &parts[2],
                    &[parts[0].as_slice(), parts[1].as_slice()],
                )
            } else {
                fln_olean::region::OleanView::parse(&parts[0])
            }
            .unwrap();
            let blocks = view
                .extension_payloads(OleanWalkBudget::default(), STACK)
                .unwrap();
            let decoded = metadata::decode(&blocks, metadata::DecodeLimits::default()).unwrap();
            if module == "Init/Prelude" {
                for row in decoded.implemented_by {
                    environment = fln_elab::implemented_by::register(
                        &environment,
                        &row.declaration,
                        &row.implementation,
                    )
                    .unwrap();
                }
            } else {
                environment = activate_to_string_metadata(environment, decoded);
            }
        }
    }
    // Raw declaration decoding does not activate the module's extern journal.
    // Char.ofNat's validity decisions use Nat.ble. Select its existing checked
    // native model rather than its logical recursive companion, without
    // changing the VM's execution step budget.
    // Use the same pin-generated entries as the explicit String.push fixture.
    let environment = register(&environment, "Nat.ble", false);
    let mut preparation = Preparation::new(&environment, IngressLimits::default());
    assert!(
        preparation
            .native_intrinsic_binding(&name("Nat.ble"))
            .unwrap()
            .is_some(),
        "the raw fixture must activate the exact pinned Nat.ble contract"
    );
    Some(environment)
}

fn activate_to_string_metadata(
    environment: Environment,
    decoded: metadata::SourceExtensions,
) -> Environment {
    use fln_elab::instances::imported;
    let classes: Vec<_> = decoded
        .classes
        .into_iter()
        .filter(|row| row.name == name("ToString"))
        .collect();
    let instances: Vec<_> = decoded
        .instances
        .into_iter()
        .filter(|row| row.declaration == name("instToStringString"))
        .collect();
    assert_eq!(classes.len(), 1, "the actual ToString class journal");
    assert_eq!(instances.len(), 1, "the actual String instance journal");
    let mut activation = imported::ImportActivation::new(environment);
    for row in classes {
        activation = activation
            .register_class(
                &row.name,
                &imported::ClassParameters {
                    out_params: row.out_params,
                    out_level_params: row.out_level_params,
                },
            )
            .unwrap();
    }
    for row in instances {
        assert_eq!(row.value, c("instToStringString"));
        activation = activation
            .register_instance(
                &row.declaration,
                &imported::InstanceParameters {
                    priority: row.priority,
                    synth_order: row.synth_order,
                    scope: row.scope,
                    keys: row.keys.into_iter().map(instance_key).collect(),
                },
            )
            .unwrap();
    }
    activation.finish().unwrap()
}

fn instance_key(key: metadata::DiscrTreeKey) -> fln_elab::instances::discr_tree::Key {
    use fln_elab::instances::discr_tree::Key;
    match key {
        metadata::DiscrTreeKey::Star => Key::Star,
        metadata::DiscrTreeKey::Other => Key::Other,
        metadata::DiscrTreeKey::Lit(literal) => Key::Lit(literal),
        metadata::DiscrTreeKey::FVar(name, arity) => Key::FVar(fln_core::expr::FVarId(name), arity),
        metadata::DiscrTreeKey::Const(name, arity) => Key::Const(name, arity),
        metadata::DiscrTreeKey::Arrow => Key::Arrow,
        metadata::DiscrTreeKey::Proj(name, field, arity) => Key::Proj(name, field, arity),
    }
}

fn register(environment: &Environment, label: &str, foreign: bool) -> Environment {
    let row = fln_vm::extern_table_generated::EXTERN_ROWS
        .iter()
        .find(|row| row.name == label)
        .unwrap();
    fln_elab::externs::register(
        environment,
        &name(label),
        vec![fln_elab::externs::ExternEntry::Standard {
            backend: name("all"),
            symbol: if foreign {
                "foreign_string_push".to_owned()
            } else {
                row.symbol.to_owned()
            },
        }],
    )
    .unwrap()
}

fn run(engine: &Engine, source: &str) -> SourceCommandBatchExecution {
    engine
        .execute_source_commands_with_checks(
            source.as_bytes(),
            &KVMap::new(),
            EngineExecutionLimits::new(Budget::for_stack_bytes(STACK)),
        )
        .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
        .into_complete()
        .unwrap_or_else(|stop| panic!("{source}\n{stop:?}"))
}

fn assert_result(exit: &VmExit, expected: &str) {
    assert_eq!(
        closed_vm_value(exit).unwrap(),
        Some(ClosedVmValue::String(expected.to_owned()))
    );
}

fn assert_io_unit_packet(exit: &VmExit) {
    let VmExit::Returned(returned) = exit else {
        panic!("println returns its logical IO packet");
    };
    assert!(!returned.value.is_scalar());
    assert_eq!(
        (returned.value.header().tag, returned.value.header().other),
        (0, 2)
    );
    let unit = returned.value.try_ctor_child(0).unwrap();
    assert!(!unit.is_scalar());
    assert_eq!(
        (unit.header().tag, unit.header().other, unit.byte_size()),
        (0, 0, 8)
    );
    let world = returned.value.try_ctor_child(1).unwrap();
    assert!(world.is_scalar());
    assert_eq!(world.unbox(), 0);
}

fn assert_row(execution: &DefinitionExecution) {
    let program =
        flbc::decode_canonical(&execution.flbc_artifact, flbc::CodecLimits::default()).unwrap();
    assert!(program.functions().iter().flat_map(|function| &function.code).any(|instruction| matches!(
        instruction,
        Instruction::Intrinsic { row, argument_ownership, result_ownership, .. }
            if row == "extern:String.push"
                && argument_ownership == &[ArgumentOwnership::Owned, ArgumentOwnership::Scalar]
                && *result_ownership == ResultOwnership::Owned
    )), "the checked Char must reach the genuine generated String.push row");
}

// Comparison data only: the integration target separately checks all actual
// modules and activates their real journals before executing these operations.
fn character_fixture() -> Option<Environment> {
    let mut environment = raw_pin_environment()?;
    let implementations = fln_elab::implemented_by::ImplementedByTable::read(&environment).unwrap();
    let mut selected = Vec::new();
    for line in
        include_str!("../../source_intrinsics/string_push/char_of_nat_dependencies.txt").lines()
    {
        let fields: Vec<_> = line.split('\t').collect();
        assert_eq!(fields.len(), 5);
        let mut label = Name::anonymous();
        for part in fields[0].split('/') {
            label = if let Some(text) = part.strip_prefix("s:") {
                Name::str(label, text)
            } else {
                Name::num(label, part.strip_prefix("n:").unwrap().parse().unwrap())
            };
        }
        assert_eq!(
            environment.entry(&label).unwrap().digest().to_hex(),
            fields[1]
        );
        if let Some(target) = implementations.get(&label) {
            selected.push((label.clone(), target.clone()));
            assert_eq!(fields[2], "s:Bool/s:ctorIdx/s:_impl");
        } else {
            assert_eq!(fields[2], "-");
        }
        if fields[3] == "extern" {
            environment = register(&environment, &label.to_display_string(), false);
        }
    }
    assert_eq!(
        selected,
        [(name("Bool.ctorIdx"), name("Bool.ctorIdx._impl"))]
    );
    Some(environment)
}

fn character_without(environment: &Environment, target: &Name) -> Environment {
    let mut result = Environment::new();
    for (label, _) in environment.constants() {
        if label != target {
            result = result
                .with_entry(environment.entry(label).unwrap())
                .unwrap();
        }
    }
    for (journal, state) in environment.extensions() {
        result = result.register_extension(state.descriptor.clone()).unwrap();
        for entry in state.entries() {
            result = result
                .push_extension_entry(journal, entry.payload.clone())
                .unwrap();
        }
    }
    result
}

#[test]
fn character_adapter_preserves_logical_authority_and_refuses_partial_publication() {
    let Some(environment) = character_fixture() else {
        return;
    };
    let requested = name("Char.ofNatAux");
    let original = environment.find(&requested).unwrap().clone();
    let count = environment.constants().count();
    let limits = IngressLimits::default();
    let mut preparation = Preparation::new(&environment, limits);
    assert_eq!(
        preparation.native_char_of_nat_target(&requested).unwrap(),
        Some(name(CHAR_OF_NAT))
    );
    let adapter = preparation
        .specialized_definition(&name(CHAR_OF_NAT))
        .unwrap();
    assert_eq!(adapter.base.type_, original.constant_val().type_);
    assert_eq!(adapter.safety, DefinitionSafety::Safe);
    assert!(!adapter.value.has_loose_bvars());
    assert!(!adapter.value.has_fvar());
    assert!(!adapter.value.has_expr_mvar());
    let binding = preparation
        .string_push_intrinsic_binding(&name(CHAR_OF_NAT_PRIMITIVE))
        .unwrap();
    assert_eq!(binding.row, "extern:Char.ofNatAux");
    assert_eq!(binding.arguments, [ValueType::Nat]);
    assert_eq!(binding.argument_ownership, [ArgumentOwnership::Borrowed]);
    assert_eq!(binding.result_ownership, ResultOwnership::Scalar);
    let cost = preparation.visited;
    assert!(cost > 180);
    assert_eq!(
        preparation.native_char_of_nat_target(&requested).unwrap(),
        Some(name(CHAR_OF_NAT))
    );
    assert_eq!(preparation.visited, cost + 1);
    assert_eq!(environment.constants().count(), count);
    assert_eq!(environment.find(&requested), Some(&original));
    assert!(!environment.contains(&name(CHAR_OF_NAT)));
    assert!(!environment.contains(&name(CHAR_OF_NAT_PRIMITIVE)));
    for max_nodes in [0, 180, cost - 1] {
        let mut limited = Preparation::new(
            &environment,
            IngressLimits {
                max_nodes,
                ..limits
            },
        );
        assert!(matches!(
            limited.native_char_of_nat_target(&requested),
            Err(IngressError::ResourceLimit { .. })
        ));
        assert!(limited.specialized_definition(&name(CHAR_OF_NAT)).is_none());
        assert!(limited.string_push.character_adapter.is_none());
        assert!(limited.string_push.character_primitive.is_none());
    }
    let mut shallow = Preparation::new(
        &environment,
        IngressLimits {
            max_context_depth: 1,
            ..limits
        },
    );
    assert!(matches!(
        shallow.native_char_of_nat_target(&requested),
        Err(IngressError::ResourceLimit { .. })
    ));
    assert!(shallow.string_push.character_adapter.is_none());
    assert!(shallow.string_push.character_primitive.is_none());
    let mut full = Preparation::new(&environment, limits);
    full.limits.fir.max_functions = 0;
    assert!(matches!(
        full.native_char_of_nat_target(&requested),
        Err(IngressError::ResourceLimit { .. })
    ));
    assert!(full.string_push.character_adapter.is_none());
    assert!(full.string_push.character_primitive.is_none());
}

#[test]
fn character_adapter_refuses_changed_models_metadata_initializers_and_collisions() {
    let Some(environment) = character_fixture() else {
        return;
    };
    let requested = name("Char.ofNatAux");
    let refused = |changed: &Environment| {
        let mut preparation = Preparation::new(changed, IngressLimits::default());
        assert!(preparation.native_char_of_nat_target(&requested).is_err());
        assert!(
            preparation
                .specialized_definition(&name(CHAR_OF_NAT))
                .is_none()
        );
        assert!(preparation.string_push.character_adapter.is_none());
        assert!(preparation.string_push.character_primitive.is_none());
    };
    for label in [
        "Char.ofNatAux",
        "Char.mk",
        "UInt32",
        "Fin.mk",
        "Nat.ble._unsafe_rec",
    ] {
        let label = name(label);
        let mut changed = environment.find(&label).unwrap().clone();
        match &mut changed {
            ConstantInfo::Defn(value) => {
                value.value = Expr::app(
                    Expr::lam(
                        Name::anonymous(),
                        value.base.type_.clone(),
                        Expr::bvar(0).unwrap(),
                        BinderInfo::Default,
                    ),
                    value.value.clone(),
                )
            }
            ConstantInfo::Ctor(value) => value.num_fields += 1,
            ConstantInfo::Induct(value) => value.is_unsafe = !value.is_unsafe,
            _ => panic!("actual selected character model kind"),
        }
        refused(
            &character_without(&environment, &label)
                .add_decl(changed)
                .unwrap(),
        );
        refused(&character_without(&environment, &label));
    }
    refused(&register(&environment, "Char.ofNatAux", true));
    refused(&register(&environment, "UInt32.toNat", true));
    for label in [requested.clone(), name("UInt32.toNat"), name("Fin.mk")] {
        let initializers = std::collections::BTreeSet::from([label]);
        let mut preparation = Preparation::new(&environment, IngressLimits::default())
            .with_runtime_initializers(&initializers);
        assert!(preparation.native_char_of_nat_target(&requested).is_err());
        assert!(preparation.string_push.character_adapter.is_none());
        assert!(preparation.string_push.character_primitive.is_none());
    }
    let Some(ConstantInfo::Defn(original)) = environment.find(&requested) else {
        unreachable!()
    };
    for label in [CHAR_OF_NAT, CHAR_OF_NAT_PRIMITIVE] {
        let mut collision = original.clone();
        collision.base.name = name(label);
        collision.all = vec![name(label)];
        refused(&environment.add_decl(ConstantInfo::Defn(collision)).unwrap());
    }
    let mut alternate = original.clone();
    alternate.base.name = name("alternateCheckedCharacter");
    alternate.all = vec![alternate.base.name.clone()];
    let changed = environment.add_decl(ConstantInfo::Defn(alternate)).unwrap();
    let changed = fln_elab::implemented_by::register(
        &changed,
        &requested,
        &name("alternateCheckedCharacter"),
    )
    .unwrap();
    let mut preparation = Preparation::new(&changed, IngressLimits::default());
    assert_eq!(
        preparation
            .char_of_nat_call(&c("Char.ofNatAux"), &[])
            .unwrap(),
        Some(c("alternateCheckedCharacter"))
    );
    assert!(preparation.string_push.character_adapter.is_none());
}

#[test]
fn string_push_requires_the_complete_pin_and_matching_extern() {
    let Some(raw) = raw_pin_environment() else {
        return;
    };
    string_push::assert_pin_models(&raw);
    let limits = IngressLimits::default();
    assert!(
        !string_push::contract_matches(
            &raw,
            &string_push::source_name(),
            &mut None,
            &mut 0,
            limits
        )
        .unwrap()
    );
    let environment = register(&raw, "String.push", false);
    let mut work = 0;
    assert!(
        string_push::contract_matches(
            &environment,
            &string_push::source_name(),
            &mut None,
            &mut work,
            limits
        )
        .unwrap()
    );
    assert!(work > 0);
    assert!(matches!(
        string_push::contract_matches(
            &environment,
            &string_push::source_name(),
            &mut None,
            &mut 0,
            IngressLimits {
                max_nodes: work - 1,
                ..limits
            }
        ),
        Err(IngressError::ResourceLimit { .. })
    ));
    assert!(
        string_push::contract_matches(
            &register(&raw, "String.push", true),
            &string_push::source_name(),
            &mut None,
            &mut 0,
            limits
        )
        .is_err()
    );
    for target in [
        "String.push",
        "String.push.match_1",
        "Char.mk",
        "UInt32.ofBitVec",
        "BitVec.ofFin",
        "Fin.mk",
    ] {
        let altered = raw
            .constants()
            .fold(Environment::new(), |environment, (label, info)| {
                let mut info = info.clone();
                if label == &name(target) {
                    match &mut info {
                        ConstantInfo::Defn(value) => value.value = c("Nat.zero"),
                        ConstantInfo::Ctor(value) => value.num_fields += 1,
                        _ => unreachable!("fixed contract mutation"),
                    }
                }
                environment.add_decl(info).unwrap()
            });
        assert!(
            string_push::contract_matches(
                &register(&altered, "String.push", false),
                &string_push::source_name(),
                &mut None,
                &mut 0,
                limits
            )
            .is_err(),
            "mutated {target}"
        );
    }
    let mut preparation = Preparation::new(&environment, limits);
    assert!(
        preparation
            .string_push_call(&c("String.push"), &[])
            .unwrap()
            .is_some()
    );
    assert!(
        preparation
            .string_push_call(
                &Expr::const_(Name::from_components(["String.push"]), vec![]),
                &[]
            )
            .unwrap()
            .is_none()
    );
    let binding = preparation
        .string_push_intrinsic_binding(&name(PRIMITIVE))
        .unwrap();
    assert_eq!(binding.arguments, [ValueType::String, ValueType::Nat]);
    assert_eq!(
        binding.argument_ownership,
        [ArgumentOwnership::Owned, ArgumentOwnership::Scalar]
    );
    assert_eq!(binding.result, ValueType::String);
    assert_eq!(binding.effect, EffectClass::Pure);
    assert_eq!(
        preparation.value_type(&c("Char")).unwrap(),
        Some(ValueType::Constructor)
    );
}

#[test]
fn checked_string_push_preserves_characters_partial_applications_and_replay() {
    let Some(raw) = raw_pin_environment() else {
        return;
    };
    let engine = Engine::from_environment(register(&raw, "String.push", false));
    let root = engine.logical_root(&KVMap::new());
    let cases = [
        ("#eval String.push \"λ\" (Char.ofNat 128578)", "λ🙂"),
        ("#eval \"snow\".push (Char.ofNat 9731)", "snow☃"),
        ("#eval String.push \"zero\" (Char.ofNat 0)", "zero\0"),
        (
            "#eval String.push \"limit\" (Char.ofNat 1114111)",
            "limit\u{10ffff}",
        ),
        (
            "def pushAlias : String → Char → String := String.push\n#eval pushAlias \"left\" (Char.ofNat 955)",
            "leftλ",
        ),
        (
            "def appendMark : Char → String := String.push \"saved\"\n#eval appendMark (Char.ofNat 128578)",
            "saved🙂",
        ),
        (
            "def nestedPush (s : String) (c : Char) : String := let append := String.push s; append c\n#eval nestedPush \"nested\" (Char.ofNat 9731)",
            "nested☃",
        ),
        ("#eval String.push \"λ\" '🙂'", "λ🙂"),
        ("#eval \"snow\".push '☃'", "snow☃"),
        ("#eval String.push \"zero\" '\\x00'", "zero\0"),
        ("#eval String.push \"surrogate\" '\\uD800'", "surrogate\0"),
        ("#eval String.push \"line\" '\\n'", "line\n"),
        ("#eval String.push \"heart\" '\\u2665'", "heart♥"),
        (
            "def quotedPushAlias : String → Char → String := String.push\n#eval quotedPushAlias \"left\" 'λ'",
            "leftλ",
        ),
        (
            "def quotedAppendMark : Char → String := String.push \"saved\"\n#eval quotedAppendMark '🙂'",
            "saved🙂",
        ),
        (
            "def quotedNestedPush (s : String) (c : Char) : String := let append := String.push s; append c\n#eval quotedNestedPush \"nested\" '☃'",
            "nested☃",
        ),
    ];
    for (source, expected) in cases {
        let batch = run(&engine, source);
        let index = batch.batch.source_evaluation_indices[0];
        let execution = &batch.batch.executions[index];
        // #eval's auxiliary is unsafe at the pin (BuiltinEvalCommand.lean:92).
        assert_eq!(
            execution.checker.ground,
            CheckerAdmissionGround::UnsafeQuarantine
        );
        assert_result(&execution.exit, expected);
        assert_row(execution);
        let replay = execute_flbc_artifact(
            &execution.flbc_artifact,
            &KVMap::new(),
            FlbcExecutionLimits::default(),
        )
        .unwrap()
        .into_complete()
        .unwrap();
        assert_result(&replay, expected);
        let repeated = run(&engine, source);
        let next = repeated.batch.source_evaluation_indices[0];
        assert_eq!(
            execution.flbc_artifact,
            repeated.batch.executions[next].flbc_artifact
        );
        assert_eq!(engine.logical_root(&KVMap::new()), root);
    }
}

#[test]
fn pinned_io_println_uses_string_push_and_writes_one_newline_per_execution() {
    const CHILD: &str = "FLN_STRING_PUSH_PRINTLN_CHILD";
    if std::env::var_os(CHILD).is_none() {
        if std::env::var_os("FLN_REFERENCE_LIB").is_none() {
            assert!(
                std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
                "the pinned Reference library is required"
            );
            return;
        }
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "runtime::string_push::tests::pinned_io_println_uses_string_push_and_writes_one_newline_per_execution", "--nocapture"])
            .env(CHILD, "1").output().unwrap();
        assert!(
            output.status.success(),
            "{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        let bytes = String::from_utf8(output.stdout).unwrap();
        assert_eq!(bytes.matches("fln-println-marker-λ🙂\n").count(), 3);
        assert_eq!(bytes.matches("fln-println-dormant-marker").count(), 0);
        assert_eq!(
            bytes.matches("fln-println-ordinary-dormant-marker").count(),
            0
        );
        assert_eq!(
            bytes.matches("fln-println-ordinary-marker-λ🙂\n").count(),
            1
        );
        assert_eq!(bytes.matches("fln-println-do-marker-☃\n").count(), 1);
        return;
    }
    let raw = crate::runtime::stdout::activate_io_instances(raw_pin_environment().unwrap());
    let environment = register(&register(&raw, "String.push", false), "IO.getStdout", false);
    let engine = Engine::from_environment(environment);
    let deferred = run(
        &engine,
        "def savedPrintln : IO Unit := @IO.println String instToStringString \"fln-println-dormant-marker\"\ndef savedOrdinaryPrintln : IO Unit := IO.println \"fln-println-ordinary-dormant-marker\"",
    );
    for execution in &deferred.batch.executions {
        let VmExit::Returned(returned) = &execution.exit else {
            panic!("deferred println must return its action");
        };
        assert!(returned.value.closure_shell_parts().is_some());
    }
    let batch = run(
        &engine,
        "#eval @IO.println String instToStringString \"fln-println-marker-λ🙂\"",
    );
    let execution = &batch.batch.executions[batch.batch.source_evaluation_indices[0]];
    assert_row(execution);
    assert_io_unit_packet(&execution.exit);
    for _ in 0..2 {
        let replay = execute_flbc_artifact(
            &execution.flbc_artifact,
            &KVMap::new(),
            FlbcExecutionLimits::default(),
        )
        .unwrap()
        .into_complete()
        .unwrap();
        assert_io_unit_packet(&replay);
    }
    for source in [
        "#eval IO.println \"fln-println-ordinary-marker-λ🙂\"",
        "#eval do IO.println \"fln-println-do-marker-☃\"",
    ] {
        let batch = run(&engine, source);
        let execution = &batch.batch.executions[batch.batch.source_evaluation_indices[0]];
        assert_eq!(
            execution.checker.ground,
            CheckerAdmissionGround::UnsafeQuarantine
        );
        assert_row(execution);
        assert_io_unit_packet(&execution.exit);
    }
}
