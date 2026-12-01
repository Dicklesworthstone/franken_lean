//! Every module in a closed set must establish its declarations from its own imports.
#![forbid(unsafe_code)]

use fln_admission::{
    Admitted, OleanCheckError, OleanCheckLimits, OleanFrontierJobs, OleanModuleInput,
};
use fln_core::{expr::Expr, level::Level, name::Name, options::KVMap};
use fln_env::constants::{AxiomVal, ConstantInfo, ConstantVal, TheoremVal};
use fln_env::environment::Environment;
use fln_kernel::verdict::Budget;
use fln_olean::format::{OLEAN_ACCEPTED_VERSIONS, PIN_COMMIT, PIN_TAG, REGION_ALIGN};
use fln_olean::region::ModuleImport;
use fln_olean::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget, encode_module};

fn name(text: &str) -> Name {
    Name::from_components([text])
}

fn reference(text: &str) -> Expr {
    Expr::const_(name(text), vec![])
}

fn header(text: &str, type_: Expr) -> ConstantVal {
    ConstantVal {
        name: name(text),
        level_params: vec![],
        type_,
    }
}

fn axiom(text: &str, type_: Expr) -> ConstantInfo {
    ConstantInfo::Axiom(AxiomVal {
        base: header(text, type_),
        is_unsafe: false,
    })
}

fn module(text: &str, constants: &[ConstantInfo], imports: &[&str]) -> (Name, Vec<u8>) {
    let imports: Vec<_> = imports
        .iter()
        .map(|text| ModuleImport {
            module: name(text),
            import_all: false,
            is_exported: false,
            is_meta: false,
        })
        .collect();
    let artifact = encode_module(
        ModuleWriteInput {
            is_module: false,
            imports: &imports,
            constants,
            extra_const_names: &[],
        },
        OleanWriteHeader {
            version: OLEAN_ACCEPTED_VERSIONS[0],
            flags: 1,
            lean_version: PIN_TAG.trim_start_matches('v'),
            githash: PIN_COMMIT,
            base_addr: 2 * REGION_ALIGN as u64,
        },
        WriteBudget::default(),
    )
    .unwrap();
    (name(text), artifact.bytes)
}

fn inputs(set: &[(Name, Vec<u8>)]) -> Vec<OleanModuleInput<'_>> {
    set.iter()
        .map(|(name, artifact)| OleanModuleInput {
            name,
            artifact,
            server_artifact: None,
            private_artifact: None,
        })
        .collect()
}

fn limits(set: &[(Name, Vec<u8>)]) -> OleanCheckLimits {
    OleanCheckLimits::new(
        set.iter().map(|(_, bytes)| bytes.len()).sum(),
        Budget::for_stack_bytes(2 * 1024 * 1024),
    )
}

fn empty() -> Admitted {
    Admitted {
        environment: Environment::new(),
        checker_environment: None,
        imported_modules: Default::default(),
        imported_environment: None,
        imported_module_dependencies: Default::default(),
        executable_opaques: Default::default(),
        runtime_initializers: Default::default(),
        options: KVMap::new(),
    }
}

#[test]
fn sibling_theorems_cannot_borrow_unimported_proofs_at_any_worker_count() {
    let options = KVMap::new();
    let seed = [module(
        "Seed",
        &[axiom("S", Expr::sort(Level::zero()))],
        &[],
    )];
    let mut seeded = empty()
        .check_olean_modules(&inputs(&seed), &options, limits(&seed))
        .unwrap()
        .into_complete()
        .unwrap()
        .engine;
    // Also exercise a nonempty caller base whose checker cache must be populated.
    seeded.checker_environment = None;
    for base in [empty(), seeded] {
        let mut root = vec![axiom("P", Expr::sort(Level::zero()))];
        if !base.environment.is_empty() {
            root.push(axiom("s", reference("S")));
        }
        let theorem = || {
            ConstantInfo::Thm(TheoremVal {
                base: header("t", reference("P")),
                value: reference("p"),
                all: vec![],
            })
        };
        for importing in [false, true] {
            // A and B present byte-identical theorems. A checked its proof using
            // its own axiom p. B may use p only through an actual import edge.
            let set = [
                module(
                    "B",
                    &[theorem()],
                    &[if importing { "Bridge" } else { "Root" }],
                ),
                module("A", &[axiom("p", reference("P")), theorem()], &["Root"]),
                module("Bridge", &[], &["A"]),
                module("Root", &root, &[]),
            ];
            for threads in [1_usize, 3] {
                let jobs = OleanFrontierJobs {
                    threads: threads.try_into().unwrap(),
                    worker_stack_bytes: 2 * 1024 * 1024,
                };
                let answer = base.check_olean_modules_scheduled(
                    &inputs(&set),
                    &options,
                    limits(&set),
                    jobs,
                    None,
                );
                if importing {
                    let checked = answer.unwrap().into_complete().unwrap();
                    assert!(checked.engine.environment.contains(&name("t")));
                    if !base.environment.is_empty() {
                        let wire = fln_admission::decode_checker_name(
                            &name("S"),
                            limits(&set).admission.checker.decode,
                        )
                        .unwrap();
                        assert!(
                            checked
                                .engine
                                .checker_environment
                                .unwrap()
                                .find(&wire)
                                .is_some()
                        );
                    }
                } else {
                    assert!(
                        matches!(answer,Err(OleanCheckError::MissingConstants {ref declaration, ref names}) if declaration == &name("t") && names == &[name("p")]),
                        "unimported witness at {threads} threads: {answer:?}"
                    );
                }
                assert!(!base.environment.contains(&name("t")));
            }
        }
    }
}
