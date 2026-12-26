//! These raw-artifact fixtures test recognition, not module admission.

use super::*;

const METHODS: [&str; 21] = [
    "ofBitVec",
    "toBitVec",
    "ofNatLT",
    "ofNat",
    "toNat",
    "add",
    "sub",
    "mul",
    "div",
    "mod",
    "land",
    "lor",
    "xor",
    "shiftLeft",
    "shiftRight",
    "complement",
    "neg",
    "log2",
    "decEq",
    "decLt",
    "decLe",
];

fn name(label: &str) -> Name {
    Name::from_components(label.split('.'))
}

/// The declarations of the pinned modules that define `UInt64`, without attributes.
fn pinned() -> Option<Environment> {
    let Some(library) = std::env::var_os("FLN_REFERENCE_LIB").map(std::path::PathBuf::from) else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "the pinned Reference library is required"
        );
        eprintln!("SKIP: pinned Reference lib/lean is absent");
        return None;
    };
    let limits = OleanDecodeLimits::new(256 * 1024 * 1024);
    let mut environment = Environment::new();
    let mut pending = ["Init.Data.UInt.Log2", "Init.Data.UInt.Basic"]
        .map(|module| (name(module), false))
        .to_vec();
    let mut seen = HashSet::new();
    while let Some((module, imported)) = pending.pop() {
        if !imported && !seen.insert(module.clone()) {
            continue;
        }
        let path = library
            .join(module.to_display_string().replace('.', "/"))
            .with_extension("olean");
        let public = std::fs::read(&path).unwrap();
        if !imported {
            let imports = olean_module_imports(&public, limits).unwrap();
            pending.push((module, true));
            pending.extend(imports.into_iter().rev().map(|module| (module, false)));
            continue;
        }
        let server = std::fs::read(path.with_extension("olean.server")).unwrap();
        let private = std::fs::read(path.with_extension("olean.private")).unwrap();
        let decoded = decode_olean_module_artifacts(&public, &server, &private, limits).unwrap();
        for info in decoded.constants {
            if !environment.contains(info.name()) {
                environment = environment.add_decl(info).unwrap();
            }
        }
    }
    Some(environment)
}

/// Give every word operation its pinned attribute, except that `foreign` names
/// something else.
pub(crate) fn registered(environment: &Environment, foreign: Option<&str>) -> Environment {
    METHODS
        .into_iter()
        .fold(environment.clone(), |environment, method| {
            let label = format!("UInt64.{method}");
            let row = fln_vm::extern_table_generated::EXTERN_ROWS
                .iter()
                .find(|row| row.name == label)
                .unwrap_or_else(|| panic!("{label} has no native row"));
            fln_elab::externs::register(
                &environment,
                &name(&label),
                vec![fln_elab::externs::ExternEntry::Standard {
                    backend: name("all"),
                    symbol: if foreign == Some(method) {
                        "somebody_elses_word".to_owned()
                    } else {
                        row.symbol.to_owned()
                    },
                }],
            )
            .unwrap()
        })
}

/// The pinned `UInt64` with its attributes, for these tests and the compiler's.
pub(crate) fn environment() -> Option<Environment> {
    pinned().map(|environment| registered(&environment, None))
}

pub(crate) fn replace(
    environment: &Environment,
    target: &str,
    change: impl Fn(ConstantInfo) -> ConstantInfo,
) -> Environment {
    let target = name(target);
    assert!(environment.contains(&target));
    environment
        .constants()
        .fold(Environment::new(), |output, (name, info)| {
            let info = if *name == target {
                change(info.clone())
            } else {
                info.clone()
            };
            output.add_decl(info).unwrap()
        })
}

/// The same definition with another body. Nothing here checks that it still fits.
pub(crate) fn emptied(info: ConstantInfo) -> ConstantInfo {
    match info {
        ConstantInfo::Defn(mut value) => {
            value.value = Expr::sort(Level::zero());
            ConstantInfo::Defn(value)
        }
        other => panic!("{:?} is not a definition", other.name()),
    }
}

fn verdict(
    environment: &Environment,
    method: &str,
    initializers: Option<&BTreeSet<Name>>,
) -> Result<bool, IngressError> {
    matches(
        environment,
        &name(&format!("UInt64.{method}")),
        &mut Verified::default(),
        initializers,
        &mut None,
        &mut 0,
        IngressLimits::default(),
    )
}

fn recognized(environment: &Environment) -> Vec<&'static str> {
    METHODS
        .into_iter()
        .filter(|method| verdict(environment, method, None).unwrap())
        .collect()
}

#[test]
fn the_inventory_names_every_operation_and_enters_no_proof() {
    for method in METHODS {
        assert!(
            inventory()
                .get(&name(&format!("UInt64.{method}")))
                .is_some_and(Option::is_some),
            "{method}"
        );
    }
    assert!(inventory().values().any(Option::is_none));
    assert_eq!(inventory().len(), DEPENDENCIES.lines().count());
}

#[test]
fn an_operation_is_native_only_while_all_it_computes_with_is_pinned() {
    let Some(raw) = pinned() else {
        return;
    };
    assert_eq!(recognized(&raw), [""; 0], "each one needs its attribute");
    let environment = registered(&raw, None);
    assert_eq!(recognized(&environment), METHODS);

    // Changed: the operation, a helper two levels down, one that all of them reach.
    let without = |missing: &[&str]| -> Vec<&str> {
        METHODS
            .into_iter()
            .filter(|method| !missing.contains(method))
            .collect()
    };
    let changed = |target| registered(&replace(&raw, target, emptied), None);
    assert_eq!(recognized(&changed("UInt64.add")), without(&["add"]));
    // A shift takes its distance modulo the width.
    assert_eq!(
        recognized(&changed("BitVec.umod")),
        without(&["mod", "shiftLeft", "shiftRight"])
    );
    // `log2` goes through `UInt64.toFin : UInt64 → Fin UInt64.size`.
    assert_eq!(
        recognized(&changed("UInt64.size")),
        without(&["ofNatLT", "log2"])
    );
    let family = replace(&raw, "UInt64.ofBitVec", |info| match info {
        ConstantInfo::Ctor(mut value) => {
            value.num_fields += 1;
            ConstantInfo::Ctor(value)
        }
        other => panic!("{:?} is not a constructor", other.name()),
    });
    assert_eq!(recognized(&registered(&family, None)), [""; 0]);

    // Another symbol is another implementation, which must not be replaced.
    let foreign = registered(&raw, Some("mul"));
    assert!(matches!(
        verdict(&foreign, "mul", None),
        Err(IngressError::UnsupportedNode {
            kind: "native extern attribute does not match the supported ABI"
        })
    ));
    assert_eq!(verdict(&foreign, "add", None), Ok(true));

    // An initializer decides the value of what it initializes.
    let initialized = BTreeSet::from([name("BitVec.add")]);
    assert_eq!(verdict(&environment, "add", Some(&initialized)), Ok(false));
    assert_eq!(verdict(&environment, "sub", Some(&initialized)), Ok(true));
}

#[test]
fn a_theorem_may_be_exported_as_an_axiom_but_not_become_data() {
    let Some(raw) = pinned() else {
        return;
    };
    let mut theorems = 0;
    let mut with_theorems_as = |shape: fn(ConstantVal) -> ConstantInfo| {
        theorems = 0;
        let environment = raw
            .constants()
            .fold(Environment::new(), |output, (_, info)| {
                let info = match info {
                    ConstantInfo::Thm(value) => {
                        theorems += 1;
                        shape(value.base.clone())
                    }
                    other => other.clone(),
                };
                output.add_decl(info).unwrap()
            });
        assert!(theorems > 0);
        recognized(&registered(&environment, None))
    };
    let axioms = with_theorems_as(|base| {
        ConstantInfo::Axiom(AxiomVal {
            base,
            is_unsafe: false,
        })
    });
    assert_eq!(axioms, METHODS);
    let data = with_theorems_as(|base| {
        ConstantInfo::Opaque(OpaqueVal {
            base,
            value: Expr::sort(Level::zero()),
            is_unsafe: false,
            all: Vec::new(),
        })
    });
    assert!(data.len() < METHODS.len(), "{data:?}");
}

#[test]
fn an_unfinished_walk_vouches_for_nothing() {
    let Some(environment) = environment() else {
        return;
    };
    let label = name("UInt64.mul");
    let walk = |verified: &mut Verified, max_nodes| {
        let mut visited = 0;
        let outcome = matches(
            &environment,
            &label,
            verified,
            None,
            &mut None,
            &mut visited,
            IngressLimits {
                max_nodes,
                ..IngressLimits::default()
            },
        );
        (outcome, visited)
    };
    let mut verified = Verified::default();
    let (outcome, work) = walk(&mut verified, IngressLimits::default().max_nodes);
    assert_eq!(outcome, Ok(true));
    // What is known already is not walked again.
    let (again, less) = walk(&mut verified, IngressLimits::default().max_nodes);
    assert_eq!(again, Ok(true));
    assert!(less < work / 2, "{less} of {work}");
    for allowance in [0, less - 1, work / 2, work - 1] {
        let mut verified = Verified::default();
        assert!(matches!(
            walk(&mut verified, allowance).0,
            Err(IngressError::ResourceLimit { .. })
        ));
        assert!(verified.0.is_empty());
    }
}
