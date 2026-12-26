//! Pure native words retain their complete checked logical model without
//! depending on an IO world or on byte-buffer packing.
//!
//! The base inventory is the complete type/body/recursor and constructor/mutual
//! membership closure of WORD_HELPERS, decoded from SUITE.lock's artifacts.
//! The printing inventory adds the rest of USize.repr's closure, including
//! its decimal conversion, String model, and UTF-8 proof. Comparison data are
//! never installed as declarations and never grant admission.
use super::*;

const DEPENDENCIES: &str = include_str!("word/dependencies.txt");
const REPR_DEPENDENCIES: &str = include_str!("word/repr_dependencies.txt");
const PLATFORM_DEPENDENCIES: &str = include_str!("word/platform_dependencies.txt");
const BOUNDED_DEPENDENCIES: &str = include_str!("word/bounded_dependencies.txt");
const WORD_HELPERS: [&str; 3] = ["USize.ofBitVec", "USize.ofNat", "USize.toNat"];

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PlatformPredicate {
    Windows,
    Osx,
    Linux,
    Emscripten,
}

impl PlatformPredicate {
    #[cfg(test)]
    pub(crate) const ALL: [Self; 4] = [Self::Windows, Self::Osx, Self::Linux, Self::Emscripten];

    pub(crate) fn from_name(requested: &Name) -> Option<Self> {
        static NAMED: crate::spelled::Named<PlatformPredicate> = crate::spelled::Named::new();
        let all = [Self::Windows, Self::Osx, Self::Linux, Self::Emscripten];
        NAMED.find(requested, &all, Self::source_name)
    }

    pub(crate) fn source_name(self) -> Name {
        let leaf = match self {
            Self::Windows => "getIsWindows",
            Self::Osx => "getIsOSX",
            Self::Linux => "getIsLinux",
            Self::Emscripten => "getIsEmscripten",
        };
        Name::from_components(["System", "Platform", leaf])
    }

    pub(crate) fn index(self) -> usize {
        self as usize
    }
}

fn platform_unit_models() -> [ConstantInfo; 3] {
    let universe = name("u");
    let level = Level::param(universe.clone());
    [
        ConstantInfo::Defn(DefinitionVal {
            base: ConstantVal {
                name: name("Unit"),
                level_params: Vec::new(),
                type_: Expr::sort(Level::one()),
            },
            value: Expr::const_(name("PUnit"), vec![Level::one()]),
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: vec![name("Unit")],
        }),
        ConstantInfo::Induct(InductiveVal {
            base: ConstantVal {
                name: name("PUnit"),
                level_params: vec![universe.clone()],
                type_: Expr::sort(level.clone()),
            },
            num_params: 0,
            num_indices: 0,
            all: vec![name("PUnit")],
            ctors: vec![name("PUnit.unit")],
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }),
        ConstantInfo::Ctor(ConstructorVal {
            base: ConstantVal {
                name: name("PUnit.unit"),
                level_params: vec![universe],
                type_: Expr::const_(name("PUnit"), vec![level]),
            },
            induct: name("PUnit"),
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            is_unsafe: false,
        }),
    ]
}

fn platform_predicate_model(predicate: PlatformPredicate) -> ConstantInfo {
    let requested = predicate.source_name();
    let type_ = pi(c("Unit"), c("Bool"), BinderInfo::Default);
    let dictionary = apply(
        Expr::const_(name("Pi.instInhabited"), vec![Level::one(), Level::one()]),
        [
            c("Unit"),
            Expr::lam(Name::anonymous(), c("Unit"), c("Bool"), BinderInfo::Default),
            Expr::lam(
                Name::anonymous(),
                c("Unit"),
                c("instInhabitedBool"),
                BinderInfo::Default,
            ),
        ],
    );
    let value = apply(
        Expr::const_(name("Inhabited.default"), vec![Level::one()]),
        [type_.clone(), dictionary],
    );
    ConstantInfo::Opaque(OpaqueVal {
        base: ConstantVal {
            name: requested.clone(),
            level_params: Vec::new(),
            type_,
        },
        value,
        is_unsafe: false,
        all: vec![requested],
    })
}

fn check_platform_symbol_metadata(
    environment: &Environment,
    symbol: &Name,
    initializers: Option<&BTreeSet<Name>>,
    externs: &mut Option<fln_elab::externs::ExternTable>,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<(), IngressError> {
    if initializers.is_some_and(|names| names.contains(symbol)) {
        return Err(IngressError::UnsupportedNode {
            kind: "native platform predicate cannot bypass a runtime initializer",
        });
    }
    check_selected_extern_attribute(environment, symbol, externs, visited, limits)
}

pub(crate) fn platform_predicate_matches(
    environment: &Environment,
    predicate: PlatformPredicate,
    initializers: Option<&BTreeSet<Name>>,
    externs: &mut Option<fln_elab::externs::ExternTable>,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<bool, IngressError> {
    let requested = predicate.source_name();
    if !extern_attribute_matches(environment, &requested, true, externs, visited, limits)? {
        return Ok(false);
    }
    let unsupported = || IngressError::UnsupportedNode {
        kind: "native platform predicate does not match its complete checked contract",
    };
    let model = platform_predicate_model(predicate);
    let unit_models = platform_unit_models();
    let inhabited_models = crate::source_intrinsics::string_internal::inhabited_function_support();
    let bool_models = crate::source_intrinsics::string_internal::boolean_support();
    {
        let mut comparison = Comparison { visited, limits };
        if !comparison.constant(environment, model.clone())? {
            return Err(unsupported());
        }
        for expected in &unit_models {
            if !comparison.constant(environment, expected.clone())? {
                return Err(unsupported());
            }
        }
        for expected in inhabited_models.iter().chain(&bool_models) {
            if !comparison.declaration(environment, expected.clone())? {
                return Err(unsupported());
            }
        }
    }
    check_platform_symbol_metadata(
        environment,
        &requested,
        initializers,
        externs,
        visited,
        limits,
    )?;
    for expected in &unit_models {
        check_platform_symbol_metadata(
            environment,
            expected.name(),
            initializers,
            externs,
            visited,
            limits,
        )?;
    }
    for declaration in inhabited_models.iter().chain(&bool_models) {
        match declaration {
            Declaration::Defn(value) => check_platform_symbol_metadata(
                environment,
                &value.base.name,
                initializers,
                externs,
                visited,
                limits,
            )?,
            Declaration::Opaque(value) => check_platform_symbol_metadata(
                environment,
                &value.base.name,
                initializers,
                externs,
                visited,
                limits,
            )?,
            Declaration::Inductive(block) => {
                for item in block
                    .types
                    .iter()
                    .map(|item| &item.base.name)
                    .chain(block.ctors.iter().map(|item| &item.base.name))
                    .chain(block.recursors.iter().map(|item| &item.base.name))
                {
                    check_platform_symbol_metadata(
                        environment,
                        item,
                        initializers,
                        externs,
                        visited,
                        limits,
                    )?;
                }
            }
            Declaration::Axiom(value) => check_platform_symbol_metadata(
                environment,
                &value.base.name,
                initializers,
                externs,
                visited,
                limits,
            )?,
            Declaration::Thm(value) => check_platform_symbol_metadata(
                environment,
                &value.base.name,
                initializers,
                externs,
                visited,
                limits,
            )?,
            Declaration::Quotient(values) => {
                for value in values {
                    check_platform_symbol_metadata(
                        environment,
                        &value.base.name,
                        initializers,
                        externs,
                        visited,
                        limits,
                    )?;
                }
            }
            Declaration::Mutual(values) => {
                for value in values {
                    check_platform_symbol_metadata(
                        environment,
                        &value.base.name,
                        initializers,
                        externs,
                        visited,
                        limits,
                    )?;
                }
            }
        }
    }
    Ok(true)
}

pub(crate) fn bounded_word_matches(
    environment: &Environment,
    implementations: &fln_elab::implemented_by::ImplementedByTable,
    initializers: Option<&BTreeSet<Name>>,
    externs: &mut Option<fln_elab::externs::ExternTable>,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<(), IngressError> {
    if !BOUNDED_DEPENDENCIES
        .lines()
        .any(|row| row.starts_with("s:USize/s:ofNatLT\t"))
    {
        return Err(IngressError::UnsupportedNode {
            kind: "USize.ofNatLT requires its complete dependency inventory",
        });
    }
    crate::source_intrinsics::array_iteration::matches_inventory(
        BOUNDED_DEPENDENCIES,
        environment,
        implementations,
        initializers,
        externs,
        visited,
        limits,
    )
    .map_err(|error| match error {
        IngressError::UnsupportedNode { .. } => IngressError::UnsupportedNode {
            kind: "USize.ofNatLT differs from its complete pinned model or execution metadata",
        },
        error => error,
    })
}

fn dependencies_match(
    environment: &Environment,
    inventory: &str,
    externs: &mut Option<fln_elab::externs::ExternTable>,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<(), IngressError> {
    if inventory.trim().is_empty() {
        return Err(IngressError::UnsupportedNode {
            kind: "pure word conversion requires its exact dependency inventory",
        });
    }
    for line in inventory.lines() {
        charge_catalog_node(visited, limits)?;
        let (encoded, digest) = line
            .split_once('\t')
            .expect("fixed pure word dependency row");
        let dependency = dependency_name(encoded, visited, limits)?;
        if environment
            .decl_digest(&dependency)
            .is_none_or(|actual| actual.to_hex() != digest)
        {
            return Err(IngressError::UnsupportedNode {
                kind: "pure word dependency differs from the exact pinned model",
            });
        }
        // Digests intentionally omit extension journals. An explicit foreign
        // helper extern cannot inherit the native model's selected contract.
        check_selected_extern_attribute(environment, &dependency, externs, visited, limits)?;
    }
    Ok(())
}

pub(crate) fn word_matches(
    environment: &Environment,
    requested: &Name,
    externs: &mut Option<fln_elab::externs::ExternTable>,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<bool, IngressError> {
    let platform = requested == &name("System.Platform.getNumBits");
    if !platform
        && ![name("USize.ofNat"), name("USize.toNat"), name("USize.repr")].contains(requested)
    {
        return Ok(false);
    }
    if !extern_attribute_matches(environment, requested, true, externs, visited, limits)? {
        return Ok(false);
    }
    if platform {
        // This opaque producer belongs to Prelude itself. Its own complete
        // model establishes Unit, Subtype and the 32-or-64-bit proposition;
        // it needs neither a file world nor the later USize conversion externs.
        dependencies_match(environment, PLATFORM_DEPENDENCIES, externs, visited, limits)?;
        return Ok(true);
    }
    dependencies_match(environment, DEPENDENCIES, externs, visited, limits)?;
    // The shared layout may later serve any word conversion. Establish all
    // three native helper entries before allowing that layout to be cached.
    for helper in WORD_HELPERS {
        if !extern_attribute_matches(environment, &name(helper), true, externs, visited, limits)? {
            return Err(IngressError::UnsupportedNode {
                kind: "pure word conversion requires each native helper extern",
            });
        }
    }
    if requested == &name("USize.repr") {
        // The caller keeps a separate printing-validation bit: constructing
        // the basic word cache cannot skip this root's metadata or model.
        dependencies_match(environment, REPR_DEPENDENCIES, externs, visited, limits)?;
    }
    Ok(true)
}

#[cfg(test)]
mod tests;
