use super::*;
use crate::{Budget, EngineAdmissionLimits};
use fln_core::expr::Expr;
use fln_core::level::Level;
use fln_env::constants::{
    AxiomVal, ConstantVal, DefinitionSafety, DefinitionVal, OpaqueVal, ReducibilityHints,
    TheoremVal,
};
use fln_olean::source_extensions::OriginalConstKind;
use std::sync::OnceLock;

fn name(value: &str) -> Name {
    Name::from_components(["Library", value])
}

fn limits() -> EngineAdmissionLimits {
    EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
}

fn base(spelling: &str, type_: Expr) -> ConstantVal {
    ConstantVal {
        name: name(spelling),
        level_params: Vec::new(),
        type_,
    }
}

fn definition(spelling: &str) -> Declaration {
    Declaration::Defn(DefinitionVal {
        base: base(spelling, Expr::sort(Level::one())),
        value: Expr::sort(Level::zero()),
        hints: ReducibilityHints::Opaque,
        safety: DefinitionSafety::Safe,
        all: vec![name(spelling)],
    })
}

fn admit(engine: &Engine, candidates: &[Declaration]) -> Engine {
    engine
        .admit_declarations(candidates, &KVMap::new(), limits())
        .unwrap()
        .into_complete()
        .unwrap()
        .engine
}

fn checked_worlds() -> &'static (Environment, Environment, Environment) {
    static WORLDS: OnceLock<(Environment, Environment, Environment)> = OnceLock::new();
    WORLDS.get_or_init(|| {
        let origin = admit(
            &Engine::builder().build_empty(),
            &[
                Declaration::Axiom(AxiomVal {
                    base: base("P", Expr::sort(Level::zero())),
                    is_unsafe: false,
                }),
                Declaration::Axiom(AxiomVal {
                    base: base("witness", Expr::const_(name("P"), Vec::new())),
                    is_unsafe: false,
                }),
            ],
        );
        let candidates = [
            definition("function"),
            Declaration::Thm(TheoremVal {
                base: base("theorem", Expr::const_(name("P"), Vec::new())),
                value: Expr::const_(name("witness"), Vec::new()),
                all: vec![name("theorem")],
            }),
            Declaration::Opaque(OpaqueVal {
                base: base("opaque", Expr::sort(Level::one())),
                value: Expr::sort(Level::zero()),
                is_unsafe: false,
                all: vec![name("opaque")],
            }),
            Declaration::Axiom(AxiomVal {
                base: base("actualAxiom", Expr::sort(Level::one())),
                is_unsafe: false,
            }),
            definition("exposed"),
            definition("privateOnly"),
        ];
        let private = admit(&origin, &candidates);
        let public_candidates: Vec<_> = candidates
            .iter()
            .filter_map(|candidate| {
                let base = match candidate {
                    Declaration::Defn(value) if value.base.name == name("privateOnly") => {
                        return None;
                    }
                    Declaration::Defn(value) if value.base.name == name("exposed") => {
                        return Some(candidate.clone());
                    }
                    Declaration::Defn(value) => value.base.clone(),
                    Declaration::Thm(value) => value.base.clone(),
                    Declaration::Opaque(value) => value.base.clone(),
                    Declaration::Axiom(value) => value.base.clone(),
                    _ => unreachable!("the fixture contains simple declarations"),
                };
                Some(Declaration::Axiom(AxiomVal {
                    base,
                    is_unsafe: false,
                }))
            })
            .collect();
        let public = admit(&origin, &public_candidates);
        (
            origin.environment().clone(),
            private.environment().clone(),
            public.environment().clone(),
        )
    })
}

fn fixture() -> (ArtifactData, ArtifactData, Meter) {
    let (base, private, public) = checked_worlds();
    let artifact = |environment: &Environment| ArtifactData {
        name: Name::from_components(["Library"]),
        imports: Vec::new(),
        constants: environment
            .constants_added_since(base)
            .map(|(_, constant)| constant.clone())
            .collect(),
        metadata: SourceMetadata::default(),
    };
    (
        artifact(public),
        artifact(private),
        Meter {
            work: 0,
            bytes: 0,
            limits: SourceModuleCheckLimits::new(crate::SourceCheckLimits::new(limits())),
        },
    )
}

#[test]
fn original_kinds_preserve_hidden_definitions_theorems_and_opaques_in_both_views() {
    let (mut public, mut private, mut meter) = fixture();
    capture(&mut public, &mut private, &mut meter).unwrap();
    assert_eq!(
        public.metadata.original_const_kinds,
        private.metadata.original_const_kinds
    );
    let kinds: BTreeMap<_, _> = public
        .metadata
        .original_const_kinds
        .iter()
        .map(|entry| (entry.declaration.clone(), entry.kind))
        .collect();
    assert_eq!(
        kinds,
        BTreeMap::from([
            (name("function"), OriginalConstKind::Defn),
            (name("theorem"), OriginalConstKind::Thm),
            (name("opaque"), OriginalConstKind::Opaque),
        ])
    );
    for absent in ["P", "witness", "actualAxiom", "exposed", "privateOnly"] {
        assert!(!kinds.contains_key(&name(absent)));
    }
    assert!(public.metadata.original_const_kinds.windows(2).all(|pair| {
        pair[0].declaration.quick_cmp(&pair[1].declaration) == std::cmp::Ordering::Less
    }));
}

#[test]
fn original_kinds_require_the_same_checked_header_and_owned_implementation() {
    for missing in [false, true] {
        let (mut public, mut private, mut meter) = fixture();
        if missing {
            private
                .constants
                .retain(|constant| constant.name() != &name("function"));
        } else {
            let signature = public
                .constants
                .iter_mut()
                .find(|constant| constant.name() == &name("function"))
                .unwrap();
            let ConstantInfo::Axiom(signature) = signature else {
                panic!("hidden public definition has an axiom interface")
            };
            signature.base.level_params.push(name("changedUniverse"));
        }
        let error = capture(&mut public, &mut private, &mut meter).unwrap_err();
        assert_eq!(error.disposition(), ("capability", false, 5), "{error:?}");
        assert!(public.metadata.original_const_kinds.is_empty());
        assert!(private.metadata.original_const_kinds.is_empty());
    }
}

#[test]
fn original_kind_capture_preserves_work_and_byte_exhaustion() {
    for bytes in [false, true] {
        let (mut public, mut private, mut meter) = fixture();
        if bytes {
            meter.limits.max_extension_bytes = 0;
        } else {
            meter.limits.max_work = 0;
        }
        assert!(matches!(
            capture(&mut public, &mut private, &mut meter),
            Err(SourceModuleCheckError::Limit { .. })
        ));
        assert!(public.metadata.original_const_kinds.is_empty());
        assert!(private.metadata.original_const_kinds.is_empty());
    }
}
