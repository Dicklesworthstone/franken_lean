//! Independently decoded pin data tests the representation and helper boundary.
//! The fixture is comparison data, not imported declaration admission. Changed
//! helper bodies separately pass both ordinary checkers before refusal here.

use super::validate;
use crate::{Budget, Engine, EngineAdmissionLimits, EngineExecutionError, Environment, KVMap};
use fln_core::expr::{Expr, ExprNode};
use fln_core::level::Level;
use fln_core::name::Name;
use fln_elab::{externs, implemented_by, noncomputable};
use fln_env::constants::{AxiomVal, ConstantInfo, ConstantVal};
use fln_kernel::Declaration;
use fln_olean::decl::{ChainLimits, decode_chain_constants_from_parts};
use fln_olean::region::OleanView;
use fln_olean::source_extensions as metadata;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

const STACK: usize = 64 << 20;
const BYTES: usize = 64 << 20;

#[path = "coercions_model_tests.rs"]
mod coercions;

fn name(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixture() -> &'static Environment {
        static FIXTURE: OnceLock<Environment> = OnceLock::new();
        FIXTURE.get_or_init(|| {
            let exported = include_bytes!(
                "../../../../../fln-conformance/fixtures/tag_attributes/prelude.olean"
            );
            let server = include_bytes!(
                "../../../../../fln-conformance/fixtures/tag_attributes/prelude.olean.server"
            );
            let private = include_bytes!(
                "../../../../../fln-conformance/fixtures/tag_attributes/prelude.olean.private"
            );
            let decoded = decode_chain_constants_from_parts(
                exported,
                server,
                private,
                ChainLimits::new(BYTES),
            )
            .expect("independently decode all actual pinned Prelude facets");
            let mut environment = Environment::new();
            for declaration in decoded.constants {
                environment = environment.add_decl(declaration).unwrap();
            }
            let view = OleanView::parse_with_dependencies(private, &[exported, server]).unwrap();
            let blocks = view
                .extension_payloads(crate::OleanWalkBudget::default(), BYTES)
                .unwrap();
            let actual = metadata::decode(&blocks, metadata::DecodeLimits::default()).unwrap();
            for row in actual.externs {
                let entries = row
                    .entries
                    .into_iter()
                    .map(|entry| match entry {
                        metadata::ExternEntry::Adhoc { backend } => {
                            externs::ExternEntry::Adhoc { backend }
                        }
                        metadata::ExternEntry::Inline { backend, pattern } => {
                            externs::ExternEntry::Inline { backend, pattern }
                        }
                        metadata::ExternEntry::Standard { backend, symbol } => {
                            externs::ExternEntry::Standard { backend, symbol }
                        }
                        metadata::ExternEntry::Opaque => externs::ExternEntry::Opaque,
                    })
                    .collect();
                environment = externs::register(&environment, &row.declaration, entries).unwrap();
            }
            for row in actual.implemented_by {
                environment =
                    implemented_by::register(&environment, &row.declaration, &row.implementation)
                        .unwrap();
            }
            for declaration in actual.noncomputable {
                environment = noncomputable::register(&environment, &declaration).unwrap();
            }
            environment
        })
    }

    fn with_fixture(test: impl FnOnce(&Environment) + Send + 'static) {
        std::thread::Builder::new()
            .name("source-macro-model".into())
            .stack_size(STACK)
            .spawn(move || test(fixture()))
            .unwrap()
            .join()
            .unwrap();
    }

    fn declarations_without(environment: &Environment, omitted: Option<&Name>) -> Environment {
        let mut result = Environment::new();
        for (label, _) in environment.constants() {
            if omitted != Some(label) {
                result = result
                    .with_entry(environment.entry(label).unwrap())
                    .unwrap();
            }
        }
        result
    }

    fn journals(environment: &Environment, mut result: Environment) -> Environment {
        for (label, extension) in environment.extensions() {
            result = result
                .register_extension(extension.descriptor.clone())
                .unwrap();
            for row in extension.entries() {
                result = result
                    .push_extension_entry(label, row.payload.clone())
                    .unwrap();
            }
        }
        result
    }

    fn substitute(environment: &Environment, replacements: Vec<ConstantInfo>) -> Environment {
        let mut replacements: BTreeMap<_, _> = replacements
            .into_iter()
            .map(|info| (info.name().clone(), info))
            .collect();
        let mut result = Environment::new();
        for (label, _) in environment.constants() {
            result = if let Some(replacement) = replacements.remove(label) {
                result.add_decl(replacement).unwrap()
            } else {
                result
                    .with_entry(environment.entry(label).unwrap())
                    .unwrap()
            };
        }
        assert!(
            replacements.is_empty(),
            "substitutions name actual pinned declarations"
        );
        journals(environment, result)
    }

    fn refused(environment: &Environment) {
        assert!(
            matches!(
                validate(environment, &BTreeSet::new(), usize::MAX),
                Err(EngineExecutionError::NotImplemented { .. })
            ),
            "changed pin model cannot receive the native macro representation"
        );
    }

    #[test]
    fn native_quotation_model_binds_one_complete_prelude_and_its_metadata() {
        use crate::source_check::modules::SourceModuleCheckLimits;
        use crate::{SourceCheckLimits, SourceModuleInput};

        with_fixture(|pin| {
            let module = name("Init.Prelude");
            let checked = Engine::builder()
                .build_empty()
                .check_source_modules(
                    &[SourceModuleInput {
                        name: &module,
                        source: include_bytes!(
                            "../../../../../../vendor/lean4-src/src/Init/Prelude.lean"
                        ),
                    }],
                    &module,
                    &KVMap::new(),
                    SourceModuleCheckLimits::new(SourceCheckLimits::new(
                        EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK)),
                    )),
                )
                .unwrap()
                .into_complete()
                .unwrap();
            let native = checked.checked.engine.environment();
            let clean = BTreeSet::new();
            let work = validate(native, &clean, usize::MAX).unwrap();
            let parser_name = |environment: &Environment, initializers: &BTreeSet<Name>, nodes| {
                crate::runtime::Preparation::new(
                    environment,
                    crate::IngressLimits {
                        max_nodes: nodes,
                        ..Default::default()
                    },
                )
                .with_runtime_initializers(initializers)
                .checked_logical_name_constructor(&name("Lean.Name.anonymous"))
            };
            let (matched, used, _) = parser_name(native, &clean, usize::MAX).unwrap();
            assert!(matched && used >= work);
            assert!(parser_name(native, &clean, used).unwrap().0);
            let unclaimed = native
                .reset_extension_from(
                    &Environment::new(),
                    &fln_elab::computed_fields::journal_name(),
                )
                .unwrap();
            assert!(parser_name(&unclaimed, &clean, usize::MAX).is_err());
            assert!(
                parser_name(native, &clean, used - 1)
                    .unwrap_err()
                    .is_resource_exhaustion()
            );
            assert!(matches!(
                validate(native, &clean, work - 1),
                Err(EngineExecutionError::SourceScopeLimit { .. })
            ));
            // Substitute an actual valid helper from the other producer.
            // Neither the selector alone nor per-row alternatives suffice.
            for helper in ["Nat.beq", "Nat.div", "Lean.withRef"] {
                let label = name(helper);
                let foreign = pin.find(&label).unwrap();
                assert_ne!(native.find(&label), Some(foreign));
                let changed = substitute(native, vec![foreign.clone()]);
                refused(&changed);
                assert!(parser_name(&changed, &clean, usize::MAX).is_err());
            }
            let helper = name("Lean.Name.hash._mutual");
            for proof in [
                "List.get._proof_1",
                "List.get._proof_2",
                "Nat.div._proof_1",
                "Nat.modCore._proof_1",
            ] {
                let label = name(proof);
                assert!(
                    matches!(native.find(&label), Some(ConstantInfo::Thm(_))),
                    "{proof}"
                );
                refused(&journals(
                    native,
                    declarations_without(native, Some(&label)),
                ));
                assert!(matches!(
                    validate(native, &BTreeSet::from([label]), usize::MAX),
                    Err(EngineExecutionError::NotImplemented { .. })
                ));
            }
            assert!(native.contains(&helper));
            assert!(parser_name(native, &BTreeSet::from([helper.clone()]), usize::MAX).is_err());
            refused(&journals(
                native,
                declarations_without(native, Some(&helper)),
            ));
            assert!(matches!(
                validate(native, &BTreeSet::from([helper]), usize::MAX),
                Err(EngineExecutionError::NotImplemented { .. })
            ));
            assert_eq!(validate(native, &clean, work).unwrap(), work);
        });
    }

    #[test]
    fn source_macro_model_accepts_the_exact_pin_and_accounts_for_its_complete_work() {
        with_fixture(|environment| {
            let work =
                validate(environment, &BTreeSet::new(), usize::MAX).expect("actual pin model");
            assert!(work > 0);
            assert_eq!(validate(environment, &BTreeSet::new(), work).unwrap(), work);
            for maximum in [0, work - 1] {
                assert!(matches!(
                    validate(environment, &BTreeSet::new(), maximum),
                    Err(EngineExecutionError::SourceScopeLimit { .. })
                ));
            }
            let unrelated = environment
                .add_decl(ConstantInfo::Axiom(AxiomVal {
                    base: ConstantVal {
                        name: name("Unrelated.macroModelDeclaration"),
                        level_params: Vec::new(),
                        type_: Expr::sort(Level::one()),
                    },
                    is_unsafe: false,
                }))
                .unwrap();
            assert_eq!(validate(&unrelated, &BTreeSet::new(), work).unwrap(), work);
            assert_eq!(
                validate(environment, &BTreeSet::new(), work).unwrap(),
                work,
                "clean retry"
            );
        });
    }

    #[test]
    fn source_macro_model_refuses_reordered_constructors_and_changed_context_state_fields() {
        with_fixture(|environment| {
            validate(environment, &BTreeSet::new(), usize::MAX).unwrap();
            for label in [
                "Lean.Syntax",
                "Lean.SourceInfo",
                "Lean.Syntax.Preresolved",
                "Lean.Macro.Exception",
                "EStateM.Result",
            ] {
                let Some(ConstantInfo::Induct(original)) = environment.find(&name(label)) else {
                    panic!("actual pinned family {label}");
                };
                let mut family = original.clone();
                family.ctors.swap(0, 1);
                let mut replacements = Vec::new();
                for (index, label) in family.ctors.iter().take(2).enumerate() {
                    let Some(ConstantInfo::Ctor(original)) = environment.find(label) else {
                        panic!("actual pinned constructor");
                    };
                    let mut constructor = original.clone();
                    constructor.cidx = index as u32;
                    replacements.push(ConstantInfo::Ctor(constructor));
                }
                replacements.push(ConstantInfo::Induct(family));
                refused(&substitute(environment, replacements));
            }
            for (label, left, right) in [("Lean.Macro.Context", 2, 3), ("Lean.Macro.State", 1, 2)] {
                let Some(ConstantInfo::Induct(family)) = environment.find(&name(label)) else {
                    panic!("actual pinned record {label}");
                };
                let Some(ConstantInfo::Ctor(original)) = environment.find(&family.ctors[0]) else {
                    panic!("actual private or public record constructor");
                };
                let mut constructor = original.clone();
                let mut binders = Vec::new();
                let mut result = &constructor.base.type_;
                while let ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } = result.node()
                {
                    binders.push((binder_name.clone(), binder_type.clone(), *binder_info));
                    result = body;
                }
                let mut type_ = result.clone();
                binders.swap(left, right);
                for (label, domain, info) in binders.into_iter().rev() {
                    type_ = Expr::forall_e(label, domain, type_, info);
                }
                assert_ne!(type_, constructor.base.type_);
                constructor.base.type_ = type_;
                refused(&substitute(
                    environment,
                    vec![ConstantInfo::Ctor(constructor)],
                ));
            }
        });
    }

    #[test]
    fn source_macro_model_refuses_well_typed_counterfeit_helper_bodies() {
        with_fixture(|environment| {
            validate(environment, &BTreeSet::new(), usize::MAX).unwrap();
            for (label, result) in [
                ("Lean.Syntax.isOfKind", "Bool.false"),
                ("Lean.Syntax.matchesNull", "Bool.false"),
                ("Lean.Syntax.matchesIdent", "Bool.false"),
                ("Lean.Syntax.matchesLit", "Bool.false"),
                ("Lean.Syntax.getArg", "Lean.Syntax.missing"),
                ("Lean.TSyntax.raw", "Lean.Syntax.missing"),
                ("Lean.SourceInfo.fromRef", "Lean.SourceInfo.none"),
                ("Lean.addMacroScope", "Lean.Name.anonymous"),
                ("Lean.Macro.Context.currMacroScope", "Nat.zero"),
                ("Lean.Macro.Context.ref", "Lean.Syntax.missing"),
            ] {
                let target = name(label);
                let Some(ConstantInfo::Defn(original)) = environment.find(&target) else {
                    panic!("actual pinned helper {label}");
                };
                let mut changed = original.clone();
                let mut binders = Vec::new();
                let mut remaining = &original.base.type_;
                while let ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } = remaining.node()
                {
                    binders.push((binder_name.clone(), binder_type.clone(), *binder_info));
                    remaining = body;
                }
                assert!(!binders.is_empty());
                let mut value = Expr::const_(name(result), Vec::new());
                for (label, domain, info) in binders.into_iter().rev() {
                    value = Expr::lam(label, domain, value, info);
                }
                assert_ne!(value, changed.value);
                changed.value = value;
                let admission =
                    Engine::from_environment(declarations_without(environment, Some(&target)))
                        .admit_declaration(
                            Declaration::Defn(changed),
                            &KVMap::new(),
                            EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK)),
                        )
                        .expect("counterfeit retains its actual type under both ordinary checkers")
                        .into_complete()
                        .expect("bounded changed helper admission completes");
                let altered = journals(environment, admission.engine.environment().clone());
                refused(&altered);
            }
        });
    }

    #[test]
    fn source_macro_model_binds_whole_sequence_projection_and_runtime_identity() {
        with_fixture(|environment| {
            validate(environment, &BTreeSet::new(), usize::MAX).unwrap();
            for label in ["Lean.Syntax.getArgs", "Lean.TSyntaxArray.rawImpl"] {
                let target = name(label);
                let Some(ConstantInfo::Defn(original)) = environment.find(&target) else {
                    panic!("actual pinned sequence helper {label}");
                };
                let mut changed = original.clone();
                let mut binders = Vec::new();
                let mut remaining = &original.base.type_;
                while let ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } = remaining.node()
                {
                    binders.push((binder_name.clone(), binder_type.clone(), *binder_info));
                    remaining = body;
                }
                let syntax = Expr::const_(name("Lean.Syntax"), Vec::new());
                let nil = Expr::app(
                    Expr::const_(name("List.nil"), vec![Level::zero()]),
                    syntax.clone(),
                );
                let mut value = Expr::app(
                    Expr::app(Expr::const_(name("Array.mk"), vec![Level::zero()]), syntax),
                    nil,
                );
                for (label, domain, info) in binders.into_iter().rev() {
                    value = Expr::lam(label, domain, value, info);
                }
                assert_ne!(value, changed.value);
                changed.value = value;
                let admitted =
                    Engine::from_environment(declarations_without(environment, Some(&target)))
                        .admit_declaration(
                            Declaration::Defn(changed),
                            &KVMap::new(),
                            EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK)),
                        )
                        .expect("empty-array counterfeit is well typed under both checkers")
                        .into_complete()
                        .unwrap();
                refused(&journals(
                    environment,
                    admitted.engine.environment().clone(),
                ));
            }
            for label in ["Lean.TSyntaxArray.mk", "Lean.TSyntaxArray.raw"] {
                let helper = name(label);
                let replacement = name("Changed.sequenceCast");
                assert!(matches!(
                    implemented_by::register(environment, &helper, &replacement),
                    Err(implemented_by::ImplementedByError::UnknownDeclaration(missing))
                        if missing == replacement
                ));
                // Give the replacement the checked logical body and exact
                // signature of the opaque helper. Only changing its executable
                // identity should invalidate the native macro model.
                let Some(ConstantInfo::Opaque(original)) = environment.find(&helper) else {
                    panic!("actual pinned opaque sequence helper {label}");
                };
                let mut copied = original.clone();
                copied.base.name = replacement.clone();
                let admitted = Engine::from_environment(environment.clone())
                    .admit_declaration(
                        Declaration::Opaque(copied),
                        &KVMap::new(),
                        EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK)),
                    )
                    .unwrap()
                    .into_complete()
                    .unwrap();
                let extended = admitted.engine.environment();
                validate(extended, &BTreeSet::new(), usize::MAX).unwrap();
                let altered = implemented_by::register(extended, &helper, &replacement).unwrap();
                refused(&altered);
                assert!(matches!(
                    validate(environment, &BTreeSet::from([helper]), usize::MAX),
                    Err(EngineExecutionError::NotImplemented { .. })
                ));
            }
        });
    }

    #[test]
    fn source_macro_model_refuses_imported_helper_metadata_changes() {
        with_fixture(|environment| {
            validate(environment, &BTreeSet::new(), usize::MAX).unwrap();
            let helper = name("Lean.Syntax.getArg");
            let altered = externs::register(
                environment,
                &helper,
                vec![externs::ExternEntry::Standard {
                    backend: name("all"),
                    symbol: "counterfeit_macro_get_arg".into(),
                }],
            )
            .unwrap();
            refused(&altered);
            let altered = noncomputable::register(environment, &helper).unwrap();
            refused(&altered);
        });
    }

    #[test]
    fn source_macro_default_model_binds_direct_macro_raw_projection() {
        with_fixture(|environment| {
            // Direct `macro` uses Functor.map (@TSyntax.raw ...), independently of
            // the CoeOut dictionary used by standalone macro_rules. The Prelude
            // model must protect that projection before any raw-coercion model is
            // requested, and without importing Notation's dictionary provider.
            let helper = name("Lean.TSyntax.raw");
            assert!(environment.contains(&helper));
            assert!(!environment.contains(&name("Lean.instCoeOutTSyntaxSyntax")));
            let work = validate(environment, &BTreeSet::new(), usize::MAX).unwrap();
            let replaced = externs::register(
                environment,
                &helper,
                vec![externs::ExternEntry::Standard {
                    backend: name("all"),
                    symbol: "changed_direct_macro_raw_projection".into(),
                }],
            )
            .unwrap();
            refused(&replaced);
            assert!(matches!(
                validate(environment, &BTreeSet::from([helper]), usize::MAX),
                Err(EngineExecutionError::NotImplemented { .. })
            ));
            assert_eq!(validate(environment, &BTreeSet::new(), work).unwrap(), work);
        });
    }

    #[test]
    fn source_macro_model_refuses_initialized_helpers_without_rejecting_unrelated_initializers() {
        with_fixture(|environment| {
            let empty = BTreeSet::new();
            let work = validate(environment, &empty, usize::MAX).unwrap();
            let helper_initializers = BTreeSet::from([name("Lean.Syntax.getArg")]);
            assert!(matches!(
                validate(environment, &helper_initializers, usize::MAX),
                Err(EngineExecutionError::NotImplemented { .. })
            ));
            // Runtime initialization is an independent input: the declarations and
            // all extern/replacement/noncomputable journals remain byte-identical.
            let unrelated_initializers = BTreeSet::from([name("Unrelated.initializer")]);
            assert_eq!(
                validate(environment, &unrelated_initializers, work).unwrap(),
                work,
            );
            assert_eq!(validate(environment, &empty, work).unwrap(), work);
        });
    }
}
