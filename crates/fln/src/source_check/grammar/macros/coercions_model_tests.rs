//! Conditional conversion contracts use the complete independently decoded pin.
//! As with the Prelude model tests, comparison data grants no import authority.

#[cfg(test)]
mod tests {
    use super::super::*;
    use std::path::{Path, PathBuf};

    struct Reference {
        environment: Environment,
        native: BTreeMap<Name, Vec<metadata::ExternEntry>>,
        implementations: BTreeMap<Name, Name>,
        noncomputable: BTreeSet<Name>,
        initializers: BTreeSet<Name>,
        seen: BTreeSet<Name>,
        active: BTreeSet<Name>,
    }

    impl Reference {
        fn load(&mut self, library: &Path, module: &Name) {
            if self.seen.contains(module) {
                return;
            }
            assert!(self.seen.len() < 256 && self.active.insert(module.clone()));
            let base = library.join(module.to_display_string().replace('.', "/"));
            let exported = std::fs::read(base.with_extension("olean")).unwrap();
            let server = std::fs::read(base.with_extension("olean.server")).unwrap();
            let private = std::fs::read(base.with_extension("olean.private")).unwrap();
            for bytes in [&exported, &server, &private] {
                fln_olean::pin::check_pinned_header(bytes).unwrap();
            }
            for view in [
                OleanView::parse(&exported).unwrap(),
                OleanView::parse_with_dependencies(&server, &[&exported]).unwrap(),
                OleanView::parse_with_dependencies(&private, &[&exported, &server]).unwrap(),
            ] {
                for import in view
                    .module_data(crate::OleanWalkBudget::default())
                    .unwrap()
                    .imports
                {
                    self.load(library, &import.module);
                }
            }
            let decoded = decode_chain_constants_from_parts(
                &exported,
                &server,
                &private,
                ChainLimits::new(BYTES),
            )
            .unwrap();
            for info in decoded.constants {
                if let Some(previous) = self.environment.find(info.name()) {
                    assert_eq!(previous, &info);
                } else {
                    self.environment = self.environment.add_decl(info).unwrap();
                }
            }
            let blocks = OleanView::parse_with_dependencies(&private, &[&exported, &server])
                .unwrap()
                .extension_payloads(crate::OleanWalkBudget::default(), BYTES)
                .unwrap();
            let actual = metadata::decode(&blocks, metadata::DecodeLimits::default()).unwrap();
            self.native.extend(
                actual
                    .externs
                    .into_iter()
                    .map(|row| (row.declaration, row.entries)),
            );
            self.implementations.extend(
                actual
                    .implemented_by
                    .into_iter()
                    .map(|row| (row.declaration, row.implementation)),
            );
            self.noncomputable.extend(actual.noncomputable);
            self.initializers.extend(
                actual
                    .initializers
                    .regular
                    .into_iter()
                    .chain(actual.initializers.builtin)
                    .filter(|entry| entry.initializer.is_some())
                    .map(|entry| entry.declaration),
            );
            self.active.remove(module);
            self.seen.insert(module.clone());
        }

        fn finish(mut self) -> (Environment, BTreeSet<Name>) {
            for (declaration, entries) in self.native {
                let entries = entries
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
                self.environment =
                    externs::register(&self.environment, &declaration, entries).unwrap();
            }
            for (declaration, implementation) in self.implementations {
                self.environment =
                    implemented_by::register(&self.environment, &declaration, &implementation)
                        .unwrap();
            }
            for declaration in self.noncomputable {
                self.environment =
                    noncomputable::register(&self.environment, &declaration).unwrap();
            }
            (self.environment, self.initializers)
        }
    }

    #[test]
    fn source_macro_coercion_model_matches_complete_reference_and_refuses_runtime_replacement() {
        let Some(library) = std::env::var_os("FLN_REFERENCE_LIB").map(PathBuf::from) else {
            assert!(
                std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
                "exact pinned library required"
            );
            return;
        };
        std::thread::Builder::new()
            .stack_size(STACK)
            .spawn(move || {
                let mut reference = Reference {
                    environment: Environment::new(),
                    native: BTreeMap::new(),
                    implementations: BTreeMap::new(),
                    noncomputable: BTreeSet::new(),
                    initializers: BTreeSet::new(),
                    seen: BTreeSet::new(),
                    active: BTreeSet::new(),
                };
                for module in ["Init.Coe", "Init.Notation", "Init.Meta.Defs"] {
                    reference.load(&library, &name(module));
                }
                let (environment, initializers) = reference.finish();
                let validate = super::super::super::validate_coercions;
                let work = validate(&environment, &initializers, usize::MAX).unwrap();
                assert!(work > 0);
                assert_eq!(validate(&environment, &initializers, work).unwrap(), work);
                assert!(matches!(
                    validate(&environment, &initializers, work - 1),
                    Err(EngineExecutionError::SourceScopeLimit { .. })
                ));

                let mut initialized = initializers.clone();
                initialized.insert(name("Lean.TSyntax.raw"));
                assert!(matches!(
                    validate(&environment, &initialized, usize::MAX),
                    Err(EngineExecutionError::NotImplemented { .. })
                ));
                let changed = externs::register(
                    &environment,
                    &name("Lean.TSyntax.raw"),
                    vec![externs::ExternEntry::Standard {
                        backend: name("all"),
                        symbol: "changed_scalar_syntax_projection".into(),
                    }],
                )
                .unwrap();
                assert!(matches!(
                    validate(&changed, &initializers, usize::MAX),
                    Err(EngineExecutionError::NotImplemented { .. })
                ));
                assert_eq!(validate(&environment, &initializers, work).unwrap(), work);
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn source_macro_raw_coercion_model_needs_only_notation_and_binds_runtime_selection() {
        let Some(library) = std::env::var_os("FLN_REFERENCE_LIB").map(PathBuf::from) else {
            assert!(
                std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
                "exact pinned library required"
            );
            return;
        };
        std::thread::Builder::new()
            .stack_size(STACK)
            .spawn(move || {
                let mut reference = Reference {
                    environment: Environment::new(),
                    native: BTreeMap::new(),
                    implementations: BTreeMap::new(),
                    noncomputable: BTreeSet::new(),
                    initializers: BTreeSet::new(),
                    seen: BTreeSet::new(),
                    active: BTreeSet::new(),
                };
                reference.load(&library, &name("Init.Notation"));
                let (environment, initializers) = reference.finish();
                assert!(environment.contains(&name("Lean.instCoeOutTSyntaxSyntax")));
                assert!(!environment.contains(&name("Lean.TSyntax.instCoeIdentTerm")));
                let validate = super::super::super::validate_raw_coercions;
                let work = validate(&environment, &initializers, usize::MAX).unwrap();
                assert!(work > 0);
                assert_eq!(validate(&environment, &initializers, work).unwrap(), work);
                assert!(matches!(
                    validate(&environment, &initializers, work - 1),
                    Err(EngineExecutionError::SourceScopeLimit { .. })
                ));
                assert!(matches!(
                    super::super::super::validate_coercions(
                        &environment,
                        &initializers,
                        usize::MAX
                    ),
                    Err(EngineExecutionError::NotImplemented { .. })
                ));

                for helper in [
                    "Lean.instCoeOutTSyntaxSyntax",
                    "Lean.TSyntax.raw",
                    "instCoeTOfCoeDep",
                ] {
                    let mut initialized = initializers.clone();
                    initialized.insert(name(helper));
                    assert!(
                        matches!(
                            validate(&environment, &initialized, usize::MAX),
                            Err(EngineExecutionError::NotImplemented { .. })
                        ),
                        "{helper}"
                    );
                    let changed = externs::register(
                        &environment,
                        &name(helper),
                        vec![externs::ExternEntry::Standard {
                            backend: name("all"),
                            symbol: "changed_raw_syntax_conversion".into(),
                        }],
                    )
                    .unwrap();
                    assert!(
                        matches!(
                            validate(&changed, &initializers, usize::MAX),
                            Err(EngineExecutionError::NotImplemented { .. })
                        ),
                        "{helper}"
                    );
                }
                // Name-to-list conversion is an erased elaboration prerequisite,
                // not an executable dependency of the raw-syntax operation.
                let mut unrelated = initializers.clone();
                unrelated.insert(name("Lean.instCoeSyntaxNodeKindSyntaxNodeKinds"));
                assert_eq!(validate(&environment, &unrelated, work).unwrap(), work);
                assert_eq!(validate(&environment, &initializers, work).unwrap(), work);
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
