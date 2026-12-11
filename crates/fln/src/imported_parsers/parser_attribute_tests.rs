//! Ownership-boundary controls. As with the parent fixtures, these exercise
//! real codecs with synthetic checking records, not artifact admission parity.

#[cfg(test)]
mod tests {
    use super::super::*;
    use fln_core::name::hygiene::add_macro_scope;

    fn attribute_payload(
        builder: &Name,
        attribute: &Name,
        category: &Name,
        owner: &Name,
    ) -> Vec<u8> {
        let mut arguments = Obj::mk_nat(usize::from(wire::LIST_NIL));
        for value in [category, attribute] {
            let mut fields: Vec<_> = (0..wire::DATA_VALUE_NAME_POINTERS)
                .map(|_| Obj::mk_nat(0))
                .collect();
            fields[wire::DATA_VALUE_NAME_VALUE] = inject_name(value);
            let value = Obj::mk_ctor(wire::DATA_VALUE_NAME_TAG, fields, &[]);
            let mut fields: Vec<_> = (0..wire::LIST_CONS_POINTERS)
                .map(|_| Obj::mk_nat(0))
                .collect();
            fields[wire::LIST_CONS_HEAD] = value;
            fields[wire::LIST_CONS_TAIL] = arguments;
            arguments = Obj::mk_ctor(wire::LIST_CONS, fields, &[]);
        }
        let mut fields: Vec<_> = (0..wire::ATTRIBUTE_ENTRY_POINTERS)
            .map(|_| Obj::mk_nat(0))
            .collect();
        fields[wire::ATTRIBUTE_ENTRY_BUILDER_ID] = inject_name(builder);
        fields[wire::ATTRIBUTE_ENTRY_REF] = inject_name(owner);
        fields[wire::ATTRIBUTE_ENTRY_ARGS] = arguments;
        compact(&Obj::mk_ctor(wire::ATTRIBUTE_ENTRY_TAG, fields, &[]), 0).unwrap()
    }

    fn companion(attribute: &Name, category: &Name, owner: &Name) -> OpaqueExtensionBlock {
        OpaqueExtensionBlock {
            name: parser_attributes::extension_name(),
            entries: vec![attribute_payload(
                &name(wire::PARSER_ATTRIBUTE_BUILDER),
                attribute,
                category,
                owner,
            )],
        }
    }

    fn category_module(module: &str) -> CheckedOleanModule {
        checked(
            module,
            &[definition(
                &format!("{module}.category"),
                "Lean.Parser.Category",
                c("Lean.Parser.Category.mk"),
            )],
            &["CategoryBase"],
        )
    }

    fn prepare(
        rows: &[OpaqueExtensionBlock],
    ) -> Result<RegisteredParsers, ParserRegistrationError> {
        let family = category_family();
        let module = category_module("Good");
        RegisteredParsers::prepare(
            &[
                ParserRegistrationModule {
                    checked: &family,
                    extensions: &[],
                },
                ParserRegistrationModule {
                    checked: &module,
                    extensions: rows,
                },
            ],
            &environment(&[&family, &module]),
            ParserRegistryLimits::default(),
        )
    }

    #[test]
    fn matching_companion_binds_the_checked_category_without_installing_an_attribute() {
        let family = category_family();
        let module = category_module("Good");
        let mut rows = category_journal("Good.category");
        rows.push(companion(
            &name("userCategory_parser"),
            &name("userCategory"),
            &name("Good.category"),
        ));
        let registry = prepare(&rows).unwrap();
        let modules = [name("CategoryBase"), name("Good")];
        let admitted = environment(&[&family, &module]);
        let product = registry
            .project_imports(&modules, &projected_engine(admitted.clone(), &modules))
            .unwrap();
        assert_eq!(product.entries.len(), 1);
        assert!(
            matches!(&product.entries[0], ImportedSyntaxEntry::Category {
        category, declaration, ..
    } if *category == name("userCategory") && *declaration == name("Good.category"))
        );
        let altered =
            admitted
                .constants()
                .fold(Environment::new(), |environment, (symbol, constant)| {
                    let mut constant = constant.clone();
                    if symbol == &name("Good.category") {
                        let ConstantInfo::Defn(definition) = &mut constant else {
                            panic!("category owner is a fixture definition");
                        };
                        definition.value = Expr::let_e(
                            name("unused"),
                            c("Nat"),
                            number(0),
                            c("Lean.Parser.Category.mk"),
                            true,
                        );
                    }
                    environment.add_decl(constant).unwrap()
                });
        assert!(matches!(
            registry.project_imports(&modules, &projected_engine(altered, &modules)),
            Err(ParserRegistrationError::Owner { declaration, reason, .. })
            if declaration == name("Good.category")
                && reason == "source engine differs from the checked parser dependency"
        ));
    }

    #[test]
    fn attribute_names_preserve_structural_components_and_hygiene() {
        let prefix = Name::num(name("Scoped"), 7);
        let category = Name::str(prefix.clone(), "with.dot");
        let attribute = Name::str(prefix, "with.dot_parser");
        let hygienic_category = add_macro_scope(&name("Owner"), &category, 42).unwrap();
        let hygienic_attribute = add_macro_scope(&name("Owner"), &attribute, 42).unwrap();
        for (category, attribute) in [
            (category.clone(), attribute),
            (hygienic_category, hygienic_attribute),
            (
                Name::num(name("Numeric"), 2),
                Name::str(Name::num(name("Numeric"), 2), "_parser"),
            ),
        ] {
            let mut rows = category_journal_for(&category, &name("Good.category"));
            rows.push(companion(&attribute, &category, &name("Good.category")));
            prepare(&rows).unwrap();
        }
        // A displayed dotted name cannot replace an actual string component.
        let mut rows = category_journal_for(&category, &name("Good.category"));
        rows.push(companion(
            &Name::str(
                Name::str(Name::num(name("Scoped"), 7), "with"),
                "dot_parser",
            ),
            &category,
            &name("Good.category"),
        ));
        assert!(matches!(
            prepare(&rows),
            Err(ParserRegistrationError::Owner {
                reason: "parser attribute name differs from its category's structural suffix",
                ..
            })
        ));
    }

    #[test]
    fn companion_must_match_the_category_and_exact_declared_owner() {
        let owner = name("Good.category");
        for (category, declaration, reason) in [
            (
                name("otherCategory"),
                owner.clone(),
                "parser attribute has no category registration in its owning module",
            ),
            (
                name("userCategory"),
                name("Good.other"),
                "parser attribute reference differs from its category owner",
            ),
        ] {
            let mut rows = category_journal("Good.category");
            rows.push(companion(
                &name("userCategory_parser"),
                &category,
                &declaration,
            ));
            assert!(
                matches!(prepare(&rows), Err(ParserRegistrationError::Owner {
            reason: actual, ..
        }) if actual == reason)
            );
        }
        let orphan = companion(&name("userCategory_parser"), &name("userCategory"), &owner);
        assert!(matches!(
            prepare(&[orphan]),
            Err(ParserRegistrationError::Owner {
                reason: "parser attribute has no category registration in its owning module",
                ..
            })
        ));
    }

    #[test]
    fn duplicate_attribute_or_category_companions_refuse_the_whole_registry() {
        let mut rows = category_journal("Good.category");
        let mut attribute = companion(
            &name("userCategory_parser"),
            &name("userCategory"),
            &name("Good.category"),
        );
        attribute.entries.push(attribute.entries[0].clone());
        rows.push(attribute);
        assert!(matches!(
            prepare(&rows),
            Err(ParserRegistrationError::Owner {
                reason: "duplicate parser attribute registration",
                ..
            })
        ));
        rows[1].entries.pop();
        let duplicate = rows[0].entries[0].clone();
        rows[0].entries.push(duplicate);
        assert!(matches!(
            prepare(&rows),
            Err(ParserRegistrationError::Owner {
                reason: "parser attribute category has multiple registrations",
                ..
            })
        ));
    }

    #[test]
    fn attributes_cannot_borrow_an_imported_category_registration() {
        let family = category_family();
        let owner = category_module("Good");
        let consumer = checked("Consumer", &[], &["Good"]);
        let category = category_journal("Good.category");
        let attributes = [companion(
            &name("userCategory_parser"),
            &name("userCategory"),
            &name("Good.category"),
        )];
        assert!(matches!(RegisteredParsers::prepare(&[
            ParserRegistrationModule { checked: &family, extensions: &[] },
            ParserRegistrationModule { checked: &owner, extensions: &category },
            ParserRegistrationModule { checked: &consumer, extensions: &attributes },
        ], &environment(&[&family, &owner, &consumer]), ParserRegistryLimits::default()),
            Err(ParserRegistrationError::Owner { module, reason, .. })
            if module == name("Consumer")
                && reason == "parser attribute has no category registration in its owning module"
        ));
    }

    #[test]
    fn unsupported_selected_builder_refuses_even_without_parser_rows() {
        let rows = [OpaqueExtensionBlock {
            name: parser_attributes::extension_name(),
            entries: vec![attribute_payload(
                &name("foreignBuilder"),
                &name("userCategory_parser"),
                &name("userCategory"),
                &name("Good.category"),
            )],
        }];
        prepare(&[]).unwrap();
        assert!(matches!(
            prepare(&rows),
            Err(ParserRegistrationError::Decode {
                error: DecodeError::Shape {
                    detail: "unsupported attribute implementation builder"
                },
                ..
            })
        ));
    }

    #[test]
    fn parser_and_attribute_metadata_share_limits_across_modules() {
        let family = category_family();
        let first = category_module("First");
        let second = category_module("Second");
        let mut first_rows = category_journal_for(&name("first"), &name("First.category"));
        first_rows.push(companion(
            &name("first_parser"),
            &name("first"),
            &name("First.category"),
        ));
        let mut second_rows = category_journal_for(&name("second"), &name("Second.category"));
        second_rows.push(companion(
            &name("second_parser"),
            &name("second"),
            &name("Second.category"),
        ));
        let modules = [
            ParserRegistrationModule {
                checked: &family,
                extensions: &[],
            },
            ParserRegistrationModule {
                checked: &first,
                extensions: &first_rows,
            },
            ParserRegistrationModule {
                checked: &second,
                extensions: &second_rows,
            },
        ];
        let admitted = environment(&[&family, &first, &second]);
        let mut limits = ParserRegistryLimits::default();
        limits.metadata.max_entries = 8; // two category rows + two (row + two args)
        limits.metadata.max_bytes = first_rows
            .iter()
            .chain(&second_rows)
            .flat_map(|block| &block.entries)
            .map(Vec::len)
            .sum();
        RegisteredParsers::prepare(&modules, &admitted, limits).unwrap();
        let mut fewer_entries = limits;
        fewer_entries.metadata.max_entries -= 1;
        assert!(
            RegisteredParsers::prepare(&modules, &admitted, fewer_entries)
                .unwrap_err()
                .is_resource()
        );
        limits.metadata.max_bytes -= 1;
        assert!(
            RegisteredParsers::prepare(&modules, &admitted, limits)
                .unwrap_err()
                .is_resource()
        );
    }
}
