//! Module declaration visibility is selected before elaboration. Exposed public
//! bodies and public data signatures must be elaborated in an exported world;
//! these helpers describe that choice but grant no admission authority.
use super::super::ComputeModifier;
use super::*;

fn refused(expected: &'static str) -> NatDefinitionElabError {
    NatDefinitionElabError::UnexpectedSyntax { expected }
}

/// A canonical visibility modifier, retaining `None` for an inherited default.
pub(in crate::source) fn modifier(syntax: &Syntax) -> Result<Option<bool>, NatDefinitionElabError> {
    let node = match expect_null_args(syntax, "declaration visibility")? {
        [] => return Ok(None),
        [node] => node,
        _ => return Err(refused("one public or private modifier")),
    };
    for (keyword, public) in [("public", true), ("private", false)] {
        if node.kind() == Some(&parser_kind(&["Command", keyword])) {
            let parts = expect_node(
                node,
                &parser_kind(&["Command", keyword]),
                1,
                "declaration visibility",
            )?;
            expect_atom(&parts[0], keyword, "visibility keyword")?;
            return Ok(Some(public));
        }
    }
    Err(refused("public or private declaration visibility"))
}

/// Attribute instances without the separator atoms, from an optional attributes
/// slot. No attribute is consumed here: every caller must interpret or refuse it.
pub(in crate::source) fn attributes(
    syntax: &Syntax,
) -> Result<Vec<&Syntax>, NatDefinitionElabError> {
    let attributes = match expect_null_args(syntax, "inline attributes")? {
        [] => return Ok(Vec::new()),
        [attributes] => expect_node(
            attributes,
            &parser_kind(&["Term", "attributes"]),
            3,
            "inline attributes",
        )?,
        _ => return Err(refused("one inline attribute list")),
    };
    expect_atom(&attributes[0], "@[", "attribute opener")?;
    expect_atom(&attributes[2], "]", "attribute closer")?;
    let entries = expect_null_args(&attributes[1], "attribute list")?;
    if entries.is_empty() || entries.len() % 2 == 0 {
        return Err(refused("nonempty separated attribute list"));
    }
    let mut result = Vec::new();
    for (index, entry) in entries.iter().enumerate() {
        if index % 2 == 0 {
            result.push(entry);
        } else {
            expect_atom(entry, ",", "attribute separator")?;
        }
    }
    Ok(result)
}

/// Only exact global `expose` and `no_expose` tags are visibility attributes.
/// A same-named tag with arguments or local/scoped effects is never ignored.
pub(in crate::source) fn exposure_attribute(
    syntax: &Syntax,
) -> Result<Option<bool>, NatDefinitionElabError> {
    let instance = expect_node(
        syntax,
        &parser_kind(&["Term", "attrInstance"]),
        2,
        "attribute instance",
    )?;
    let Syntax::Node { kind, args, .. } = &instance[1] else {
        return Ok(None);
    };
    if kind != &parser_kind(&["Attr", "simple"]) {
        return Ok(None);
    }
    let [Syntax::Ident { val, .. }, argument] = args.as_slice() else {
        return Ok(None);
    };
    let expose = if val == &Name::from_components(["expose"]) {
        true
    } else if val == &Name::from_components(["no_expose"]) {
        false
    } else {
        return Ok(None);
    };
    let scope = expect_node(
        &instance[0],
        &parser_kind(&["Term", "attrKind"]),
        1,
        "attribute scope",
    )?;
    expect_empty_null(&scope[0], "global exposure attribute")?;
    expect_empty_null(argument, "exposure attribute without arguments")?;
    Ok(Some(expose))
}

/// Shared exposure selection for ordinary and generated definitions.
#[derive(Default)]
struct ExposureAttributes {
    expose: bool,
    no_expose: bool,
    has_other: bool,
}

impl ExposureAttributes {
    fn parse(syntax: &Syntax) -> Result<Self, NatDefinitionElabError> {
        let mut result = Self::default();
        for attribute in attributes(syntax)? {
            match exposure_attribute(attribute)? {
                Some(true) => result.expose = true,
                Some(false) => result.no_expose = true,
                None => result.has_other = true,
            }
        }
        Ok(result)
    }

    fn exposed(&self, inherited: bool) -> bool {
        !self.no_expose && (self.expose || inherited)
    }
}

/// Top-level data modifiers, distinct from constructor/field modifiers whose
/// individual visibility semantics are not implemented by this source door.
/// Returns whether the top-level data declaration is `protected`.
pub(in crate::source) fn data_modifiers(syntax: &Syntax) -> Result<bool, NatDefinitionElabError> {
    data_modifiers_inner(syntax, false)
}

/// Top-level structure/class modifiers, additionally permitting `@[ext]`.
pub(in crate::source) fn record_modifiers(syntax: &Syntax) -> Result<bool, NatDefinitionElabError> {
    data_modifiers_inner(syntax, true)
}

fn data_modifiers_inner(syntax: &Syntax, allow_ext: bool) -> Result<bool, NatDefinitionElabError> {
    let parts = expect_node(
        syntax,
        &parser_kind(&["Command", "declModifiers"]),
        7,
        "data declaration modifiers",
    )?;
    super::super::doc_comment_slot(&parts[0])?;
    for attribute in attributes(&parts[1])? {
        if exposure_attribute(attribute)? != Some(true)
            && !executable::attribute(attribute)?.is_some_and(|attribute| attribute.is_tag())
            && !(allow_ext && super::ext::attribute(attribute)?.is_some())
        {
            if simp::method_specs_simp_attribute(attribute)? {
                return Err(NatDefinitionElabError::InvalidModifier {
                    reason: "method_specs_simp requires a proposition or a definition to unfold",
                });
            }
            return Err(refused(
                "only expose, unbox or pp_using_anonymous_constructor attributes on data declarations",
            ));
        }
    }
    modifier(&parts[2])?;
    let is_protected = super::super::protected_slot(&parts[3])?;
    super::super::meta_slot(
        &parts[super::super::NONCOMPUTABLE_SLOT],
        "absent unsupported data modifier",
    )?;
    for part in &parts[5..] {
        expect_empty_null(part, "absent unsupported data modifier")?;
    }
    Ok(is_protected)
}

impl SourceScope {
    /// Whether this effective declaration belongs to a module's exported world.
    /// Legacy files already use one public environment and need no projection.
    pub fn exports_declaration(&self) -> bool {
        self.private_module.is_some() && self.public_declarations
    }

    /// The explicit documentation source forwarded to a generated meta
    /// definition. Only a single global attribute is supported here. A caller
    /// must resolve the returned name before registering the parser or macro.
    /// All other attribute lists still need the ordinary visibility checks.
    pub fn explicit_parser_doc_source(command: &Syntax) -> Option<Name> {
        let Syntax::Node { kind, args, .. } = command else {
            return None;
        };
        if *kind != parser_kind(&["Command", "syntax"])
            && *kind != parser_kind(&["Command", "macro_rules"])
        {
            return None;
        }
        let tags = attributes(args.get(1)?).ok()?;
        let [tag] = tags.as_slice() else {
            return None;
        };
        match executable::attribute(tag).ok()?? {
            executable::Attribute::InheritDoc(target) => Some(target),
            _ => None,
        }
    }

    /// Select a generated parser's exposure from its optional inline attributes.
    /// The pin forwards these attributes to an ordinary meta definition. Other
    /// attributes require their own checked elaboration before this door can
    /// support them. Generated meta definitions inherit an expose section only
    /// inside a meta section (`MutualDef.finishElab`). Elsewhere exposure requires
    /// an explicit tag. The returned scope does not change the section defaults.
    pub fn for_parser_attributes(&self, syntax: &Syntax) -> Result<Self, NatDefinitionElabError> {
        let exposure = ExposureAttributes::parse(syntax)?;
        if exposure.has_other {
            return Err(refused(
                "only expose or no_expose attributes on generated source parser declarations",
            ));
        }
        let mut effective = self.clone();
        effective.expose_definitions =
            exposure.exposed(self.meta_declarations && self.expose_definitions);
        Ok(effective)
    }

    /// Only the argument-free global inherit_doc can select the resolved
    /// notation head implicitly. This attribute does not expose a body.
    pub fn for_notation_attributes(&self, syntax: &Syntax) -> Result<Self, NatDefinitionElabError> {
        let tags = attributes(syntax)?;
        if let [tag] = tags.as_slice() {
            let instance = expect_node(
                tag,
                &parser_kind(&["Term", "attrInstance"]),
                2,
                "notation attribute",
            )?;
            let scope = expect_node(
                &instance[0],
                &parser_kind(&["Term", "attrKind"]),
                1,
                "attribute scope",
            )?;
            expect_empty_null(&scope[0], "global notation attribute")?;
            let simple = expect_node(
                &instance[1],
                &parser_kind(&["Attr", "simple"]),
                2,
                "simple notation attribute",
            )?;
            if !matches!(&simple[0], Syntax::Ident { val, .. } if val == &Name::from_components(["inherit_doc"]))
            {
                return Err(refused("inherit_doc on a notation parser"));
            }
            expect_empty_null(&simple[1], "inherit_doc without an explicit target")?;
        } else if !tags.is_empty() {
            return Err(refused("at most one notation parser attribute"));
        }
        let mut effective = self.clone();
        effective.expose_definitions = false;
        Ok(effective)
    }

    /// Compute one declaration's visibility without mutating section defaults.
    /// The caller must choose the corresponding environment *before* elaboration.
    /// This native slice exports fully exposed definitions, data instances and
    /// complete public data bundles. A public theorem or proof instance selects
    /// its exported signature world; its driver checks the hidden proof privately.
    /// Hidden definition bodies use the same two-world publication boundary.
    pub fn for_declaration(&self, syntax: &Syntax) -> Result<Self, NatDefinitionElabError> {
        let declaration = expect_node(
            syntax,
            &parser_kind(&["Command", "declaration"]),
            2,
            "declaration",
        )?;
        let modifiers = expect_node(
            &declaration[0],
            &parser_kind(&["Command", "declModifiers"]),
            7,
            "declaration modifiers",
        )?;
        let explicit = modifier(&modifiers[2])?;
        if explicit == Some(false) && self.private_identity().is_none() {
            return Err(refused("a module identity for private declarations"));
        }
        let exposure = ExposureAttributes::parse(&modifiers[1])?;
        let expose = exposure.expose;
        let no_expose = exposure.no_expose;
        let mut effective = self.clone();
        effective.public_declarations =
            explicit.unwrap_or(self.public_declarations || self.private_module.is_none());
        // A legacy file's explicit `private` declaration is named under the file's own module.
        if explicit == Some(false) && effective.private_module.is_none() {
            effective.private_module = self.source_module.clone();
        }
        effective.expose_definitions = exposure.exposed(self.expose_definitions);
        let kind = declaration[1].kind();
        let theorem = kind == Some(&parser_kind(&["Command", "theorem"]));
        // `mkDefView` (vendored `src/Lean/Elab/DefView.lean:221`) and `elabDeclaration` apply a
        // section's default to every declaration without a modifier but theorems and examples.
        effective.meta_declarations = match super::super::compute_modifier_slot(
            &modifiers[super::super::NONCOMPUTABLE_SLOT],
        )? {
            ComputeModifier::Meta => {
                if theorem {
                    return Err(NatDefinitionElabError::InvalidAttribute {
                        message:
                            "'meta' theorems are not allowed, 'meta' is a code generation directive"
                                .into(),
                        offset: simp::attribute_offset(&declaration[1]),
                    });
                }
                true
            }
            ComputeModifier::Noncomputable => false,
            ComputeModifier::Normal => {
                self.meta_declarations
                    && !theorem
                    && kind != Some(&parser_kind(&["Command", "example"]))
            }
        };
        if kind == Some(&parser_kind(&["Command", "example"])) {
            if explicit == Some(true) && self.private_module.is_some() {
                return Err(refused("private examples in module files"));
            }
            effective.public_declarations = false;
            return Ok(effective);
        }
        if effective.exports_declaration() {
            if kind == Some(&parser_kind(&["Command", "definition"])) {
                // The header selects this world. The module admission driver
                // elaborates a hidden body in its private predecessor and only
                // exports the signature of the successfully checked body.
            } else if kind == Some(&parser_kind(&["Command", "abbrev"])) {
                // Abbreviations expose their reduction rule by default,
                // independently of an enclosing expose section.
                effective.expose_definitions = !no_expose;
            } else if kind == Some(&parser_kind(&["Command", "opaque"])) {
                // An expose section applies to `def`, not `opaque`
                // (MutualDef.finishElab). An explicit tag still applies.
                effective.expose_definitions = expose && !no_expose;
            } else if kind == Some(&parser_kind(&["Command", "instance"])) {
                // MutualDef.finishElab automatically exposes data instances.
                // Whether the result is a proposition is established from the
                // elaborated header, before entering its body. Proof instances
                // may explicitly retain a hidden body with no_expose; data
                // instances use the same hidden-body path when explicitly tagged.
                // This selector only chooses the public header environment.
            } else if kind == Some(&parser_kind(&["Command", "theorem"]))
                || kind == Some(&parser_kind(&["Command", "axiom"]))
            {
                // A public axiom has only a signature. Elaborate that signature
                // in the exported predecessor just like every public header.
                if expose || no_expose {
                    return Err(refused(
                        "public theorems or axioms without exposure attributes",
                    ));
                }
            } else if kind == Some(&parser_kind(&["Command", "inductive"]))
                || kind == Some(&parser_kind(&["Command", "classInductive"]))
                || kind == Some(&parser_kind(&["Command", "structure"]))
            {
                if no_expose {
                    return Err(refused("fully exposed public data declarations"));
                }
            } else {
                return Err(refused(
                    "exposed public definitions, data instances, theorems or public data declarations",
                ));
            }
        }
        Ok(effective)
    }

    /// Select the world of an already parsed or expanded atomic mutual group.
    /// Uniformly public data bundles, uniformly exposed public ordinary groups,
    /// and hidden public ordinary groups (including public theorems and mixed
    /// hidden public + private siblings) enter the exported world; wholly
    /// private groups remain in the private world.
    pub fn for_mutual_declarations(
        &self,
        members: &[Syntax],
    ) -> Result<Self, NatDefinitionElabError> {
        let mut exported = 0;
        let mut exposed_exported = 0;
        let mut inductive = true;
        let mut ordinary = true;
        let mut theorem = false;
        let mut meta = 0;
        for member in members {
            let member_scope = self.for_declaration(member)?;
            meta += usize::from(member_scope.meta_declarations);
            if member_scope.exports_declaration() {
                exported += 1;
                if member_scope.expose_definitions {
                    exposed_exported += 1;
                }
            }
            let declaration = expect_node(
                member,
                &parser_kind(&["Command", "declaration"]),
                2,
                "mutual declaration",
            )?;
            let kind = declaration[1].kind();
            inductive &= kind == Some(&parser_kind(&["Command", "inductive"]))
                || kind == Some(&parser_kind(&["Command", "classInductive"]));
            ordinary &= crate::source::partial::is_ordinary_group_member(member);
            theorem |= kind == Some(&parser_kind(&["Command", "theorem"]));
        }
        if meta != 0 && meta != members.len() {
            // `elabInductives` (vendored `src/Lean/Elab/MutualInductive.lean:1746`).
            if inductive {
                return Err(NatDefinitionElabError::InvalidModifier {
                    reason: "A mix of `meta` and non-`meta` declarations in the same `mutual` block is not supported",
                });
            }
            return Err(refused("mutual definitions that are all `meta` or all not"));
        }
        if exported != 0 {
            if inductive {
                if exported != members.len() {
                    return Err(refused(
                        "uniformly public mutual inductives or wholly private mutual blocks",
                    ));
                }
            } else if ordinary {
                if !theorem
                    && exposed_exported != 0
                    && !(exported == members.len() && exposed_exported == members.len())
                {
                    return Err(refused(
                        "uniformly exposed public mutual definitions or hidden public mutual blocks",
                    ));
                }
            } else {
                return Err(refused(
                    "uniformly public mutual inductives, ordinary mutual definitions, or wholly private mutual blocks",
                ));
            }
        }
        // A complete public data bundle or uniformly exposed ordinary group has
        // one exported predecessor and one ordinary atomic admission. Hidden
        // public ordinary groups elaborate exported headers in the public world
        // and full bodies in the private world, exporting only checked safe
        // signatures. Explicit private members override a public section.
        let mut effective = self.clone();
        effective.meta_declarations = meta != 0;
        if effective.private_module.is_some() {
            effective.public_declarations = exported != 0;
            if exported != 0 && ordinary {
                effective.expose_definitions = !theorem && exposed_exported == members.len();
            }
        }
        Ok(effective)
    }

    /// Source-command counterpart to [`Self::for_declaration`]. It preserves the
    /// atomic mutual route, exporting complete uniformly public data bundles.
    /// Queries/examples never become exports just by being in a public section.
    pub fn for_command_source(&self, source: &[u8]) -> Result<Self, NatDefinitionFrontendError> {
        if fln_parse::command_scope::parse(source)?.is_some() {
            let mut effective = self.clone();
            effective.public_declarations = false;
            return Ok(effective);
        }
        if let Some(members) = fln_parse::command_scope::mutual::parse(source)? {
            return self.for_mutual_declarations(&members).map_err(Into::into);
        }
        let parsed = fln_parse::parse_source_command(source)?;
        if parsed.syntax().kind() == Some(&parser_kind(&["Command", "declaration"])) {
            return self.for_declaration(parsed.syntax()).map_err(Into::into);
        }
        let mut effective = self.clone();
        effective.public_declarations = false;
        Ok(effective)
    }

    /// Visibility for completion before the current declaration is parseable.
    /// This selects a checked prefix environment only; it neither validates nor
    /// permits the unfinished declaration. Queries and ordinary examples use the
    /// private world even inside a public section.
    pub fn for_command_prefix(&self, source: &[u8]) -> Result<Self, NatDefinitionFrontendError> {
        let mut effective = self.clone();
        let Some(prefix) = fln_parse::command_scope::modifiers::prefix(source)? else {
            effective.public_declarations = false;
            return Ok(effective);
        };
        if prefix.public == Some(false) && self.private_identity().is_none() {
            return Err(refused("a module identity for private declarations").into());
        }
        effective.public_declarations = prefix.public.unwrap_or(
            !prefix.is_example && (self.public_declarations || self.private_module.is_none()),
        );
        if prefix.public == Some(false) && effective.private_module.is_none() {
            effective.private_module = self.source_module.clone();
        }
        Ok(effective)
    }

    /// Check the pin's prohibition against a public declaration shadowing a local
    /// private declaration. `name` is fully qualified (also for generated bundle
    /// members). Public elaboration itself cannot see this private predecessor.
    /// A legacy file's public declarations are checked too ("a private declaration
    /// `bar` has already been declared").
    pub fn check_public_name(
        &self,
        name: &Name,
        full_env: &Environment,
    ) -> Result<(), NatDefinitionElabError> {
        if self.public_declarations
            && self.private_identity().is_some()
            && full_env.contains(&self.private_name(name))
        {
            return Err(error(ScopeError::PublicShadowsPrivate(name.clone())));
        }
        Ok(())
    }
}

/// Shared selector for source-file and executing module command loops.
pub fn command_scope(
    source: &[u8],
    enclosing: &SourceScope,
) -> Result<SourceScope, NatDefinitionFrontendError> {
    enclosing.for_command_source(source)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parser_attributes(tags: &str) -> Syntax {
        let source = format!("{tags}syntax (name := selected) \"selected%\" : term");
        let parsed = fln_parse::parse_source_command(source.as_bytes()).unwrap();
        let command = expect_node(
            parsed.syntax(),
            &parser_kind(&["Command", "syntax"]),
            10,
            "syntax declaration",
        )
        .unwrap();
        command[1].clone()
    }

    #[test]
    fn explicit_parser_doc_source_requires_one_global_named_target() {
        for (tags, accepted) in [
            ("inherit_doc Nat.sub", true),
            ("inherit_doc", false),
            ("inherit_doc 1", false),
            ("local inherit_doc Nat.sub", false),
            ("scoped inherit_doc Nat.sub", false),
            ("inherit_doc Nat.sub, expose", false),
            ("inherit_doc Nat.sub, inherit_doc Nat.sub", false),
            ("Other.inherit_doc Nat.sub", false),
        ] {
            for declaration in [
                r#"syntax "tagged!" term : term"#,
                "macro_rules | `(id $x) => `($x)",
            ] {
                let source = format!("@[{tags}] {declaration}");
                let parsed = fln_parse::parse_source_command(source.as_bytes()).unwrap();
                assert_eq!(
                    SourceScope::explicit_parser_doc_source(parsed.syntax()),
                    accepted.then(|| Name::from_components(["Nat", "sub"])),
                    "{source}"
                );
            }
        }
    }

    #[test]
    fn notation_parser_attributes_only_inherit_docs_without_exposing_the_body() {
        let scope = SourceScope {
            expose_definitions: true,
            ..SourceScope::default()
        };
        for tags in ["", "@[inherit_doc] "] {
            let effective = scope
                .for_notation_attributes(&parser_attributes(tags))
                .unwrap();
            assert!(!effective.expose_definitions);
        }
        assert!(scope.expose_definitions);
        for tags in [
            "@[expose] ",
            "@[inherit_doc Nat.sub] ",
            "@[local inherit_doc] ",
            "@[inherit_doc, inherit_doc] ",
        ] {
            assert!(
                scope
                    .for_notation_attributes(&parser_attributes(tags))
                    .is_err(),
                "{tags}"
            );
        }
    }

    #[test]
    fn parser_exposure_is_explicit_even_inside_ordinary_exposed_sections() {
        for inherited in [false, true] {
            let scope = SourceScope {
                private_module: Some(Name::from_components(["Library"])),
                public_declarations: true,
                expose_definitions: inherited,
                namespace: Name::from_components(["Parsers"]),
                ..SourceScope::default()
            };
            for (tags, expected_exposure) in [
                ("", false),
                ("@[expose] ", true),
                ("@[no_expose] ", false),
                ("@[expose, no_expose] ", false),
                ("@[no_expose, expose] ", false),
                ("@[expose, expose] ", true),
                ("@[no_expose, no_expose] ", false),
            ] {
                let effective = scope
                    .for_parser_attributes(&parser_attributes(tags))
                    .unwrap();
                let mut expected = scope.clone();
                expected.expose_definitions = expected_exposure;
                assert_eq!(effective, expected, "{tags:?}, inherited={inherited}");

                let definition = format!("{tags}def selected : Nat := 0");
                let parsed = fln_parse::parse_source_command(definition.as_bytes()).unwrap();
                let mut ordinary = scope.clone();
                ordinary.expose_definitions = false;
                assert_eq!(
                    effective,
                    ordinary.for_declaration(parsed.syntax()).unwrap(),
                    "parser and definition must share explicit attribute semantics: {tags:?}",
                );
                assert_eq!(scope.expose_definitions, inherited);
            }
            let ordinary = fln_parse::parse_source_command(b"def selected : Nat := 0").unwrap();
            assert_eq!(
                scope
                    .for_declaration(ordinary.syntax())
                    .unwrap()
                    .expose_definitions,
                inherited,
                "ordinary definitions still inherit the enclosing exposure default",
            );
        }
    }

    #[test]
    fn parser_attributes_refuse_unhandled_tags_and_malformed_exposure() {
        let scope = SourceScope {
            private_module: Some(Name::from_components(["Library"])),
            expose_definitions: true,
            ..SourceScope::default()
        };
        for tags in [
            "@[simp] ",
            "@[expose, simp] ",
            "@[simp, no_expose] ",
            "@[Other.expose] ",
            "@[Other.no_expose] ",
        ] {
            assert!(
                matches!(
                    scope.for_parser_attributes(&parser_attributes(tags)),
                    Err(NatDefinitionElabError::UnexpectedSyntax {
                        expected: "only expose or no_expose attributes on generated source parser declarations",
                    })
                ),
                "{tags}"
            );
        }
        for (tags, expected) in [
            ("@[local expose] ", "global exposure attribute"),
            ("@[scoped expose] ", "global exposure attribute"),
            ("@[local no_expose] ", "global exposure attribute"),
            ("@[scoped no_expose] ", "global exposure attribute"),
            ("@[expose 1] ", "exposure attribute without arguments"),
            ("@[no_expose 1] ", "exposure attribute without arguments"),
        ] {
            assert!(
                matches!(
                    scope.for_parser_attributes(&parser_attributes(tags)),
                    Err(NatDefinitionElabError::UnexpectedSyntax { expected: actual })
                        if actual == expected
                ),
                "{tags}"
            );
        }
        assert!(scope.expose_definitions);
        assert!(!scope.public_declarations);
    }
}
