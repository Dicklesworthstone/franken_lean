//! One quoted source macro at the mixed source/imported MacroM boundary.
//!
//! Matching observes unexpanded operands. Quoted leaves receive the caller's
//! reference and retain their definition-source identifier backing, while
//! antiquotations retain their original syntax. The caller owns recursion,
//! fresh scopes, cancellation and the aggregate output budget.

use super::*;
use fln_syntax::tree::RawIdentifier;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TemplateExpansionError {
    Invalid(&'static str),
    Limit(&'static str),
}

impl From<&'static str> for TemplateExpansionError {
    fn from(reason: &'static str) -> Self {
        match reason {
            "a quoted macro pattern past the node or depth budget"
            | "quoted macro matching past the node budget"
            | "repetition work overflow"
            | "quoted repetition past the node budget"
            | "a capture path past the depth budget"
            | "macro template work overflow"
            | "a macro template past the node budget"
            | "a captured template value past the node budget" => Self::Limit(reason),
            _ => Self::Invalid(reason),
        }
    }
}

impl NotationRule {
    /// Try this registration's quoted clauses without expanding the result or
    /// any input child. `None` is unsupported syntax, allowing the dispatcher
    /// to try its next registration. No generated declaration is implied by
    /// this native data-only template.
    pub fn expand_root(
        &self,
        input: &Syntax,
        context: &Name,
        macro_scope: u64,
        reference: SourceInfo,
    ) -> Result<Option<Syntax>, TemplateExpansionError> {
        let operands = match self.pattern.as_ref() {
            Some(pattern @ Syntax::Node { kind, .. }) if quotation::ordinary_pattern(pattern) => {
                if !quotation::syntax_is_of_kind(input, kind) {
                    return Ok(None);
                }
                node_args(input).unwrap_or(&[])
            }
            _ => match input {
                Syntax::Node { kind, args, .. } if !atoms::is_kind(kind) => args.as_slice(),
                _ => std::slice::from_ref(input),
            },
        };
        let Some(rule) = self.matching_case(operands, || Ok(()))? else {
            return Ok(None);
        };
        let template = literal_source(rule, reference)?;
        quotation::templates::instantiate_rhs(
            rule,
            &template,
            operands,
            context,
            macro_scope,
            Some(reference),
        )
        .map(Some)
        .map_err(Into::into)
    }

    /// A matched unsupported result exits the entire macro function, not just
    /// its current pattern clause. Keep the match budget across registrations;
    /// the caller allocates each attempted registration's invocation scope.
    pub(super) fn matching_case(
        &self,
        operands: &[Syntax],
        mut begin_registration: impl FnMut() -> Result<(), &'static str>,
    ) -> Result<Option<&Self>, &'static str> {
        let mut matched_nodes = 0;
        let mut unsupported = false;
        for rule in self.cases() {
            if rule.starts_registration {
                unsupported = false;
                begin_registration()?;
            }
            if unsupported || !quotation::matches_with_budget(rule, operands, &mut matched_nodes)? {
                continue;
            }
            if rule.throws_unsupported {
                if rule.rhs != Syntax::Missing || rule.prechecked {
                    return Err("an unsupported macro clause carries a syntax template");
                }
                unsupported = true;
            } else {
                return Ok(Some(rule));
            }
        }
        Ok(None)
    }
}

/// Resolve only literal template substrings here, before substitution inserts
/// caller syntax. Rewriting the completed result would corrupt antiquotations
/// and make a later VM macro read the wrong identifier bytes.
fn literal_source(rule: &NotationRule, reference: SourceInfo) -> Result<Syntax, &'static str> {
    let mut visited = 0;
    let mut pending = vec![&rule.rhs];
    while let Some(node) = pending.pop() {
        quotation::templates::charge(&mut visited)?;
        if let Syntax::Node { args, .. } = node {
            pending.extend(args);
        }
    }
    let source = rule
        .source
        .as_deref()
        .map(std::str::from_utf8)
        .transpose()
        .map_err(|_| "quoted template source is not UTF-8")?;
    let source: Arc<str> = Arc::from(source.unwrap_or(""));
    let mut template = rule.rhs.clone();
    let mut pending = vec![&mut template];
    while let Some(node) = pending.pop() {
        match node {
            Syntax::Node { info, args, .. } => {
                *info = reference;
                pending.extend(args);
            }
            Syntax::Atom { info, .. } => *info = reference,
            Syntax::Ident { info, raw_val, .. } => {
                *info = reference;
                if let Some(span) = raw_val.source_span() {
                    *raw_val = RawIdentifier::owned(Arc::clone(&source), span)
                        .ok_or("quoted template identifier has no definition-source backing")?;
                }
            }
            Syntax::Missing => {}
        }
    }
    Ok(template)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn literal_backing_is_owned_before_caller_captures_are_inserted() {
        let definition = "long quotation source: saved";
        let span = ByteSpan::new(BytePos(23), BytePos(28)).unwrap();
        let literal = Syntax::Ident {
            info: SourceInfo::Synthetic {
                pos: span.start(),
                end_pos: span.end(),
                canonical: true,
            },
            raw_val: span.into(),
            val: Name::from_components(["saved"]),
            preresolved: Vec::new(),
        };
        let variable = Name::from_components(["capture"]);
        let rule = NotationRule {
            variables: vec![(vec![0], variable.clone())],
            rhs: Syntax::node(
                Name::from_components(["pair"]),
                vec![literal, synthetic_ident(variable)],
            ),
            throws_unsupported: false,
            prechecked: false,
            pattern: None,
            source: Some(Arc::from(definition.as_bytes())),
            starts_registration: true,
            fallbacks: Vec::new(),
        };
        let caller = Syntax::Ident {
            info: SourceInfo::Synthetic {
                pos: BytePos(0),
                end_pos: BytePos(3),
                canonical: true,
            },
            raw_val: ByteSpan::new(BytePos(0), BytePos(3)).unwrap().into(),
            val: Name::from_components(["arg"]),
            preresolved: Vec::new(),
        };
        let reference = SourceInfo::Synthetic {
            pos: BytePos(0),
            end_pos: BytePos(3),
            canonical: false,
        };
        let expanded = rule
            .expand_root(
                &Syntax::node(Name::from_components(["testMacro"]), vec![caller.clone()]),
                &Name::from_components(["Main"]),
                17,
                reference,
            )
            .unwrap()
            .unwrap();
        let Syntax::Node { info, args, .. } = &expanded else {
            panic!("quotation did not preserve its node")
        };
        assert_eq!(*info, reference);
        assert_eq!(args[1], caller);
        let Syntax::Ident {
            info, raw_val, val, ..
        } = &args[0]
        else {
            panic!("quotation lost its literal identifier")
        };
        assert_eq!(*info, reference);
        let source = SourceText::from_utf8(b"arg").unwrap();
        assert_eq!(raw_val.text(&source), Some("saved"));
        assert_eq!(raw_val.owned_backing(), Some(definition));
        assert!(val.has_macro_scopes());
    }

    #[test]
    fn oversized_template_expansion_has_a_typed_resource_stop() {
        let rule = NotationRule {
            variables: Vec::new(),
            rhs: null_node(vec![Syntax::Missing; MAX_TEMPLATE_NODES]),
            throws_unsupported: false,
            prechecked: false,
            pattern: None,
            source: None,
            starts_registration: true,
            fallbacks: Vec::new(),
        };
        let result = rule.expand_root(
            &Syntax::node(Name::from_components(["large"]), Vec::new()),
            &Name::anonymous(),
            1,
            SourceInfo::None,
        );
        assert!(matches!(result, Err(TemplateExpansionError::Limit(_))));
    }

    #[test]
    fn failed_clauses_share_the_matching_budget() {
        let clause = NotationRule {
            variables: Vec::new(),
            rhs: Syntax::Missing,
            throws_unsupported: false,
            prechecked: false,
            pattern: Some(null_node(vec![Syntax::Missing])),
            source: None,
            starts_registration: false,
            fallbacks: Vec::new(),
        };
        let rule = NotationRule {
            starts_registration: true,
            fallbacks: vec![clause.clone(); MAX_TEMPLATE_NODES],
            ..clause
        };
        // Every clause fails at arity checking, before inspecting its pattern.
        assert_eq!(
            rule.expand_root(
                &Syntax::node(Name::from_components(["clauses"]), Vec::new()),
                &Name::anonymous(),
                1,
                SourceInfo::None,
            ),
            Err(TemplateExpansionError::Limit(
                "quoted macro matching past the node budget"
            ))
        );
    }

    #[test]
    fn a_throwing_clause_exits_its_macro_registration_without_emitting_syntax() {
        let mut rule = NotationRule {
            variables: Vec::new(),
            rhs: Syntax::Missing,
            throws_unsupported: true,
            prechecked: false,
            pattern: None,
            source: None,
            starts_registration: true,
            fallbacks: Vec::new(),
        };
        rule.fallbacks.push(NotationRule {
            rhs: Syntax::atom(SourceInfo::None, "unreachable"),
            throws_unsupported: false,
            starts_registration: false,
            ..rule.clone()
        });
        let input = Syntax::node(Name::from_components(["choice"]), Vec::new());
        assert_eq!(
            rule.expand_root(&input, &Name::anonymous(), 1, SourceInfo::None),
            Ok(None)
        );
        let mut attempts = 0;
        assert!(
            rule.matching_case(&[], || {
                attempts += 1;
                Ok(())
            })
            .unwrap()
            .is_none()
        );
        assert_eq!(attempts, 1);
        rule.fallbacks.push(NotationRule {
            rhs: Syntax::atom(SourceInfo::None, "older"),
            throws_unsupported: false,
            starts_registration: true,
            fallbacks: Vec::new(),
            ..rule.clone()
        });
        let selected = rule
            .matching_case(&[], || {
                attempts += 1;
                Ok(())
            })
            .unwrap()
            .unwrap();
        assert_eq!(selected.rhs, Syntax::atom(SourceInfo::None, "older"));
        assert_eq!(attempts, 3);
        rule.rhs = Syntax::atom(SourceInfo::None, "malformed");
        assert!(matches!(
            rule.expand_root(&input, &Name::anonymous(), 1, SourceInfo::None),
            Err(TemplateExpansionError::Invalid(_))
        ));
    }
}
