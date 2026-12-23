//! Overloaded identifiers and parser choices (beads `fln-wh2j`, `fln-qb5`,
//! `fln-pin-syntax-corpus-7b5b`): the pin's `elabAppAux` (vendored
//! `src/Lean/Elab/App.lean:2201-2219`, with `elabAppFnResolutions` at 1926-1945).
//!
//! When name resolution (`scope.rs`, the pin's `resolveGlobalName`) yields more than
//! one declaration for an identifier, the pin elaborates the application once per
//! interpretation against the expected type, each ending in `ensureHasType` because
//! the head is overloaded, and keeps those that succeed. Exactly one success is the
//! term; more than one is "Ambiguous term" with every interpretation listed; none is
//! "overloaded, errors". So under `open P`, with `foo : Nat` at the root and
//! `P.foo : Nat`, `def x : Nat := foo` is ambiguous, while with `P.foo : Bool` only
//! the root interpretation has type `Nat` and the pin accepts it.
//!
//! Each interpretation is elaborated here in a speculative copy of the context.
//! Captured identifiers keep their spelling and scopes with a singleton `.decl`
//! metadata list, including private identities that have no source spelling.
//! Ordinary global names use `_root_.<candidate>` to name exactly that declaration.
//! The spent budget carries over from one copy to the next.
//! Dotted identifiers enter these same trials after resolving their namespace from
//! the expected type; finding several candidates does not unfold that type further.
//!
//! An interpretation counts as a success only when it elaborates and its type is the
//! expected one: the trial has already run `coerce_expected` (this crate's
//! `ensureHasType`), so a coercion the environment provides is in place. Choosing
//! one interpretation also asserts that the pin rejects every other one. So another
//! interpretation is ruled out only on that definite evidence:
//! - it elaborated;
//! - its type and the expected type are closed (no metavariables, no free
//!   variables), and the completed conversion query at Default finds them not
//!   definitionally equal;
//! - the coercion classes were imported from the pin's library, so the coercion
//!   search that found nothing searched the pin's own instances.
//!
//! The elaborator's own "Type mismatch" (a rigid mismatch with no coercion,
//! `coercions::rigid_type_mismatch`, bead fln-azxg) or a completed `NotDefEq`
//! conversion refusal reaches that evidence sooner. Both rule an interpretation
//! out only when the coercion classes are the pin's.
//! A distinct terminal function-application refusal is also shared: after a
//! known telescope runs out, no active global, scoped or possible local CoeFun
//! provider exists in the imported class registry. Unknown inputs alone are
//! insufficient evidence; any provider vetoes this empty-search proof. An initially
//! unknown callee remains postponed/undetermined, as does generic ExpectedFunction.
//!
//! Every other non-success leaves the interpretation undetermined, and the identifier
//! is refused rather than resolved by guessing:
//! - an elaboration refusal;
//! - a type that is not closed;
//! - a mismatch on a FrankenLean seed, which stages coercion classes but not the
//!   pin's `Init` coercions, so it cannot rule out one the pin has.
//!
//! A resource stop or internal nonanswer propagates, as runtime exceptions escape
//! the pin's `observing`.
use super::*;

/// Nesting of overload trials: an overloaded argument of an overloaded application,
/// and so on. Each level runs a nested elaboration; deeper nesting is a resource stop.
pub(super) const MAX_OVERLOAD_DEPTH: u8 = 16;

impl Context {
    /// The pin's elabAppFn flattens a parser's choices before trying the
    /// complete application. Trials share only their spent budget and fresh
    /// name supplies; assignments, goals, instances and declarations belong
    /// to the uniquely successful interpretation.
    ///
    /// As for identifier overloads below, an unsupported or still-undetermined
    /// interpretation cannot be discarded. The pin's later synthetic-metavariable
    /// filtering is not evidence that an unimplemented reading fails.
    pub(super) fn syntax_choice(
        &mut self,
        alternatives: &[Syntax],
        arguments: Option<&[Syntax]>,
        expected: Option<&Expr>,
        explicit: bool,
    ) -> Result<Typed, NatDefinitionElabError> {
        if self.overload_depth >= MAX_OVERLOAD_DEPTH {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        let mut pending: Vec<&Syntax> = alternatives.iter().rev().collect();
        let mut successes: Vec<(usize, Box<Context>, Typed)> = Vec::new();
        let mut failures: Vec<(usize, String)> = Vec::new();
        let mut undetermined = None;
        let mut stuck = None;
        let mut index = 0;
        while let Some(candidate) = pending.pop() {
            self.tick()?;
            if let Some(nested) = syntax_alternatives(candidate) {
                pending.extend(nested.iter().rev());
                continue;
            }
            index += 1;
            let syntax = application_syntax(candidate.clone(), arguments, explicit);
            let mut trial = Box::new(self.clone());
            trial.overload_depth += 1;
            // The source expansion pass preserves the complete choice. Its
            // compound macros must execute only inside this trial, just like
            // descendants of a generated macro term. Restore the reader mode
            // before keeping a successful context.
            let macro_terms = trial.tactic_macro_terms;
            trial.tactic_macro_terms = macro_terms
                .checked_add(1)
                .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
            let outcome = trial.interpretation(&syntax, expected, true);
            trial.tactic_macro_terms = macro_terms;
            self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
            self.aux_names = trial.aux_names.clone();
            self.header_aux_names = trial.header_aux_names.clone();
            self.next = trial.next;
            match outcome? {
                Reading::Elaborated(term) => successes.push((index, trial, term)),
                Reading::Fails(reason) => failures.push((index, reason)),
                Reading::Stuck(reason) => {
                    stuck.get_or_insert(index);
                    failures.push((index, reason));
                }
                Reading::Undetermined => {
                    undetermined.get_or_insert(index);
                }
            }
        }
        if index == 0 {
            return Err(failure(SourceInferenceError::Scope));
        }
        if !successes.is_empty() {
            undetermined = undetermined.or(stuck);
        }
        if successes.len() > 1 {
            return Err(failure(SourceInferenceError::AmbiguousSyntax {
                alternatives: successes
                    .into_iter()
                    .map(|(alternative, _, _)| alternative)
                    .collect(),
            }));
        }
        if let Some(alternative) = undetermined {
            return Err(failure(SourceInferenceError::SyntaxChoiceUndetermined {
                alternative,
            }));
        }
        match successes.pop() {
            Some((_, trial, term)) => {
                let spent = self.txn.budget.heartbeats_consumed;
                let depth = self.overload_depth;
                let aux_names = self.aux_names.take();
                let next = self.next;
                *self = *trial;
                self.txn.budget.heartbeats_consumed = spent;
                self.overload_depth = depth;
                self.aux_names = aux_names;
                self.next = next;
                Ok(term)
            }
            None => Err(failure(SourceInferenceError::SyntaxChoiceFailed {
                failures,
            })),
        }
    }

    /// `elabAppAux` over the interpretations of an overloaded `head`, applied to
    /// `arguments` when it heads an application.
    pub(super) fn overloaded(
        &mut self,
        head: &Syntax,
        arguments: Option<&[Syntax]>,
        name: &Name,
        candidates: &[Name],
        expected: Option<&Expr>,
        explicit: bool,
    ) -> Result<Typed, NatDefinitionElabError> {
        if self.overload_depth >= MAX_OVERLOAD_DEPTH {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        let mut successes: Vec<(Name, Box<Context>, Typed)> = Vec::new();
        let mut failures: Vec<(Name, String)> = Vec::new();
        let mut undetermined: Option<Name> = None;
        let mut stuck: Option<Name> = None;
        for candidate in candidates {
            self.tick()?;
            let syntax =
                interpretation_syntax(head, arguments, candidate, &self.source_scope, explicit)?;
            let mut trial = Box::new(self.clone());
            trial.overload_depth += 1;
            let outcome = trial.interpretation(&syntax, expected, false);
            self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
            match outcome? {
                Reading::Elaborated(term) => successes.push((candidate.clone(), trial, term)),
                Reading::Fails(reason) => failures.push((candidate.clone(), reason)),
                Reading::Stuck(reason) => {
                    stuck.get_or_insert_with(|| candidate.clone());
                    failures.push((candidate.clone(), reason));
                }
                Reading::Undetermined => {
                    undetermined.get_or_insert_with(|| candidate.clone());
                }
            }
        }
        if !successes.is_empty() {
            undetermined = undetermined.or(stuck);
        }
        if successes.len() > 1 {
            return Err(failure(SourceInferenceError::AmbiguousTerm {
                name: name.clone(),
                interpretations: successes
                    .into_iter()
                    .map(|(candidate, _, _)| candidate)
                    .collect(),
            }));
        }
        if let Some(candidate) = undetermined {
            return Err(failure(SourceInferenceError::OverloadUndetermined {
                name: name.clone(),
                candidate,
            }));
        }
        match successes.pop() {
            Some((_, trial, term)) => {
                let spent = self.txn.budget.heartbeats_consumed;
                let depth = self.overload_depth;
                *self = *trial;
                self.txn.budget.heartbeats_consumed = spent;
                self.overload_depth = depth;
                Ok(term)
            }
            None => Err(failure(SourceInferenceError::OverloadFailed {
                name: name.clone(),
                failures,
            })),
        }
    }

    /// Elaborate one interpretation.
    fn interpretation(
        &mut self,
        syntax: &Syntax,
        expected: Option<&Expr>,
        prepare: bool,
    ) -> Result<Reading, NatDefinitionElabError> {
        // Like `{}` (`begin_empty_braces`), braces are a set only where the library that gives
        // them that meaning is in scope; anywhere else the structure instance is all there is.
        if syntax.kind() == Some(&Name::from_components(["term{_}"]))
            && !self
                .txn
                .env
                .contains(&Name::from_components(["Singleton", "singleton"]))
        {
            return Ok(Reading::Fails(
                "set notation needs `Singleton.singleton`".to_owned(),
            ));
        }
        let attempted = (|| {
            let syntax = if prepare {
                self.lower_pattern_matrices(syntax)?
            } else {
                std::borrow::Cow::Borrowed(syntax)
            };
            self.term_prepared(&syntax, expected.cloned())
        })();
        let term = match attempted {
            Ok(term) => term,
            Err(error) => {
                if matches!(
                    &error,
                    NatDefinitionElabError::Inference(
                        SourceInferenceError::PatternMacroDiagnostic { .. }
                    )
                ) {
                    // The pin logs/recoveries pattern errors rather than
                    // necessarily throwing from the term interpretation.
                    // Retain the diagnostic; it cannot eliminate a reading.
                    return Err(error);
                }
                if let NatDefinitionElabError::Inference(SourceInferenceError::TacticMacro(
                    reason,
                )) = &error
                {
                    // observing catches ordinary macro diagnostics. Runtime
                    // stops and internal faults escape every alternative;
                    // missing implementation establishes no negative answer.
                    return match reason {
                        crate::tactic_macros::TacticMacroError::Diagnostic { .. } => {
                            Ok(Reading::Fails(reason.to_string()))
                        }
                        crate::tactic_macros::TacticMacroError::Unsupported(_) => {
                            Ok(Reading::Undetermined)
                        }
                        crate::tactic_macros::TacticMacroError::Inconclusive(_)
                        | crate::tactic_macros::TacticMacroError::InternalFault(_) => Err(error),
                    };
                }
                if matches!(
                    &error,
                    NatDefinitionElabError::Inference(SourceInferenceError::FunctionCoercionAbsent)
                ) {
                    return Ok(Reading::Fails(
                        "function type is unavailable after argument inference".to_owned(),
                    ));
                }
                // `{a, b}` read as a structure instance: `elabStructInst` throws when an element is
                // no field name, or when the expected type is unknown or no structure, has no field
                // of that name, or keeps a field without a value. `observing` counts even a postponement as this reading's
                // failure (vendored Lean/Elab/StructInst.lean, Term/TermElabM.lean).
                if syntax.kind() == Some(&parser_kind(&["Term", "structInst"]))
                    && matches!(
                        &error,
                        NatDefinitionElabError::Inference(SourceInferenceError::RecordTerm(
                            record_terms::RecordTermError::ExpectedRecordType
                                | record_terms::RecordTermError::FieldAbbreviation
                                | record_terms::RecordTermError::UnknownField(_)
                                | record_terms::RecordTermError::MissingField(_),
                        ))
                    )
                {
                    return Ok(Reading::Fails(error.to_string()));
                }
                let mismatch = matches!(
                    &error,
                    NatDefinitionElabError::Inference(SourceInferenceError::TypeMismatch { .. })
                ) || matches!(
                    &error,
                    NatDefinitionElabError::Inference(SourceInferenceError::ConversionRefused(verdict))
                        if matches!(verdict.as_ref(), Verdict::Rejected {
                            class: fln_kernel::verdict::RejectClass::NotDefEq, ..
                        })
                );
                if mismatch && self.coercions_are_the_pins()? {
                    return Ok(Reading::Fails("type mismatch".to_owned()));
                }
                if !super::operators::probe_says_no(&error) {
                    return Err(error);
                }
                return self.unresolved_reading(&error);
            }
        };
        let Some(expected) = expected else {
            return Ok(Reading::Elaborated(term));
        };
        if self.defeq_guarded(&term.type_, expected)? {
            return Ok(Reading::Elaborated(term));
        }
        let actual = self.instantiate(&term.type_)?;
        let target = self.instantiate(expected)?;
        let closed = |e: &Expr| !(e.has_expr_mvar() || e.has_level_mvar() || e.has_fvar());
        if !closed(&actual) || !closed(&target) || !self.coercions_are_the_pins()? {
            return Ok(Reading::Undetermined);
        }
        if self.coercion_kernel_eq(actual, target)? {
            return Ok(Reading::Elaborated(term));
        }
        Ok(Reading::Fails("type mismatch".to_owned()))
    }

    /// A reading that stops at an unknown name or at an instance nobody declared. Both are the
    /// pin's own failures when its library is the one searched. An instance goal still waiting for
    /// an input may instead be left pending by the pin, so it eliminates nothing.
    fn unresolved_reading(
        &self,
        error: &NatDefinitionElabError,
    ) -> Result<Reading, NatDefinitionElabError> {
        let NatDefinitionElabError::Inference(reason) = error else {
            return Ok(Reading::Undetermined);
        };
        let stuck = match reason {
            SourceInferenceError::UnknownConstant(_)
            | SourceInferenceError::UnknownConstantAt { .. } => false,
            SourceInferenceError::InstanceSynthesisRequired(Some(search)) => search.waiting,
            _ => return Ok(Reading::Undetermined),
        };
        Ok(if !self.coercions_are_the_pins()? {
            Reading::Undetermined
        } else if stuck {
            Reading::Stuck(error.to_string())
        } else {
            Reading::Fails(error.to_string())
        })
    }
}

/// What elaborating one interpretation of an overloaded term established.
enum Reading {
    Elaborated(Typed),
    /// The pin's elaborator fails on it too.
    Fails(String),
    /// It fails here at a goal the pin might postpone: no reason to prefer another interpretation,
    /// but a failure when every other interpretation fails as well.
    Stuck(String),
    /// Neither established nor ruled out.
    Undetermined,
}

/// Parser alternatives retain their order and are never deduplicated by kind,
/// spelling or elaborated value.
pub(super) fn syntax_alternatives(syntax: &Syntax) -> Option<&[Syntax]> {
    match syntax {
        Syntax::Node { kind, args, .. } if kind == &Name::from_components(["choice"]) => Some(args),
        _ => None,
    }
}

fn application_syntax(mut head: Syntax, arguments: Option<&[Syntax]>, explicit: bool) -> Syntax {
    if explicit {
        head = Syntax::node(
            parser_kind(&["Term", "explicit"]),
            vec![Syntax::atom(head.info(), "@"), head],
        );
    }
    match arguments {
        Some(arguments) if !arguments.is_empty() => Syntax::node(
            parser_kind(&["Term", "app"]),
            vec![
                head,
                Syntax::node(Name::from_components(["null"]), arguments.to_vec()),
            ],
        ),
        _ => head,
    }
}

/// The interpretations of `head` when `error` is its own resolution refusing it as
/// ambiguous: the identifier the pin elaborates as overloaded, its candidates in the
/// order the pin tries them. Name resolution is the first thing elaborating an
/// identifier does, so nothing but budget has been spent when this error arises.
/// A dotted identifier first reads the namespace from the expected type; its
/// candidate set belongs to this same head, before any arguments are elaborated.
pub(super) fn ambiguous_head(
    error: &NatDefinitionElabError,
    head: &Syntax,
) -> Option<(Name, Vec<Name>)> {
    let Some(Syntax::Ident { val, .. }) = head_identifier(head) else {
        return None;
    };
    match error {
        NatDefinitionElabError::Inference(SourceInferenceError::NameScope(
            scope::ScopeError::Ambiguous(name, candidates),
        )) if (matches!(head, Syntax::Ident { .. })
            || head.kind() == Some(&parser_kind(&["Term", "explicitUniv"])))
            && name == val =>
        {
            Some((name.clone(), candidates.clone()))
        }
        NatDefinitionElabError::Inference(SourceInferenceError::DottedIdent(
            dotted_ident::DottedIdentError::Overloaded { id, candidates },
        )) if head.kind() == Some(&parser_kind(&["Term", "dotIdent"])) && id == val => {
            Some((id.clone(), candidates.clone()))
        }
        _ => None,
    }
}

/// Whether application lookup must use captured declaration identities before
/// considering the use site's namespaces or dotted field notation.
pub(super) fn has_preresolved_head(head: &Syntax) -> bool {
    if !matches!(head, Syntax::Ident { .. })
        && head.kind() != Some(&parser_kind(&["Term", "explicitUniv"]))
    {
        return false;
    }
    matches!(head_identifier(head), Some(Syntax::Ident { preresolved, .. })
        if preresolved.iter().any(|entry| matches!(entry, fln_syntax::tree::Preresolved::Decl { .. })))
}

/// The source location of an ordinary, universe-instantiated or dotted overloaded
/// name. Rewriting only this identifier retains the user's span and universes.
fn head_identifier(head: &Syntax) -> Option<&Syntax> {
    match head {
        Syntax::Ident { .. } => Some(head),
        Syntax::Node { kind, args, .. } if kind == &parser_kind(&["Term", "explicitUniv"]) => {
            let [id @ Syntax::Ident { .. }, _, _, _] = args.as_slice() else {
                return None;
            };
            Some(id)
        }
        Syntax::Node { kind, args, .. } if kind == &parser_kind(&["Term", "dotIdent"]) => {
            let [Syntax::Atom { val, .. }, id @ Syntax::Ident { .. }] = args.as_slice() else {
                return None;
            };
            (val == ".").then_some(id)
        }
        _ => None,
    }
}

impl Context {
    /// Whether a coercion search here is the pin's own: the coercion classes came from
    /// the pin's library through an import (the imported-instance journal records
    /// them), so the instances searched are the pin's, plus the file's own. FrankenLean's
    /// seeds provide only a subset of the pin's coercions, so a search that finds
    /// nothing there says nothing about the pin.
    fn coercions_are_the_pins(&self) -> Result<bool, NatDefinitionElabError> {
        let class = Name::from_components(["CoeT"]);
        Ok(self.txn.env.contains(&class)
            && self
                .instance_registry()?
                .imported_class_parameters(&class)
                .is_some())
    }
}

/// An exact candidate, applied to `arguments` when present. A captured identifier
/// retains its scopes and exact metadata; ordinary public names use `_root_`, and
/// a current-module private core identity is already exact.
fn interpretation_syntax(
    head: &Syntax,
    arguments: Option<&[Syntax]>,
    candidate: &Name,
    scope: &scope::SourceScope,
    explicit: bool,
) -> Result<Syntax, NatDefinitionElabError> {
    let Some(Syntax::Ident {
        info, raw_val, val, ..
    }) = head_identifier(head)
    else {
        return Err(failure(SourceInferenceError::Scope));
    };
    let captured = has_preresolved_head(head);
    let resolved = Syntax::Ident {
        info: *info,
        raw_val: raw_val.clone(),
        val: if captured {
            val.clone()
        } else if scope.user_name(candidate) != *candidate {
            candidate.clone()
        } else {
            Name::from_components(["_root_"]).append_core(candidate)
        },
        preresolved: if captured {
            vec![fln_syntax::tree::Preresolved::Decl {
                name: candidate.clone(),
                fields: Vec::new(),
            }]
        } else {
            Vec::new()
        },
    };
    let mut head = if let Syntax::Node {
        info, kind, args, ..
    } = head
        && kind == &parser_kind(&["Term", "explicitUniv"])
    {
        let mut args = args.clone();
        args[0] = resolved;
        Syntax::Node {
            info: *info,
            kind: kind.clone(),
            args,
        }
    } else {
        resolved
    };
    if explicit {
        head = Syntax::node(
            parser_kind(&["Term", "explicit"]),
            vec![Syntax::atom(*info, "@"), head],
        );
    }
    Ok(match arguments {
        Some(arguments) if !arguments.is_empty() => Syntax::node(
            parser_kind(&["Term", "app"]),
            vec![
                head,
                Syntax::node(Name::from_components(["null"]), arguments.to_vec()),
            ],
        ),
        _ => head,
    })
}
