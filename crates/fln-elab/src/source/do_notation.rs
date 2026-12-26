//! Native expansion of immutable sequential do notation.
//!
//! No monad implementation lives here. The resulting Bind.bind / Pure.pure
//! calls use ordinary universe inference, typed implicit arguments and instance
//! search. Continuations are real lambdas, so actions are never duplicated or
//! eagerly evaluated by the frontend. Final declarations still face both judges.
use super::*;
mod conditional;
mod control;
mod exceptions;
mod fallback;
mod for_loop;
mod if_let;
mod lift;
mod repeat;
pub(super) use for_loop::is_compound_loop;
pub(super) use repeat::is_while_loop;
mod loop_returns;
mod matching;
mod mutation;
pub(super) use mutation::is_mutation;
mod nested;
pub(super) use nested::bind_join_domain;
mod pattern_binding;
mod returns;
mod sequences;
pub(super) use returns::join_parts;
mod unless;

fn null(args: Vec<Syntax>) -> Syntax {
    Syntax::node(Name::from_components(["null"]), args)
}

/// `unless`, `for` and `return` in term position (`Term.termUnless`, `termFor`, `termReturn`):
/// the do element the pin's `toDoElem` macros (`Lean/Elab/Do/Switch.lean`) make of the node, the
/// same arguments under the element's kind.
fn term_element(syntax: &Syntax) -> Option<Syntax> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return None;
    };
    let forms: [(&str, &'static [&'static str]); 3] = [
        ("termUnless", &["Term", "doUnless"]),
        ("termFor", &["Term", "doFor"]),
        ("termReturn", &["Term", "doReturn"]),
    ];
    let (_, element) = forms
        .into_iter()
        .find(|(form, _)| crate::is_parser_kind(kind, &["Term", form]))?;
    Some(Syntax::node(parser_kind(element), args.clone()))
}

pub(super) fn is_term_block(syntax: &Syntax) -> bool {
    term_element(syntax).is_some()
}

/// `do $element`, as `toDoElem` writes it.
fn do_block(element: Syntax) -> Syntax {
    Syntax::node(
        parser_kind(&["Term", "do"]),
        vec![
            atom("do"),
            Syntax::node(
                parser_kind(&["Term", "doSeqIndent"]),
                vec![null(vec![Syntax::node(
                    parser_kind(&["Term", "doSeqItem"]),
                    vec![element, null(vec![])],
                )])],
            ),
        ],
    )
}
fn atom(s: &str) -> Syntax {
    Syntax::Atom {
        info: fln_syntax::source::SourceInfo::None,
        val: s.to_owned(),
    }
}
fn ident(name: Name) -> Syntax {
    Syntax::Ident {
        info: fln_syntax::source::SourceInfo::None,
        raw_val: fln_syntax::source::ByteSpan::empty_at(fln_syntax::source::BytePos(0)).into(),
        val: name,
        preresolved: Vec::new(),
    }
}
fn invalid() -> NatDefinitionElabError {
    failure(SourceInferenceError::Scope)
}
fn take(
    mut syntax: Syntax,
    kind: Name,
    count: Option<usize>,
) -> Result<Vec<Syntax>, NatDefinitionElabError> {
    let Syntax::Node {
        kind: actual, args, ..
    } = &mut syntax
    else {
        return Err(invalid());
    };
    if *actual != kind || count.is_some_and(|n| n != args.len()) {
        return Err(invalid());
    }
    Ok(std::mem::take(args))
}
/// The pin's `doIf` carries `else if` clauses beside its `else`. They mean the nested `doIf`
/// (`else if c then s` is `else (if c then s)`), which every later step of this expansion reads,
/// so the clauses are nested here, the innermost last.
fn nest_else_ifs(syntax: Syntax) -> Result<Syntax, NatDefinitionElabError> {
    let mut parts = node(syntax, "doIf", 6)?;
    let mut rest = parts.pop().expect("doIf else");
    let clauses = children(parts.pop().expect("doIf else-if clauses"))?;
    for clause in clauses.into_iter().rev() {
        // `group (group "else" "if") doIfCond "then" doSeq`.
        let mut clause = take(clause, Name::from_components(["group"]), Some(4))?;
        let sequence = clause.pop().expect("else-if sequence");
        let then = clause.pop().expect("else-if then");
        let condition = clause.pop().expect("else-if condition");
        let mut head = take(
            clause.pop().expect("else-if keywords"),
            Name::from_components(["group"]),
            Some(2),
        )?;
        let if_keyword = head.pop().expect("else-if if");
        let else_keyword = head.pop().expect("else-if else");
        expect_atom(&else_keyword, "else", "else-if else")?;
        expect_atom(&if_keyword, "if", "else-if if")?;
        expect_atom(&then, "then", "else-if then")?;
        let nested = Syntax::node(
            parser_kind(&["Term", "doIf"]),
            vec![if_keyword, condition, then, sequence, null(vec![]), rest],
        );
        rest = null(vec![
            else_keyword,
            Syntax::node(
                parser_kind(&["Term", "doSeqIndent"]),
                vec![null(vec![Syntax::node(
                    parser_kind(&["Term", "doSeqItem"]),
                    vec![nested, null(vec![])],
                )])],
            ),
        ]);
    }
    parts.push(null(vec![]));
    parts.push(rest);
    Ok(Syntax::node(parser_kind(&["Term", "doIf"]), parts))
}
fn node(syntax: Syntax, kind: &str, count: usize) -> Result<Vec<Syntax>, NatDefinitionElabError> {
    take(syntax, parser_kind(&["Term", kind]), Some(count))
}
fn children(syntax: Syntax) -> Result<Vec<Syntax>, NatDefinitionElabError> {
    take(syntax, Name::from_components(["null"]), None)
}
fn sequence_items(sequence: Syntax) -> Result<Vec<Syntax>, NatDefinitionElabError> {
    if sequence.kind() == Some(&parser_kind(&["Term", "doSeqBracketed"])) {
        let mut parts = node(sequence, "doSeqBracketed", 3)?;
        expect_atom(&parts[0], "{", "do opening brace")?;
        expect_atom(&parts[2], "}", "do closing brace")?;
        children(parts.remove(1))
    } else {
        let mut parts = node(sequence, "doSeqIndent", 1)?;
        children(parts.pop().expect("sequence items"))
    }
}
fn call(bind: bool, arguments: Vec<Syntax>) -> Syntax {
    // These internal nodes preserve the expected monad before type conversion
    // unfolds aliases such as Id. They do not name user-overridable globals.
    Syntax::node(
        parser_kind(&["Term", if bind { "nativeDoBind" } else { "nativeDoPure" }]),
        arguments,
    )
}

fn unit_annotation() -> Syntax {
    null(vec![Syntax::node(
        parser_kind(&["Term", "typeSpec"]),
        vec![atom(":"), ident(Name::from_components(["_root_", "PUnit"]))],
    )])
}

fn lambda(
    name: Syntax,
    annotation: Syntax,
    body: Syntax,
) -> Result<Syntax, NatDefinitionElabError> {
    let annotation = children(annotation)?;
    let binder = if annotation.is_empty() {
        name
    } else {
        let mut annotation = annotation;
        if annotation.len() != 1 {
            return Err(invalid());
        }
        let mut specification = node(annotation.pop().expect("single type"), "typeSpec", 2)?;
        let type_ = specification.pop().expect("annotation type");
        expect_atom(&specification[0], ":", "do binding type")?;
        Syntax::node(
            parser_kind(&["Term", "typeAscription"]),
            vec![
                Syntax::node(
                    parser_kind(&["Term", "hygienicLParen"]),
                    vec![
                        atom("("),
                        Syntax::node(
                            Name::from_components(["hygieneInfo"]),
                            vec![ident(Name::anonymous())],
                        ),
                    ],
                ),
                name,
                atom(":"),
                null(vec![type_]),
                atom(")"),
            ],
        )
    };
    Ok(Syntax::node(
        parser_kind(&["Term", "fun"]),
        vec![
            atom("fun"),
            Syntax::node(
                parser_kind(&["Term", "basicFun"]),
                vec![null(vec![binder]), null(vec![]), atom("=>"), body],
            ),
        ],
    ))
}

// A conditional inside a loop forwards a tagged exit until the loop-level
// join unwraps it. `allow_return` is independent: an ordinary nested do owns
// its return scope, but a conditional branch does not introduce a new one.
#[derive(Clone, Copy)]
struct SequenceScope<'a> {
    targets: Option<&'a control::LoopTargets>,
    signal: bool,
    require_unit: bool,
    allow_return: bool,
}

fn sequence_element(statement: Syntax) -> Result<Syntax, NatDefinitionElabError> {
    let mut item = node(statement, "doSeqItem", 2)?;
    let separators = children(item.pop().expect("optional semicolon"))?;
    match separators.as_slice() {
        [] => {}
        [separator] => {
            expect_atom(separator, ";", "do separator")?;
        }
        _ => return Err(invalid()),
    }
    item.pop().ok_or_else(invalid)
}

impl Context {
    fn do_control_name(&mut self) -> Result<Syntax, NatDefinitionElabError> {
        let serial = self.next;
        self.fresh_name()?;
        Ok(ident(Name::num(Name::anonymous(), serial)))
    }

    /// A fresh name for a variable that the generated `do` block declares with `let mut` or matches
    /// in a pattern: those are read as source names, so it is `stem` under a macro scope, as in the
    /// pin's macros. The numeric context is no module's name.
    fn do_scoped_name(&mut self, stem: &str) -> Result<Syntax, NatDefinitionElabError> {
        let serial = self.next;
        self.fresh_name()?;
        fln_syntax::hygiene::add_macro_scope(
            &Name::num(Name::anonymous(), 0),
            &Name::from_components([stem]),
            serial,
        )
        .map(ident)
        .map_err(|_| failure(SourceInferenceError::Scope))
    }

    pub(super) fn do_monad(
        &mut self,
        type_: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let mut type_ = self.instantiate(type_)?;
        loop {
            self.tick()?;
            match type_.node() {
                ExprNode::App { f, .. } => return Ok(Some(f.clone())),
                ExprNode::MData { expr, .. } => type_ = expr.clone(),
                ExprNode::LetE { body, value, .. } => type_ = self.substitute(body, value)?,
                _ => return Ok(None),
            }
        }
    }

    /// Specialize the ordinary operation's monad argument before inserting
    /// its dictionary and element-type holes. This is a typed application, not
    /// an injectivity assumption about an unknown higher-kinded function.
    pub(super) fn do_operation(
        &mut self,
        bind: bool,
        monad: Option<Expr>,
    ) -> Result<Typed, NatDefinitionElabError> {
        let name = if bind {
            Name::from_components(["Bind", "bind"])
        } else {
            Name::from_components(["Pure", "pure"])
        };
        let mut function = self.constant(&name)?;
        if let Some(monad) = monad {
            function.type_ = self.whnf(&function.type_)?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = function.type_.node()
            else {
                return Err(failure(SourceInferenceError::ExpectedFunction));
            };
            let actual = self
                .known_type(&monad)?
                .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
            // Match an ordinary checked monad argument: constrain the Pi's
            // domain and codomain before their aggregate universe maximum.
            self.constrain_telescope_universes(&actual, binder_type)?;
            self.constrain_type(&actual, binder_type)?;
            let type_ = self.substitute(body, &monad)?;
            function = Typed {
                value: Expr::app(function.value, monad),
                type_,
            };
        }
        Ok(function)
    }

    /// Preserve the written result parameter of a monadic expected type before
    /// conversion can erase it. A monad need not be injective in its argument;
    /// this is a checked choice of Pure's value domain, not an equality theorem.
    pub(super) fn do_pure_result_type(
        &mut self,
        expected: Option<&Expr>,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let Some(expected) = expected else {
            return Ok(None);
        };
        let expected = self.instantiate(expected)?;
        Ok(match expected.node() {
            ExprNode::App { a, .. } => Some(a.clone()),
            _ => None,
        })
    }

    pub(super) fn do_pure_result(
        &mut self,
        function: Typed,
        expected: Option<&Expr>,
    ) -> Result<Typed, NatDefinitionElabError> {
        let Some(result) = self.do_pure_result_type(expected)? else {
            return Ok(function);
        };
        let function = self.insert_implicits(function, ImplicitInsertion::ExplicitArgument)?;
        // Pure.pure already has a checked function telescope. Coercing it here
        // would synthesize its dictionary before the result parameter below
        // can relate its universe to an unannotated return value's universe.
        let ExprNode::ForallE { binder_type, .. } = function.type_.node() else {
            return Err(failure(SourceInferenceError::ExpectedFunction));
        };
        self.constrain_type(binder_type, &result)?;
        Ok(function)
    }

    pub(super) fn do_action(&mut self, action: Typed) -> Result<Typed, NatDefinitionElabError> {
        let mut monad = self.do_monad(&action.type_)?;
        if monad.is_none()
            && let Some(original) = self.known_type(&action.value)?
        {
            // Finishing an application can normalize a function-backed monad
            // to its explicit state/world binder. Recover the value's own
            // type before selecting Bind, as monadic coercions already do.
            // Reduce abbreviations only: an ordinary monad definition must
            // remain available to the usual type and instance checks.
            let original = self.whnf_with_transparency(
                &original,
                UnificationTransparency::Abbreviations,
                true,
            )?;
            monad = self.do_monad(&original)?;
        }
        let function = self.do_operation(true, monad)?;
        let function = self.insert_implicits(function, ImplicitInsertion::ExplicitArgument)?;
        let function = self.coerce_function(function)?;
        let ExprNode::ForallE {
            binder_type, body, ..
        } = function.type_.node()
        else {
            return Err(failure(SourceInferenceError::ExpectedFunction));
        };
        let action = self.finish_term(action, Some(binder_type))?;
        let type_ = self.substitute(body, &action.value)?;
        Ok(Typed {
            value: Expr::app(function.value, action.value),
            type_,
        })
    }

    /// A valueless `return`, and `unless`, `for` and `return` in term position. Out of line: this
    /// pass runs on the deep-nesting tests' small host stacks.
    #[inline(never)]
    fn expand_term_do_form(
        &mut self,
        syntax: &Syntax,
        pattern: bool,
    ) -> Result<Option<Syntax>, NatDefinitionElabError> {
        // `return` with no value: the pin's `elabDoReturn` returns `PUnit.unit` (`mkPUnitUnit`),
        // checked against the result type like any value.
        if syntax.kind() == Some(&parser_kind(&["Term", "doReturn"]))
            && let Syntax::Node { args, .. } = syntax
            && let [keyword, Syntax::Node { args: value, .. }] = args.as_slice()
            && value.is_empty()
        {
            return Ok(Some(Syntax::node(
                parser_kind(&["Term", "doReturn"]),
                vec![
                    keyword.clone(),
                    null(vec![ident(Name::from_components([
                        "_root_", "PUnit", "unit",
                    ]))]),
                ],
            )));
        }
        let Some(element) = term_element(syntax) else {
            return Ok(None);
        };
        if pattern {
            return Err(invalid());
        }
        // Its arguments are expanded already: the element is expanded as the block's, then the
        // block.
        let element = self.expand_do_node(element, false)?;
        self.expand_do_node(do_block(element), false).map(Some)
    }

    pub(super) fn expand_do_node(
        &mut self,
        syntax: Syntax,
        pattern: bool,
    ) -> Result<Syntax, NatDefinitionElabError> {
        let syntax = sequences::flatten_bare_nested(self, syntax)?;
        if let Some(expanded) = self.expand_term_do_form(&syntax, pattern)? {
            return Ok(expanded);
        }
        if syntax.kind() == Some(&parser_kind(&["Term", "doIf"])) {
            return nest_else_ifs(syntax);
        }
        // `leftArrow doElemParser`: the pin compiles a compound element as a one-element
        // nested sequence (`doSeqToCode [doElem]`), sharing the surrounding control scope.
        // This pass is postorder: an ordinary try has already become `doExpr`, whereas a
        // try containing a return or loop exit retains the `nativeDoTry` control marker.
        if (syntax.kind() == Some(&parser_kind(&["Term", "doIdDecl"]))
            || syntax.kind() == Some(&parser_kind(&["Term", "doPatDecl"])))
            && matches!(&syntax, Syntax::Node { args, .. }
            if args.get(3).is_some_and(|element| {
                element.kind() == Some(&parser_kind(&["Term", "doIf"]))
                    || element.kind() == Some(&parser_kind(&["Term", "doMatch"]))
                    || element.kind() == Some(&parser_kind(&["Term", "nativeDoTry"]))
            }))
        {
            if pattern {
                return Err(invalid());
            }
            let mut syntax = syntax;
            let Syntax::Node { args, .. } = &mut syntax else {
                unreachable!("checked binding");
            };
            let element = std::mem::replace(&mut args[3], null(vec![]));
            args[3] = Syntax::node(
                parser_kind(&["Term", "doNested"]),
                vec![
                    atom("do"),
                    Syntax::node(
                        parser_kind(&["Term", "doSeqIndent"]),
                        vec![null(vec![Syntax::node(
                            parser_kind(&["Term", "doSeqItem"]),
                            vec![element, null(vec![])],
                        )])],
                    ),
                ],
            );
            return Ok(syntax);
        }
        if syntax.kind() == Some(&parser_kind(&["Term", "doTry"])) {
            if pattern {
                return Err(invalid());
            }
            return self.expand_do_try(syntax);
        }
        if syntax.kind() == Some(&parser_kind(&["Term", "doUnless"])) {
            if pattern {
                return Err(invalid());
            }
            self.tick()?;
            return unless::expand(syntax);
        }
        if syntax.kind() == Some(&parser_kind(&["Term", "nativeDoReturningMutFor"])) {
            if pattern {
                return Err(invalid());
            }
            return Ok(Syntax::node(
                parser_kind(&["Term", "nativeDoReturningFor"]),
                vec![syntax],
            ));
        }
        if syntax.kind() == Some(&parser_kind(&["Term", "nativeDoMutFor"])) {
            if pattern {
                return Err(invalid());
            }
            return self.expand_state_for_loop(syntax);
        }
        if syntax.kind() == Some(&parser_kind(&["Term", "doFor"])) {
            if pattern {
                return Err(invalid());
            }
            // A return belongs to the enclosing ordinary do, not this loop's
            // callback. Keep its sequence until that scope owns the lowering.
            if self.loop_has_return(&syntax)? {
                return Ok(Syntax::node(
                    parser_kind(&["Term", "nativeDoReturningFor"]),
                    vec![syntax],
                ));
            }
            return self.expand_for_loop(syntax);
        }
        if syntax.kind() != Some(&parser_kind(&["Term", "do"])) {
            return Ok(syntax);
        }
        if pattern {
            return Err(invalid());
        }
        let mut parts = node(syntax, "do", 2)?;
        let sequence = parts.pop().expect("do sequence");
        expect_atom(&parts[0], "do", "do keyword")?;
        // The block keeps a marker so its expected type is checked as the pin's
        // `extractMonadInfo` checks it, even when every statement is a pure `let`.
        Ok(Syntax::node(
            parser_kind(&["Term", "nativeDoBlock"]),
            vec![self.expand_do_sequence(sequence, None)?],
        ))
    }

    /// The monad application a `do` block's expected type names, as the pin's `extractMonadInfo`
    /// finds it (`Lean/Elab/Do/Basic.lean:743-757`): an application `m α` whose argument is a
    /// type (`splitMonadApp?`, `:313-318`); otherwise `whnfCore`, then a metavariable head (a
    /// fresh unknown monad/result), then one `unfoldDefinition?` step, each tried again. `None` is the
    /// pin's refusal. The block is elaborated at the application found, so an alias of `IO Nat`
    /// elaborates its statements in `IO`. A full WHNF instead would unfold `IO Nat` past its
    /// application, through `EIO` and `EStateM`, to the function type underneath. Whether the
    /// head is a monad is left to the binds.
    pub(super) fn do_expected_monad_type(
        &mut self,
        type_: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let mut type_ = self.instantiate(type_)?;
        loop {
            self.tick()?;
            let mut bare = &type_;
            while let ExprNode::MData { expr, .. } = bare.node() {
                bare = expr;
            }
            if let ExprNode::App { a, .. } = bare.node() {
                let argument = a.clone();
                if self.is_type_argument(&argument)? {
                    return Ok(Some(type_));
                }
            }
            let core = self.reduce_source_head(&type_, UnificationTransparency::None, true)?;
            if core != type_ {
                type_ = core;
                continue;
            }
            if matches!(operators::spine(&type_).0.node(), ExprNode::MVar { .. }) {
                // `?Result action` is an unknown result, not a monad applied
                // to a type: action was rejected by splitMonadApp above. Keep
                // that ordering even for a family ending in a type parameter.
                return self.do_unknown_monad_type().map(Some);
            }
            match self.unfold_head_definition(&type_)? {
                Some(unfolded) => type_ = unfolded,
                None => return Ok(None),
            }
        }
    }

    /// The pin's `mkUnknownMonadResult`: separate well-kinded holes for
    /// `m : Type u → Type v` and `α : Type u`. The caller checks the block
    /// against `m α` and retains any original expected type as an obligation.
    pub(super) fn do_unknown_monad_type(&mut self) -> Result<Expr, NatDefinitionElabError> {
        let domain = Expr::sort(
            self.level()?
                .succ()
                .map_err(|_| failure(SourceInferenceError::Scope))?,
        );
        let codomain = Expr::sort(
            self.level()?
                .succ()
                .map_err(|_| failure(SourceInferenceError::Scope))?,
        );
        let monad = self.hole(Expr::forall_e(
            Name::anonymous(),
            domain.clone(),
            codomain,
            BinderInfo::Default,
        ))?;
        let result = self.hole(domain)?;
        Ok(Expr::app(monad, result))
    }

    /// The pin's `isType`: the argument's type reduces to a sort. An argument whose type is not
    /// known here is read as a type, so the binds decide.
    fn is_type_argument(&mut self, argument: &Expr) -> Result<bool, NatDefinitionElabError> {
        let Some(type_) = self.known_type(argument)? else {
            return Ok(true);
        };
        let type_ = self.whnf(&type_)?;
        Ok(matches!(type_.node(), ExprNode::Sort { .. }))
    }

    // The top-level sequence and conditional branches share the same statement
    // rules. Only the control-result shape differs inside a branch.
    fn expand_do_sequence(
        &mut self,
        sequence: Syntax,
        mut result: Option<Syntax>,
    ) -> Result<Syntax, NatDefinitionElabError> {
        if result.is_none() && self.needs_scoped_join(&sequence)? {
            return self.expand_returning_sequence(sequence);
        }
        let targets = result.as_ref().map(control::LoopTargets::new).transpose()?;
        let scope = SequenceScope {
            targets: targets.as_ref(),
            signal: false,
            require_unit: result.is_some(),
            allow_return: targets.is_none(),
        };
        let statements = sequence_items(sequence)?;
        if statements.is_empty() {
            return Err(invalid());
        }
        for (offset, statement) in statements.into_iter().rev().enumerate() {
            self.tick()?;
            let element = sequence_element(statement)?;
            result = Some(if conditional::is_compound(&element) {
                self.expand_do_conditional(element, result, targets.as_ref())?
            } else {
                self.prepend_do_element(element, result, scope, offset == 0)?
            });
        }
        result.ok_or_else(invalid)
    }

    /// Prepend one non-compound statement. This is shared with the conditional
    /// worklist so branch-local lets and binds cannot acquire weaker checking.
    fn prepend_do_element(
        &mut self,
        element: Syntax,
        result: Option<Syntax>,
        scope: SequenceScope<'_>,
        terminal: bool,
    ) -> Result<Syntax, NatDefinitionElabError> {
        if element.kind() == Some(&parser_kind(&["Term", "nativeDoTry"])) {
            return self.prepend_do_try(element, result, scope, terminal);
        }
        if element.kind() == Some(&parser_kind(&["Term", "nativeDoAssert"])) {
            let mut parts = node(element, "nativeDoAssert", 2)?;
            let panic = parts.pop().expect("assert failure");
            let condition = parts.pop().expect("assert condition");
            // The pin's seqToTerm wraps the remaining computation in assert!,
            // so a failed assertion cannot execute that continuation.
            let body = result.unwrap_or_else(|| {
                call(
                    false,
                    vec![ident(Name::from_components(["_root_", "PUnit", "unit"]))],
                )
            });
            return Ok(diagnostics::assertion(condition, body, panic));
        }
        if control::is_jump(&element) {
            // Never erase unchecked source following an unconditional exit.
            if !terminal {
                return Err(invalid());
            }
            return if scope.signal {
                let stop = control::jump_kind(element)?;
                Ok(scope.targets.ok_or_else(invalid)?.signal(Some(stop)))
            } else {
                control::jump(element, scope.targets)
            };
        }
        if element.kind() == Some(&parser_kind(&["Term", "doReturn"])) {
            if scope.targets.is_some() && scope.allow_return {
                // The returning-loop owner supplied an Option result
                // accumulator. Skip administrative joins, not unchecked source.
                if !terminal {
                    return Err(invalid());
                }
                return self.expand_scoped_loop_return(
                    element,
                    scope.signal,
                    scope.targets.ok_or_else(invalid)?,
                );
            }
            // A branch may return only when there is no enclosing source
            // continuation, unless its loop owner supplied a return packet.
            if !scope.allow_return || result.is_some() {
                return Err(invalid());
            }
            let mut parts = node(element, "doReturn", 2)?;
            let value = children(parts.pop().expect("return value"))?;
            expect_atom(&parts[0], "return", "return keyword")?;
            if value.len() != 1 {
                return Err(invalid());
            }
            return Ok(call(false, value));
        }
        if element.kind() == Some(&parser_kind(&["Term", "doExpr"])) {
            let mut parts = node(element, "doExpr", 1)?;
            let action = parts.pop().expect("action");
            return Ok(if let Some(body) = result {
                let name = self.do_control_name()?;
                // The pin requires a unit result for every bare nonterminal
                // statement, including an otherwise polymorphic throw. This
                // typed continuation constrains only the discarded result;
                // named binds and terminal actions retain their inferred types.
                call(true, vec![action, lambda(name, unit_annotation(), body)?])
            } else {
                action
            });
        }
        let body = result.ok_or_else(invalid)?;
        if element.kind() == Some(&parser_kind(&["Term", "doLet"])) {
            let mut parts = node(element, "doLet", 4)?;
            let declaration = parts.pop().expect("let declaration");
            let config = parts.pop().expect("let config");
            expect_empty_null(&parts[1], "immutable do let")?;
            expect_atom(&parts[0], "let", "let keyword")?;
            if pattern_binding::is_pattern_let(&declaration)? {
                return self.expand_do_let_pattern(config, declaration, body);
            }
            return Ok(Syntax::node(
                parser_kind(&["Term", "let"]),
                vec![parts.remove(0), config, declaration, atom(";"), body],
            ));
        }
        // `let rec d` followed by the rest of the block is the term `let rec d; rest`
        // (`elabDoLetRec`, vendored `Lean/Elab/BuiltinDo/Let.lean:216-225`).
        if element.kind() == Some(&parser_kind(&["Term", "doLetRec"])) {
            let mut parts = node(element, "doLetRec", 2)?;
            parts.extend([atom(";"), body]);
            return Ok(Syntax::node(parser_kind(&["Term", "letrec"]), parts));
        }
        // `have d` followed by the rest of the block is the term `have d; rest`
        // (`doHave := "have" letConfig letDecl`).
        if element.kind() == Some(&parser_kind(&["Term", "doHave"])) {
            let mut parts = node(element, "doHave", 3)?;
            let declaration = parts.pop().expect("have declaration");
            let config = parts.pop().expect("have config");
            expect_atom(&parts[0], "have", "have keyword")?;
            return Ok(Syntax::node(
                parser_kind(&["Term", "have"]),
                vec![parts.remove(0), config, declaration, atom(";"), body],
            ));
        }
        let mut parts = node(element, "doLetArrow", 4)?;
        let declaration = parts.pop().expect("bind declaration");
        expect_atom(&parts[0], "let", "bind keyword")?;
        expect_empty_null(&parts[1], "immutable do bind")?;
        let config = expect_node(
            &parts[2],
            &parser_kind(&["Term", "letConfig"]),
            1,
            "bind config",
        )?;
        expect_empty_null(&config[0], "plain bind config")?;
        if declaration.kind() == Some(&parser_kind(&["Term", "doPatDecl"])) {
            return self.expand_do_pattern_binding(declaration, body);
        }
        let mut declaration = node(declaration, "doIdDecl", 4)?;
        let mut value = node(declaration.pop().expect("bind action"), "doExpr", 1)?;
        let arrow = declaration.pop().expect("bind arrow");
        if !matches!(&arrow, Syntax::Atom {val,..} if val == "←" || val == "<-") {
            return Err(invalid());
        }
        let annotation = declaration.pop().expect("bind annotation");
        let name = declaration.pop().expect("bind name");
        if !matches!(name, Syntax::Ident { .. }) {
            return Err(invalid());
        }
        Ok(call(
            true,
            vec![
                value.pop().expect("action"),
                lambda(name, annotation, body)?,
            ],
        ))
    }
}
