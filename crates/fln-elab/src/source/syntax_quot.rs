//! Syntax quotation term and pattern-matching elaboration (`Lean/Elab/Quotation.lean`).
//!
//! Quotation terms `` `(...) `` elaborate into ordinary monadic `Lean.Syntax` / `Lean.TSyntax`
//! constructors inside any `MonadQuotation` monad (`UnexpandM`, `MacroM`, etc.). Quotation
//! pattern matches lower directly into `Lean.Syntax.isOfKind` / `matchesNull` / `isNodeOf` /
//! `matchesIdent` / `getArg` / `TSyntax.mk` / `Bool.casesOn` expressions, checked by K1 and K2.
use super::*;

const MAX_QUOTATION_DEPTH: usize = 256;

fn constant(parts: &[&str]) -> Expr {
    Expr::const_(Name::from_components(parts.iter().copied()), Vec::new())
}

fn apps(head: Expr, arguments: impl IntoIterator<Item = Expr>) -> Expr {
    arguments.into_iter().fold(head, Expr::app)
}

fn natural(value: u64) -> Expr {
    Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(value)))
}

fn syntax_type() -> Expr {
    constant(&["Lean", "Syntax"])
}

fn bool_type() -> Expr {
    constant(&["Bool"])
}

fn name_type() -> Expr {
    constant(&["Lean", "Name"])
}

fn tsyntax_type(kinds_list: Expr) -> Expr {
    Expr::app(constant(&["Lean", "TSyntax"]), kinds_list)
}

fn tsyntax_mk(kinds_list: Expr, raw: Expr) -> Expr {
    apps(constant(&["Lean", "TSyntax", "mk"]), [kinds_list, raw])
}

fn tsyntax_raw(kinds_list: Expr, value: Expr) -> Expr {
    apps(constant(&["Lean", "TSyntax", "raw"]), [kinds_list, value])
}

/// Whether `syntax` is a syntax quotation node (`Term.quot`, `Term.dynamicQuot`,
/// `Tactic.quot`, `Tactic.quotSeq`, or `Command.quot`).
pub(super) fn is_quotation_syntax(syntax: &Syntax) -> bool {
    let Some(kind) = syntax.kind() else {
        return false;
    };
    crate::is_parser_kind(kind, &["Term", "quot"])
        || crate::is_parser_kind(kind, &["Term", "dynamicQuot"])
        || crate::is_parser_kind(kind, &["Tactic", "quot"])
        || crate::is_parser_kind(kind, &["Tactic", "quotSeq"])
        || crate::is_parser_kind(kind, &["Command", "quot"])
}

/// Unwrap a syntax quotation node into `(category_name, body_syntax)`.
fn quotation_parts(syntax: &Syntax) -> Result<(Name, &Syntax), NatDefinitionElabError> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "a syntax quotation",
        });
    };
    if *kind == parser_kind(&["Term", "quot"]) {
        match args.as_slice() {
            [_, body, _] => Ok((Name::from_components(["term"]), body)),
            [
                Syntax::Node {
                    kind: inner_kind,
                    args: inner_args,
                    ..
                },
            ] if inner_kind.leaf_view() == LeafView::Str("quot") && inner_args.len() == 3 => {
                Ok((inner_kind.parent(), &inner_args[1]))
            }
            _ => Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "a term syntax quotation",
            }),
        }
    } else if *kind == parser_kind(&["Command", "quot"]) {
        match args.as_slice() {
            [_, body, _] => Ok((Name::from_components(["command"]), body)),
            _ => Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "a command syntax quotation",
            }),
        }
    } else if *kind == parser_kind(&["Tactic", "quot"])
        || *kind == parser_kind(&["Tactic", "quotSeq"])
    {
        match args.as_slice() {
            [_, body, _] => Ok((Name::from_components(["tactic"]), body)),
            _ => Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "a tactic syntax quotation",
            }),
        }
    } else if *kind == parser_kind(&["Term", "dynamicQuot"]) {
        match args.as_slice() {
            [_, Syntax::Ident { val, .. }, _, body, _] => Ok((val.clone(), body)),
            _ => Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "a dynamic syntax quotation",
            }),
        }
    } else {
        Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "a syntax quotation",
        })
    }
}

/// Whether `syntax` is a `Term.match` with at least one syntax-quotation pattern.
pub(super) fn has_quotation_patterns(syntax: &Syntax) -> bool {
    let Syntax::Node { kind, args, .. } = syntax else {
        return false;
    };
    if *kind != parser_kind(&["Term", "match"]) || args.len() != 6 {
        return false;
    }
    let Ok(alts) = expect_node(
        &args[5],
        &parser_kind(&["Term", "matchAlts"]),
        1,
        "alternatives",
    ) else {
        return false;
    };
    let Ok(alts) = expect_null_args(&alts[0], "alternatives") else {
        return false;
    };
    let alt_kind = parser_kind(&["Term", "matchAlt"]);
    for alt in alts {
        let Ok(alt_parts) = expect_node(alt, &alt_kind, 4, "alternative") else {
            continue;
        };
        let Ok(groups) = expect_null_args(&alt_parts[1], "pattern groups") else {
            continue;
        };
        for group in groups.iter().step_by(2) {
            let Ok(row) = expect_null_args(group, "pattern row") else {
                continue;
            };
            for pattern in row.iter().step_by(2) {
                if is_quotation_syntax(unwrap_pattern_parens(pattern)) {
                    return true;
                }
            }
        }
    }
    false
}

fn unwrap_pattern_parens(mut syntax: &Syntax) -> &Syntax {
    let paren_kind = parser_kind(&["Term", "paren"]);
    while let Syntax::Node { kind, args, .. } = syntax {
        if *kind == paren_kind
            && args.len() == 3
            && let Syntax::Node {
                kind: inner_kind,
                args: inner_args,
                ..
            } = &args[1]
            && *inner_kind == Name::from_components(["null"])
            && inner_args.len() == 1
        {
            syntax = &inner_args[0];
        } else {
            break;
        }
    }
    syntax
}

type AntiquotParts<'a> = (Option<Name>, Name, &'a Syntax);

/// Classify an antiquotation node (`*.antiquot`).
/// Returns `Ok(Some((required_kind_check, tsyntax_kind, inner_expr)))` for an antiquotation,
/// or `Ok(None)` if `syntax` is not an antiquotation.
fn antiquot_parts(syntax: &Syntax) -> Result<Option<AntiquotParts<'_>>, NatDefinitionElabError> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return Ok(None);
    };
    if kind.leaf_view() != LeafView::Str("antiquot") {
        return Ok(None);
    }
    if args.len() != 4 {
        return Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "a syntax antiquotation",
        });
    }
    if !expect_null_args(&args[1], "antiquotation escapes")?.is_empty() {
        return Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "an unescaped syntax antiquotation",
        });
    }
    let parent = kind.parent();
    let (required_kind, tsyntax_kind) = if parent.leaf_view() == LeafView::Str("pseudo") {
        // Category pseudo-antiquotation (`term.pseudo.antiquot`, `tactic.pseudo.antiquot`):
        // matches any syntax in that slot without a runtime `isOfKind` guard.
        (None, parent.parent())
    } else {
        // Exact node/token antiquotation (`num.antiquot`, `ident.antiquot`, `str.antiquot`, ...):
        // checks `stx.isOfKind <parent>` at match time and binds `TSyntax [<parent>]`.
        (Some(parent.clone()), parent)
    };
    Ok(Some((required_kind, tsyntax_kind, &args[2])))
}

/// Extract an inner expression from `antiquotNestedExpr` (`$(e)`), or return `expr` directly.
fn unwrap_antiquot_expr(expr: &Syntax) -> Result<&Syntax, NatDefinitionElabError> {
    if let Syntax::Node { kind, args, .. } = expr
        && *kind == Name::from_components(["antiquotNestedExpr"])
    {
        if args.len() == 3 {
            return Ok(&args[1]);
        }
        return Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "a parenthesized antiquotation expression",
        });
    }
    Ok(expr)
}

/// Pattern binder extracted from an antiquotation expression in pattern position.
enum PatternAntiquotBinder {
    Wildcard,
    Ident(Name),
}

fn pattern_antiquot_binder(expr: &Syntax) -> Result<PatternAntiquotBinder, NatDefinitionElabError> {
    let inner = unwrap_antiquot_expr(expr)?;
    match inner {
        Syntax::Atom { val, .. } if val == "_" => Ok(PatternAntiquotBinder::Wildcard),
        Syntax::Node { kind, args, .. }
            if *kind == parser_kind(&["Term", "hole"]) && args.len() == 1 =>
        {
            Ok(PatternAntiquotBinder::Wildcard)
        }
        Syntax::Ident { val, .. } if !val.is_anonymous() && val.parent().is_anonymous() => {
            Ok(PatternAntiquotBinder::Ident(val.clone()))
        }
        _ => Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "an identifier or wildcard inside a syntax pattern antiquotation",
        }),
    }
}

struct QuotBinding {
    id: FVarId,
    name: Name,
    type_: Expr,
    value: Expr,
}

impl Context {
    fn syntax_kinds_singleton(&mut self, kind: &Name) -> Result<Expr, NatDefinitionElabError> {
        let name_expr = self.auto_name(kind)?;
        self.auto_list(name_type(), vec![name_expr])
    }

    fn require_syntax_prelude(&self) -> Result<(), NatDefinitionElabError> {
        for parts in [
            &["Lean", "Syntax"][..],
            &["Lean", "TSyntax"][..],
            &["Lean", "Syntax", "isOfKind"][..],
            &["Lean", "Syntax", "isNodeOf"][..],
            &["Lean", "Syntax", "matchesNull"][..],
            &["Lean", "Syntax", "matchesIdent"][..],
            &["Lean", "Syntax", "getArg"][..],
            &["Bool", "casesOn"][..],
            &["Bool", "and"][..],
        ] {
            if !self
                .txn
                .env
                .contains(&Name::from_components(parts.iter().copied()))
            {
                return Err(NatDefinitionElabError::UnexpectedSyntax {
                    expected: "Lean.Syntax prelude declarations for syntax quotation",
                });
            }
        }
        Ok(())
    }

    /// Lower a `Term.match` containing syntax quotation patterns into kernel-checked
    /// `Lean.Syntax` predicates (`isOfKind` / `isNodeOf` / `matchesNull` / `matchesIdent`),
    /// `getArg` projections, `TSyntax.mk` bindings, and `Bool.casesOn` branches.
    pub(super) fn try_elaborate_quotation_match(
        &mut self,
        syntax: &Syntax,
        expected: Option<&Expr>,
        finish: bool,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        if !has_quotation_patterns(syntax) {
            return Ok(None);
        }
        self.require_syntax_prelude()?;
        let parts = expect_node(
            syntax,
            &parser_kind(&["Term", "match"]),
            6,
            "quotation match",
        )?;
        if !expect_null_args(&parts[2], "quotation match motive")?.is_empty() {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "a syntax quotation match without an explicit motive",
            });
        }
        let discr_items = expect_null_args(&parts[3], "quotation match discriminants")?;
        if discr_items.is_empty() || discr_items.len() % 2 == 0 {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "at least one quotation match discriminant",
            });
        }
        let mut raw_discriminants = Vec::new();
        for (idx, item) in discr_items.iter().enumerate() {
            self.tick()?;
            if idx % 2 == 1 {
                expect_atom(item, ",", "quotation discriminant separator")?;
                continue;
            }
            let discr_parts = expect_node(
                item,
                &parser_kind(&["Term", "matchDiscr"]),
                2,
                "quotation discriminant",
            )?;
            if !expect_null_args(&discr_parts[0], "quotation discriminant proof name")?.is_empty() {
                return Err(NatDefinitionElabError::UnexpectedSyntax {
                    expected: "a syntax quotation discriminant without a named proof hypothesis",
                });
            }
            let discr_typed = self.term(&discr_parts[1], None)?;
            raw_discriminants.push(discr_typed);
        }

        // Bind each discriminant once as a local `let` so it is never re-evaluated,
        // and extract its underlying `Lean.Syntax` value (`TSyntax.raw` if typed).
        let saved_lctx = self.txn.lctx.clone();
        let result = (|| -> Result<Typed, NatDefinitionElabError> {
            let mut outer_lets: Vec<QuotBinding> = Vec::new();
            let mut discr_fvars: Vec<(FVarId, Expr, Expr)> = Vec::new();
            for discr in raw_discriminants {
                self.tick()?;
                let discr_ty = self.whnf(&discr.type_)?;
                let (raw_val, orig_val_ty) = if discr_ty == syntax_type() {
                    (discr.value.clone(), discr_ty.clone())
                } else if let ExprNode::App { f, a } = discr_ty.node()
                    && *f == constant(&["Lean", "TSyntax"])
                {
                    (
                        tsyntax_raw(a.clone(), discr.value.clone()),
                        discr_ty.clone(),
                    )
                } else {
                    let coerced = self.coerce_expected(discr, &syntax_type())?;
                    (coerced.value, syntax_type())
                };
                let id = FVarId(self.fresh_name()?);
                let name = Name::from_components(["__discr"]);
                self.txn
                    .lctx
                    .add_let(id.clone(), name.clone(), syntax_type(), raw_val.clone());
                outer_lets.push(QuotBinding {
                    id: id.clone(),
                    name,
                    type_: syntax_type(),
                    value: raw_val,
                });
                discr_fvars.push((id, orig_val_ty, discr_ty));
            }

            let target_type = match expected {
                Some(exp) => self.instantiate(exp)?,
                None => {
                    let level = self.level()?;
                    self.hole(Expr::sort(level))?
                }
            };
            let target_sort = self
                .known_type(&target_type)?
                .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
            let target_level = self.sort_level(&Typed {
                value: target_type.clone(),
                type_: target_sort,
            })?;

            // Collect expanded arms `(row_patterns, rhs)`.
            let alts = expect_node(
                &parts[5],
                &parser_kind(&["Term", "matchAlts"]),
                1,
                "quotation match alternatives",
            )?;
            let alts = expect_null_args(&alts[0], "quotation match alternatives")?;
            let alt_kind = parser_kind(&["Term", "matchAlt"]);
            let mut arms: Vec<(Vec<&Syntax>, &Syntax)> = Vec::new();
            for alt in alts {
                self.tick()?;
                let alt_parts = expect_node(alt, &alt_kind, 4, "quotation match alternative")?;
                let groups = expect_null_args(&alt_parts[1], "quotation pattern groups")?;
                for group in groups.iter().step_by(2) {
                    let row = expect_null_args(group, "quotation pattern row")?;
                    let patterns: Vec<&Syntax> = row.iter().step_by(2).collect();
                    if patterns.len() != discr_fvars.len() {
                        return Err(NatDefinitionElabError::UnexpectedSyntax {
                            expected: "matching pattern arity in syntax quotation match",
                        });
                    }
                    arms.push((patterns, &alt_parts[3]));
                }
            }

            // Build nested decision chain from the last arm backward.
            let mut fallback: Option<Expr> = None;
            for (patterns, rhs) in arms.into_iter().rev() {
                self.tick()?;
                let mut conds: Vec<Expr> = Vec::new();
                let mut bindings: Vec<QuotBinding> = Vec::new();
                for ((discr_id, orig_ty, discr_ty), pat) in discr_fvars.iter().zip(patterns.iter())
                {
                    let pat = unwrap_pattern_parens(pat);
                    let discr_expr = Expr::fvar(discr_id.clone());
                    if is_quotation_syntax(pat) {
                        let (_, body) = quotation_parts(pat)?;
                        self.compile_quotation_pattern(
                            body,
                            discr_expr,
                            &mut conds,
                            &mut bindings,
                            0,
                        )?;
                    } else if pat.kind() == Some(&parser_kind(&["Term", "hole"])) {
                        // Wildcard `_`: unconditional, no binder.
                    } else if let Syntax::Ident { val, .. } = pat
                        && !val.is_anonymous()
                        && val.parent().is_anonymous()
                    {
                        let bind_id = FVarId(self.fresh_name()?);
                        let bind_val = if let ExprNode::App { f, a } = discr_ty.node()
                            && *f == constant(&["Lean", "TSyntax"])
                        {
                            tsyntax_mk(a.clone(), discr_expr)
                        } else {
                            discr_expr
                        };
                        bindings.push(QuotBinding {
                            id: bind_id,
                            name: val.clone(),
                            type_: orig_ty.clone(),
                            value: bind_val,
                        });
                    } else {
                        return Err(NatDefinitionElabError::UnexpectedSyntax {
                            expected: "a syntax quotation, variable, or wildcard pattern",
                        });
                    }
                }

                let arm_lctx = self.txn.lctx.clone();
                for binding in &bindings {
                    self.txn.lctx.add_let(
                        binding.id.clone(),
                        binding.name.clone(),
                        binding.type_.clone(),
                        binding.value.clone(),
                    );
                }
                let rhs_result = self.term(rhs, Some(target_type.clone()));
                self.txn.lctx = arm_lctx;
                let rhs_typed = rhs_result?;
                let mut arm_expr = rhs_typed.value;
                for binding in bindings.into_iter().rev() {
                    self.tick()?;
                    let body = arm_expr
                        .abstract_fvar(&binding.id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?;
                    arm_expr = Expr::let_e(binding.name, binding.type_, binding.value, body, false);
                }

                if conds.is_empty() {
                    fallback = Some(arm_expr);
                } else {
                    let Some(else_expr) = fallback else {
                        return Err(failure(SourceInferenceError::Match(
                            matching::MatchError::MissingConstructor,
                        )));
                    };
                    let combined_cond = conds
                        .into_iter()
                        .reduce(|acc, next| apps(constant(&["Bool", "and"]), [acc, next]))
                        .expect("nonempty conditions");
                    let motive = Expr::lam(
                        Name::anonymous(),
                        bool_type(),
                        target_type.clone(),
                        BinderInfo::Default,
                    );
                    let branched = apps(
                        Expr::const_(
                            Name::from_components(["Bool", "casesOn"]),
                            vec![target_level.clone()],
                        ),
                        [motive, combined_cond, else_expr, arm_expr],
                    );
                    fallback = Some(branched);
                }
            }

            let mut body_expr = fallback.ok_or_else(|| {
                failure(SourceInferenceError::Match(
                    matching::MatchError::MissingConstructor,
                ))
            })?;
            for binding in outer_lets.into_iter().rev() {
                self.tick()?;
                let body = body_expr
                    .abstract_fvar(&binding.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                body_expr = Expr::let_e(binding.name, binding.type_, binding.value, body, false);
            }
            let typed = Typed {
                value: body_expr,
                type_: target_type,
            };
            if finish {
                self.finish_term(typed, expected)
            } else {
                Ok(typed)
            }
        })();
        self.txn.lctx = saved_lctx;
        result.map(Some)
    }

    fn compile_quotation_pattern(
        &mut self,
        pattern: &Syntax,
        subject: Expr,
        conds: &mut Vec<Expr>,
        bindings: &mut Vec<QuotBinding>,
        depth: usize,
    ) -> Result<(), NatDefinitionElabError> {
        self.tick()?;
        if depth >= MAX_QUOTATION_DEPTH {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        if let Some((required_kind, tsyntax_kind, expr)) = antiquot_parts(pattern)? {
            if let Some(kind_name) = required_kind {
                let kind_expr = self.auto_name(&kind_name)?;
                conds.push(apps(
                    constant(&["Lean", "Syntax", "isOfKind"]),
                    [subject.clone(), kind_expr],
                ));
            }
            match pattern_antiquot_binder(expr)? {
                PatternAntiquotBinder::Wildcard => {}
                PatternAntiquotBinder::Ident(name) => {
                    let kinds_list = self.syntax_kinds_singleton(&tsyntax_kind)?;
                    let id = FVarId(self.fresh_name()?);
                    bindings.push(QuotBinding {
                        id,
                        name,
                        type_: tsyntax_type(kinds_list.clone()),
                        value: tsyntax_mk(kinds_list, subject),
                    });
                }
            }
            return Ok(());
        }
        match pattern {
            Syntax::Missing => Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "a complete syntax quotation pattern without missing nodes",
            }),
            Syntax::Atom { val, .. } => {
                // `Syntax.getKind (Syntax.atom _ val) = Name.mkSimple val` (`Init/Prelude.lean`).
                let kind_expr = self.auto_name(&Name::from_components([val.as_str()]))?;
                conds.push(apps(
                    constant(&["Lean", "Syntax", "isOfKind"]),
                    [subject, kind_expr],
                ));
                Ok(())
            }
            Syntax::Ident { val, .. } => {
                let name_expr = self.auto_name(val)?;
                conds.push(apps(
                    constant(&["Lean", "Syntax", "matchesIdent"]),
                    [subject, name_expr],
                ));
                Ok(())
            }
            Syntax::Node { kind, args, .. } => {
                let arity = u64::try_from(args.len())
                    .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
                if *kind == Name::from_components(["null"]) {
                    conds.push(apps(
                        constant(&["Lean", "Syntax", "matchesNull"]),
                        [subject.clone(), natural(arity)],
                    ));
                } else {
                    let kind_expr = self.auto_name(kind)?;
                    conds.push(apps(
                        constant(&["Lean", "Syntax", "isNodeOf"]),
                        [subject.clone(), kind_expr, natural(arity)],
                    ));
                }
                for (index, child) in args.iter().enumerate() {
                    let index_u64 = u64::try_from(index)
                        .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
                    let child_subject = apps(
                        constant(&["Lean", "Syntax", "getArg"]),
                        [subject.clone(), natural(index_u64)],
                    );
                    self.compile_quotation_pattern(
                        child,
                        child_subject,
                        conds,
                        bindings,
                        depth + 1,
                    )?;
                }
                Ok(())
            }
        }
    }

    /// Elaborate a syntax quotation term `` `(...) `` into a `MonadQuotation` action:
    /// ```lean
    /// Bind.bind Lean.MonadRef.mkInfoFromRefPos fun info =>
    /// Bind.bind Lean.getCurrMacroScope fun scp =>
    /// Bind.bind Lean.MonadQuotation.getContext fun quotCtx =>
    /// Pure.pure <quoted_syntax>
    /// ```
    pub(super) fn elaborate_syntax_quotation(
        &mut self,
        syntax: &Syntax,
        expected: Option<&Expr>,
    ) -> Result<Typed, NatDefinitionElabError> {
        self.require_syntax_prelude()?;
        let (category, body) = quotation_parts(syntax)?;

        // Determine the enclosing monad `m : Type → Type` and expected return type `ret`
        // (preserving abbreviations like `UnexpandM` / `MacroM` before unfolding so their
        // own `MonadQuotation` instances match directly).
        let (monad, expected_ret) = self.quotation_monad_and_return(expected)?;

        let source_info_ty = constant(&["Lean", "SourceInfo"]);
        let macro_scope_ty = constant(&["Lean", "MacroScope"]);
        let name_ty = name_type();

        let mk_info = self.quotation_monad_action(
            &["Lean", "MonadRef", "mkInfoFromRefPos"],
            &monad,
            &source_info_ty,
        )?;
        let get_scp = self.quotation_monad_action(
            &["Lean", "MonadQuotation", "getCurrMacroScope"],
            &monad,
            &macro_scope_ty,
        )?;
        let get_ctx = self.quotation_monad_action(
            &["Lean", "MonadQuotation", "getContext"],
            &monad,
            &name_ty,
        )?;

        let saved_lctx = self.txn.lctx.clone();
        let result = (|| -> Result<Typed, NatDefinitionElabError> {
            let info_id = FVarId(self.fresh_name()?);
            let scp_id = FVarId(self.fresh_name()?);
            let ctx_id = FVarId(self.fresh_name()?);
            self.txn.lctx.add_param(
                info_id.clone(),
                Name::from_components(["info"]),
                source_info_ty.clone(),
                BinderInfo::Default,
            );
            self.txn.lctx.add_param(
                scp_id.clone(),
                Name::from_components(["scp"]),
                macro_scope_ty.clone(),
                BinderInfo::Default,
            );
            self.txn.lctx.add_param(
                ctx_id.clone(),
                Name::from_components(["quotCtx"]),
                name_ty.clone(),
                BinderInfo::Default,
            );

            let info_expr = Expr::fvar(info_id.clone());
            let scp_expr = Expr::fvar(scp_id.clone());
            let ctx_expr = Expr::fvar(ctx_id.clone());
            let raw_syntax = self.quote_term_syntax(body, &info_expr, &scp_expr, &ctx_expr, 0)?;

            let ret_typed = match expected_ret {
                Some(ret_ty) => {
                    let ret_whnf = self.whnf(&ret_ty)?;
                    if ret_whnf == syntax_type() {
                        Typed {
                            value: raw_syntax,
                            type_: ret_ty,
                        }
                    } else if let ExprNode::App { f, a } = ret_whnf.node()
                        && *f == constant(&["Lean", "TSyntax"])
                    {
                        Typed {
                            value: tsyntax_mk(a.clone(), raw_syntax),
                            type_: ret_ty,
                        }
                    } else {
                        let kinds_list = self.syntax_kinds_singleton(&category)?;
                        let tsyntax_val = Typed {
                            value: tsyntax_mk(kinds_list.clone(), raw_syntax),
                            type_: tsyntax_type(kinds_list),
                        };
                        self.coerce_expected(tsyntax_val, &ret_ty)?
                    }
                }
                None => {
                    let kinds_list = self.syntax_kinds_singleton(&category)?;
                    Typed {
                        value: tsyntax_mk(kinds_list.clone(), raw_syntax),
                        type_: tsyntax_type(kinds_list),
                    }
                }
            };

            let pure_step = self.quotation_pure(&monad, ret_typed)?;
            let step_ctx =
                self.quotation_bind(&monad, get_ctx, &ctx_id, "quotCtx", name_ty, pure_step)?;
            let step_scp =
                self.quotation_bind(&monad, get_scp, &scp_id, "scp", macro_scope_ty, step_ctx)?;
            let step_info =
                self.quotation_bind(&monad, mk_info, &info_id, "info", source_info_ty, step_scp)?;
            Ok(step_info)
        })();
        self.txn.lctx = saved_lctx;
        result
    }

    fn quotation_monad_and_return(
        &mut self,
        expected: Option<&Expr>,
    ) -> Result<(Expr, Option<Expr>), NatDefinitionElabError> {
        if let Some(exp) = expected {
            let exp = self.instantiate(exp)?;
            if let ExprNode::App { f, a } = exp.node() {
                return Ok((f.clone(), Some(a.clone())));
            }
            let reduced =
                self.whnf_with_transparency(&exp, UnificationTransparency::Abbreviations, false)?;
            if let ExprNode::App { f, a } = reduced.node() {
                return Ok((f.clone(), Some(a.clone())));
            }
        }
        let type0 = Expr::sort(Level::one());
        let monad_ty = Expr::forall_e(Name::anonymous(), type0.clone(), type0, BinderInfo::Default);
        let monad = self.hole(monad_ty)?;
        Ok((monad, None))
    }

    fn quotation_monad_action(
        &mut self,
        name: &[&str],
        monad: &Expr,
        result_ty: &Expr,
    ) -> Result<Typed, NatDefinitionElabError> {
        let action = self.constant(&Name::from_components(name.iter().copied()))?;
        let target = Expr::app(monad.clone(), result_ty.clone());
        let action = self.insert_implicits(action, ImplicitInsertion::Expected(Some(&target)))?;
        self.constrain(&action.type_, &target)?;
        Ok(Typed {
            value: action.value,
            type_: target,
        })
    }

    fn quotation_pure(
        &mut self,
        monad: &Expr,
        value: Typed,
    ) -> Result<Typed, NatDefinitionElabError> {
        let pure_fn = self.constant(&Name::from_components(["Pure", "pure"]))?;
        let pure_fn = self.insert_implicits(pure_fn, ImplicitInsertion::ExplicitArgument)?;
        let applied = self.match_apply(pure_fn, value.clone())?;
        let target = Expr::app(monad.clone(), value.type_);
        self.constrain(&applied.type_, &target)?;
        Ok(Typed {
            value: applied.value,
            type_: target,
        })
    }

    fn quotation_bind(
        &mut self,
        monad: &Expr,
        action: Typed,
        param_id: &FVarId,
        param_name: &str,
        param_ty: Expr,
        body: Typed,
    ) -> Result<Typed, NatDefinitionElabError> {
        let abstracted_body = body
            .value
            .abstract_fvar(param_id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        let continuation_val = Expr::lam(
            Name::from_components([param_name]),
            param_ty.clone(),
            abstracted_body,
            BinderInfo::Default,
        );
        let abstracted_ret = body
            .type_
            .abstract_fvar(param_id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        let continuation_ty = Expr::forall_e(
            Name::from_components([param_name]),
            param_ty,
            abstracted_ret,
            BinderInfo::Default,
        );
        let continuation = Typed {
            value: continuation_val,
            type_: continuation_ty,
        };
        let bind_fn = self.constant(&Name::from_components(["Bind", "bind"]))?;
        let bind_fn = self.insert_implicits(bind_fn, ImplicitInsertion::ExplicitArgument)?;
        let bind_fn = self.match_apply(bind_fn, action)?;
        let bind_fn = self.insert_implicits(bind_fn, ImplicitInsertion::ExplicitArgument)?;
        let applied = self.match_apply(bind_fn, continuation)?;
        let expected_out = Expr::app(monad.clone(), self.hole(Expr::sort(Level::one()))?);
        self.constrain(&applied.type_, &expected_out)?;
        Ok(applied)
    }

    fn quote_term_syntax(
        &mut self,
        syntax: &Syntax,
        info: &Expr,
        scp: &Expr,
        quot_ctx: &Expr,
        depth: usize,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.tick()?;
        if depth >= MAX_QUOTATION_DEPTH {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        if let Some((_, _, expr)) = antiquot_parts(syntax)? {
            let inner = unwrap_antiquot_expr(expr)?;
            let typed = self.term(inner, None)?;
            let ty = self.whnf(&typed.type_)?;
            if ty == syntax_type() {
                return Ok(typed.value);
            }
            if let ExprNode::App { f, a } = ty.node()
                && *f == constant(&["Lean", "TSyntax"])
            {
                return Ok(tsyntax_raw(a.clone(), typed.value));
            }
            let coerced = self.coerce_expected(typed, &syntax_type())?;
            return Ok(coerced.value);
        }
        match syntax {
            Syntax::Missing => Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "a complete syntax quotation term without missing nodes",
            }),
            Syntax::Atom { val, .. } => Ok(apps(
                constant(&["Lean", "Syntax", "atom"]),
                [info.clone(), self.auto_string(val)?],
            )),
            Syntax::Ident {
                val, preresolved, ..
            } => {
                let raw = self.auto_raw_identifier(val)?;
                let name = self.auto_name(val)?;
                let scoped = apps(
                    constant(&["Lean", "addMacroScope"]),
                    [quot_ctx.clone(), name, scp.clone()],
                );
                let preresolved = self.auto_preresolved(preresolved)?;
                Ok(apps(
                    constant(&["Lean", "Syntax", "ident"]),
                    [info.clone(), raw, scoped, preresolved],
                ))
            }
            Syntax::Node { kind, args, .. } => {
                let mut children = Vec::with_capacity(args.len());
                for arg in args {
                    children.push(self.quote_term_syntax(arg, info, scp, quot_ctx, depth + 1)?);
                }
                let list = self.auto_list(syntax_type(), children)?;
                let array = apps(
                    Expr::const_(Name::from_components(["Array", "mk"]), vec![Level::zero()]),
                    [syntax_type(), list],
                );
                let kind_expr = self.auto_name(kind)?;
                Ok(apps(
                    constant(&["Lean", "Syntax", "node"]),
                    [info.clone(), kind_expr, array],
                ))
            }
        }
    }
}
