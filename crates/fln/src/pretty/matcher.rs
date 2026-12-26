//! `match` from a matcher application, as the pin's `delabAppMatch` prints one (vendored
//! `Lean/PrettyPrinter/Delaborator/Builtins.lean:692-866`): `matcher params motive discrs
//! alts` is `match discrs with | pats => rhs …`, each alternative's patterns read off the
//! matcher's type at the arguments (the motive applied to them) and named by its own lambda.
//!
//! Only matchers this engine declared have the information this needs
//! (`fln_elab::source::matcher::journal`); an imported matcher still prints as an application.
use super::*;
use fln_elab::source::matcher::journal::{self, Row};

impl Printer<'_> {
    /// `name`'s information, when it is a matcher this engine declared.
    pub(super) fn matcher_row(&self, name: &Name) -> Option<Row> {
        journal::find(self.env, name).ok().flatten()
    }

    pub(super) fn matcher_application(
        &mut self,
        name: &Name,
        levels: &[Level],
        args: &[Expr],
        row: &Row,
        outer: u32,
    ) -> Doc {
        const SHAPE: Unsupported = Unsupported("a `match` whose matcher does not have its shape");
        if args.len() < row.arity() {
            return Err(SHAPE);
        }
        let match_args = &args[..row.arity()];
        let extra_args = &args[row.arity()..];
        let Some(info) = self.env.find(name) else {
            return Err(SHAPE);
        };
        let base = info.constant_val();
        if base.level_params.len() != levels.len() {
            return Err(SHAPE);
        }
        let mut type_ = fln_elab::universe::parameters::instantiate(
            || Ok(()),
            || (),
            &base.type_,
            &base.level_params,
            levels,
        )
        .map_err(|_| SHAPE)?;
        let prefix = row.prefix();
        for arg in &match_args[..prefix] {
            let ExprNode::ForallE { body, .. } = type_.node() else {
                return Err(SHAPE);
            };
            type_ = body
                .subst_loose(0, std::slice::from_ref(arg))
                .map_err(|_| SHAPE)?;
        }
        let mut head = Format::text("match ");
        let motive = &match_args[row.num_params];
        if should_show_motive(self.pp, motive) {
            head = head
                .then(Format::text("(motive := "))
                .then(self.match_motive(motive)?)
                .then(Format::text(") "));
        }
        let mut discriminants = Format::Nil;
        for (index, discriminant) in match_args[row.num_params + 1..prefix].iter().enumerate() {
            if index > 0 {
                discriminants = discriminants.then(Format::text(", "));
            }
            let shown = self.with_trailing(false, |printer| printer.doc(discriminant, 0))?;
            discriminants = discriminants.then(shown);
        }
        let mut alternatives = Format::Nil;
        for (index, alternative) in match_args[prefix..].iter().enumerate() {
            let ExprNode::ForallE {
                binder_type: alternative_type,
                body,
                ..
            } = type_.node()
            else {
                return Err(SHAPE);
            };
            let alternative_type = alternative_type.clone();
            type_ = body
                .subst_loose(0, std::slice::from_ref(alternative))
                .map_err(|_| SHAPE)?;
            let depth = self.names.len();
            // Bracketed below where a token follows, so none follows an alternative.
            let printed = self.with_trailing(false, |printer| {
                printer.matcher_alternative(
                    &alternative_type,
                    alternative,
                    row.alt_fields[index],
                    row.num_discrs,
                )
            });
            self.unbind_to(depth);
            alternatives = alternatives.then(Format::text("\n")).then(printed?);
        }
        // Its alternatives always break, and so does what encloses it.
        let doc = head
            .then(discriminants)
            .then(Format::text(" with"))
            .then(alternatives)
            .group();
        if !extra_args.is_empty() {
            let mut head_doc = paren_doc(doc, 0, MAX_PREC);
            for extra in extra_args {
                head_doc = head_doc.then(Format::Line).then(self.doc(extra, MAX_PREC)?);
            }
            return Ok(self.applied(node(head_doc), false, outer));
        }
        // `match` is a leading term at `leadPrec`: bracketed as an argument and where a token
        // follows it, as `fun` is.
        Ok(if outer >= MAX_PREC || self.trailing {
            paren_doc(doc, 0, MAX_PREC)
        } else {
            doc
        })
    }

    /// Match notation takes a type. Changing each lambda to a Pi binder
    /// keeps the same de Bruijn indices in both domains and result.
    fn match_motive(&mut self, mut motive: &Expr) -> Doc {
        let mut binders = Vec::new();
        while let ExprNode::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = motive.node()
        {
            self.tick()?;
            binders.push((binder_name, binder_type, binder_info));
            motive = body;
        }
        let mut ty = motive.clone();
        for (name, domain, info) in binders.into_iter().rev() {
            ty = Expr::forall_e(name.clone(), domain.clone(), ty, *info);
        }
        self.with_trailing(false, |printer| printer.doc(&ty, 0))
    }

    /// One alternative, `| pats => rhs`, with its fields bound; the caller unbinds them.
    fn matcher_alternative(
        &mut self,
        alternative_type: &Expr,
        alternative: &Expr,
        fields: usize,
        discriminants: usize,
    ) -> Doc {
        const SHAPE: Unsupported =
            Unsupported("a `match` alternative that does not have its matcher's shape");
        // An alternative with fewer leading lambdas than its matcher's field count prints
        // eta-expanded (`delabAppMatch`'s `etaExpand` of each alternative), with missing
        // fields named by the matcher's type.
        let expected_lambdas = fields.max(1);
        let mut existing = Vec::new();
        let mut tail = alternative;
        while existing.len() < expected_lambdas
            && let ExprNode::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } = tail.node()
        {
            existing.push((binder_name.clone(), binder_type.clone(), *binder_info));
            tail = body;
        }
        let alternative = if existing.len() == expected_lambdas {
            alternative.clone()
        } else {
            let mut telescope = Vec::new();
            let mut type_ = alternative_type;
            let mut skipped = 0usize;
            while let ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                ..
            } = type_.node()
            {
                if skipped < existing.len() {
                    skipped += 1;
                } else {
                    telescope.push((binder_name.clone(), binder_type.clone()));
                    if existing.len() + telescope.len() == expected_lambdas {
                        break;
                    }
                }
                type_ = body;
            }
            if existing.len() + telescope.len() != expected_lambdas {
                return Err(SHAPE);
            }
            let count = u32::try_from(telescope.len()).map_err(|_| SHAPE)?;
            let mut body = tail.lift_loose(0, count).map_err(|_| SHAPE)?;
            for index in (0..count).rev() {
                body = Expr::app(body, Expr::bvar(index).map_err(|_| SHAPE)?);
            }
            for (binder_name, binder_type) in telescope.into_iter().rev() {
                body = Expr::lam(binder_name, binder_type, body, BinderInfo::Default);
            }
            for (binder_name, binder_type, binder_info) in existing.into_iter().rev() {
                body = Expr::lam(binder_name, binder_type, body, binder_info);
            }
            body
        };
        let alternative = &alternative;
        let (pattern, rhs) = if fields == 0 {
            // `Unit → motive pats`, and the alternative `fun _ => rhs`.
            let unit = Expr::const_(Name::from_components(["Unit", "unit"]), Vec::new());
            let (ExprNode::ForallE { body: pattern, .. }, ExprNode::Lam { body: rhs, .. }) =
                (alternative_type.node(), alternative.node())
            else {
                return Err(SHAPE);
            };
            (
                pattern
                    .subst_loose(0, std::slice::from_ref(&unit))
                    .map_err(|_| SHAPE)?,
                rhs.subst_loose(0, std::slice::from_ref(&unit))
                    .map_err(|_| SHAPE)?,
            )
        } else {
            let mut pattern = alternative_type.clone();
            let mut rhs = alternative.clone();
            let mut own: Vec<String> = Vec::new();
            for _ in 0..fields {
                let (
                    ExprNode::ForallE {
                        body: pattern_body, ..
                    },
                    ExprNode::Lam {
                        binder_name,
                        binder_type,
                        body: rhs_body,
                        ..
                    },
                ) = (pattern.node(), rhs.node())
                else {
                    return Err(SHAPE);
                };
                if internal_name(binder_name) {
                    return Err(INTERNAL_BINDER);
                }
                let mut shown = self.bound_name(binder_name, rhs_body);
                // The patterns use every field, so one may not shadow an earlier one.
                if own.contains(&shown) {
                    let base = shown.clone();
                    shown = (1u64..)
                        .map(|i| format!("{base}_{i}"))
                        .find(|candidate| !self.names.contains(candidate))
                        .unwrap_or(base);
                }
                self.bind(shown.clone(), binder_type);
                own.push(shown);
                let (next_pattern, next_rhs) = (pattern_body.clone(), rhs_body.clone());
                pattern = next_pattern;
                rhs = next_rhs;
            }
            (pattern, rhs)
        };
        let (_, motive_args) = spine(&pattern);
        let Some(start) = motive_args.len().checked_sub(discriminants) else {
            return Err(SHAPE);
        };
        let mut line = Format::text("| ");
        for (index, pattern) in motive_args[start..].iter().enumerate() {
            if index > 0 {
                line = line.then(Format::text(", "));
            }
            // Defaults only apply when constructing a value. In a pattern
            // omitting a field would turn a constraint into a wildcard.
            let defaults = std::mem::replace(&mut self.pp.structure_defaults, true);
            let printed = self.doc(pattern, 0);
            self.pp.structure_defaults = defaults;
            line = line.then(printed?);
        }
        let rhs = self.doc(&rhs, 0)?;
        Ok(line
            .then(Format::text(" =>"))
            .then(node(Format::Line.then(rhs))))
    }
}
