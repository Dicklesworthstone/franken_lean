//! Goal display shares the normal bounded term printer and its name resolution.
use super::*;
use fln_elab::{
    lctx::LocalDecl,
    source::trace::{SourceTrace, TraceContent},
};

fn close(expr: &Expr, locals: &[LocalDecl]) -> Result<Expr, Unsupported> {
    let mut closed = expr.clone();
    for (index, local) in locals.iter().rev().enumerate() {
        closed = closed
            .abstract_fvar(
                &local.id,
                u32::try_from(index).map_err(|_| Unsupported("too many goal locals"))?,
            )
            .map_err(|_| Unsupported("goal local scope"))?;
    }
    if closed.has_fvar() {
        return Err(Unsupported("unknown free variable in goal"));
    }
    Ok(closed)
}

/// The left-hand side of a conv goal's annotated target `@Eq α lhs rhs`
/// (`fln_elab::source::trace::LHS_GOAL_KEY`).
fn conv_lhs(target: &Expr) -> Option<&Expr> {
    let ExprNode::MData { data, expr } = target.node() else {
        return None;
    };
    let key = fln_core::name::Name::from_components([fln_elab::source::trace::LHS_GOAL_KEY]);
    if !matches!(
        data.find(&key),
        Some(fln_core::options::DataValue::OfBool(true))
    ) {
        return None;
    }
    let ExprNode::App { f, .. } = expr.node() else {
        return None;
    };
    let ExprNode::App { f, a: lhs } = f.node() else {
        return None;
    };
    let ExprNode::App { f, .. } = f.node() else {
        return None;
    };
    matches!(f.node(), ExprNode::Const { name, .. }
        if name == &fln_core::name::Name::from_components(["Eq"]))
    .then_some(lhs)
}

/// The names a goal display shows for `locals`, outermost first: a hygienic or
/// shadowed name gains `✝` and a superscript index, as the pin's `ppGoal` shows it.
fn shown_names(locals: &[LocalDecl]) -> Result<Vec<String>, Unsupported> {
    let mut names = Vec::new();
    let mut used = std::collections::HashSet::new();
    let mut stems = std::collections::HashMap::<String, usize>::new();
    for local in locals.iter().rev() {
        let hygienic = local.user_name.has_macro_scopes();
        let base = if hygienic {
            escaped_name(&local.user_name.erase_macro_scopes())
        } else if accessible(&local.user_name) {
            escaped_name(&local.user_name)
        } else {
            return Err(Unsupported(
                "the original inaccessible goal name is unavailable",
            ));
        };
        let mut shown = base.clone();
        if hygienic || used.contains(&local.user_name) {
            let index = stems.entry(base.clone()).or_default();
            let number = if *index == 0 {
                String::new()
            } else {
                index
                    .to_string()
                    .chars()
                    .map(|c| {
                        SUPERSCRIPTS
                            .chars()
                            .nth(c.to_digit(10).unwrap() as usize)
                            .unwrap()
                    })
                    .collect()
            };
            shown = format!("{base}✝{number}");
            *index += 1;
        }
        // Hygiene does not shadow an independently accessible outer name.
        used.insert(local.user_name.clone());
        names.push(shown);
    }
    names.reverse();
    Ok(names)
}

impl Printer<'_> {
    /// Enter the leading binders of a `#check` candidate closed over section variables
    /// (`fln_elab::source::scope::elaborate_check`): one per entry of `positions`, which index
    /// `variables`, the scope's whole `variable` list. Each is shown as the pin's message shows
    /// that variable, free in its local context: a variable a later one shadows shows as `x✝`
    /// (`LocalContext.sanitizeNames`), whether or not the later one is used. Returns the value
    /// and type under the binders.
    pub fn open_section_variables(
        &mut self,
        variables: &[LocalDecl],
        positions: &[usize],
        value: &Expr,
        type_: &Expr,
    ) -> Result<(Expr, Expr), Unsupported> {
        let mut value = value.clone();
        let mut type_ = type_.clone();
        if positions.is_empty() {
            return Ok((value, type_));
        }
        let names = shown_names(variables)?;
        for &position in positions {
            self.tick()?;
            let shown = names
                .get(position)
                .ok_or(Unsupported("a section variable outside its scope"))?;
            let (
                ExprNode::Lam {
                    binder_type,
                    body: value_body,
                    ..
                },
                ExprNode::ForallE {
                    body: type_body, ..
                },
            ) = (value.node(), type_.node())
            else {
                return Err(Unsupported(
                    "a #check candidate without its section binders",
                ));
            };
            self.bind(shown.clone(), binder_type);
            (value, type_) = (value_body.clone(), type_body.clone());
        }
        // The term printed next is the top of the line, as at the pin, where these variables are
        // free rather than bound.
        self.top_names = self.names.len();
        Ok((value, type_))
    }
}

/// `term`, elaborated in `locals`, as a message prints it inline (`MessageData.ofExpr`).
pub fn term_in_locals(
    env: &Environment,
    scope: &fln_elab::source::scope::SourceScope,
    locals: &[LocalDecl],
    term: &Expr,
) -> Result<String, Unsupported> {
    term_in_locals_with_notations(env, scope, locals, term, None)
}

/// `term`, elaborated in `locals`, printed through any active file `notations`.
pub fn term_in_locals_with_notations(
    env: &Environment,
    scope: &fln_elab::source::scope::SourceScope,
    locals: &[LocalDecl],
    term: &Expr,
    notations: Option<&fln_parse::extensions::Notations>,
) -> Result<String, Unsupported> {
    let mut printer = Printer::in_scope(env, scope);
    if let Some(notations) = notations {
        printer = printer.with_notations(notations);
    }
    let fallback;
    let (locals, names) = match shown_names(locals) {
        Ok(names) => (locals, names),
        Err(_) => {
            let (needed, names) = message_locals(&mut printer, locals, term)?;
            fallback = needed;
            (fallback.as_slice(), names)
        }
    };
    for (index, local) in locals.iter().enumerate() {
        printer.tick()?;
        let type_ = close(&local.type_, &locals[..index])?;
        printer.bind(names[index].clone(), &type_);
    }
    let term = close(term, locals)?;
    printer
        .doc(&term, 0)?
        .try_pretty(
            WIDTH,
            format::FormatRenderLimits {
                max_work: 10_000_000,
                max_output_bytes: 1024 * 1024,
            },
        )
        .map_err(|_| Unsupported("message term rendering resource limit"))
}

/// An inline diagnostic needs only its free variables and their types. Keep
/// name disambiguation from the visible context, including unused names.
fn message_locals(
    printer: &mut Printer<'_>,
    locals: &[LocalDecl],
    term: &Expr,
) -> Result<(Vec<LocalDecl>, Vec<String>), Unsupported> {
    let indexed: std::collections::HashMap<_, _> =
        locals.iter().map(|local| (&local.id, local)).collect();
    let mut required = std::collections::HashSet::new();
    let mut seen = std::collections::HashSet::new();
    let mut pending = vec![term];
    while let Some(expr) = pending.pop() {
        printer.tick()?;
        if !expr.has_fvar() || !seen.insert(expr.allocation_identity()) {
            continue;
        }
        match expr.node() {
            ExprNode::FVar { id } if required.insert(id) => {
                let local = indexed
                    .get(id)
                    .ok_or(Unsupported("unknown free variable in message"))?;
                pending.push(&local.type_);
            }
            ExprNode::App { f, a } => pending.extend([f, a]),
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => pending.extend([binder_type, body]),
            ExprNode::LetE {
                type_, value, body, ..
            } => pending.extend([type_, value, body]),
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => pending.push(expr),
            _ => {}
        }
    }
    let visible: Vec<_> = locals
        .iter()
        .filter(|local| local.user_name.has_macro_scopes() || accessible(&local.user_name))
        .cloned()
        .collect();
    let names = shown_names(&visible)?;
    let (needed, names): (Vec<_>, Vec<_>) = visible
        .into_iter()
        .zip(names)
        .filter(|(local, _)| required.contains(&local.id))
        .unzip();
    if needed.len() != required.len() {
        return Err(Unsupported(
            "the original inaccessible goal name is unavailable",
        ));
    }
    Ok((needed, names))
}

/// Render a raw trace without changing goals, definitions or metavariables.
/// An unrenderable expression remains a refusal, even when a guard drops traces.
pub fn render(env: &Environment, event: &SourceTrace) -> Result<String, Unsupported> {
    render_with_notations(env, event, None)
}

/// Render a raw trace through the command's active file `notations`.
pub fn render_with_notations(
    env: &Environment,
    event: &SourceTrace,
    notations: Option<&fln_parse::extensions::Notations>,
) -> Result<String, Unsupported> {
    let goals = match &event.content {
        TraceContent::Goals(goals) => goals,
        TraceContent::Message(message) | TraceContent::Info(message) => {
            return Ok(message.clone());
        }
    };
    let mut displayed = Vec::new();
    let mut total = 0usize;
    for goal in goals {
        let locals = goal.locals.decls();
        let mut printer = Printer::in_scope(env, &event.scope);
        if let Some(notations) = notations {
            printer = printer.with_notations(notations);
        }
        let names = shown_names(locals)?;
        let mut lines = Vec::new();
        if !goal.tag.is_anonymous() {
            lines.push(Format::text(format!("case {}", escaped_name(&goal.tag))));
        }
        let mut group: Vec<String> = Vec::new();
        let mut group_type: Option<Expr> = None;
        let mut type_doc = Format::text("");
        for (index, local) in locals.iter().enumerate() {
            printer.tick()?;
            let type_ = close(&local.type_, &locals[..index])?;
            let shown = &names[index];
            if goal.auxiliary_locals.contains(&local.id) {
                printer.bind(shown.clone(), &type_);
                continue;
            }
            if local.value.is_some() || group_type.as_ref() != Some(&local.type_) {
                if !group.is_empty() {
                    lines.push(
                        Format::text(format!("{} :", group.join(" ")))
                            .then(Format::Line.then(type_doc.clone()).nest(2))
                            .group(),
                    );
                    group.clear();
                }
                type_doc = printer.doc(&type_, 0)?;
                group_type = Some(local.type_.clone());
            }
            if let Some(value) = &local.value {
                let value = close(value, &locals[..index])?;
                lines.push(
                    Format::text(format!("{shown} : "))
                        .then(type_doc.clone())
                        .then(Format::text(" :="))
                        .then(
                            Format::Line
                                .then(if atomic(&value) || value.approx_depth() <= 254 {
                                    printer.doc(&value, 0)?
                                } else {
                                    Format::text("⋯")
                                })
                                .nest(2),
                        )
                        .group(),
                );
                group_type = None;
            } else {
                group.push(shown.clone());
            }
            printer.bind(shown.clone(), &type_);
        }
        if !group.is_empty() {
            lines.push(
                Format::text(format!("{} :", group.join(" ")))
                    .then(Format::Line.then(type_doc).nest(2))
                    .group(),
            );
        }
        // A conv goal `lhs = ?rhs`, annotated (`isLHSGoal?`), shows as `| lhs` (the pin's
        // `getGoalPrefix` and the annotation's delaborator). That delaborator prints the lhs
        // beneath the proposition `lhs = ?rhs`, so a proof lhs is omitted as `⋯`.
        let (prefix, target, beneath_proposition) = match conv_lhs(&goal.target) {
            Some(lhs) => ("| ", lhs, true),
            None => ("⊢ ", &goal.target, false),
        };
        let target = close(target, locals)?;
        let target = if beneath_proposition {
            printer.doc_beneath_proposition(&target, 0)?
        } else {
            printer.doc(&target, 0)?
        };
        lines.push(Format::text(prefix).then(target.nest(2)));
        let document = lines
            .into_iter()
            .reduce(|all, line| all.then(Format::text("\n")).then(line))
            .unwrap_or(Format::Nil);
        let text = document
            .try_pretty(
                WIDTH,
                format::FormatRenderLimits {
                    max_work: 10_000_000,
                    max_output_bytes: (16 * 1024 * 1024usize).saturating_sub(total),
                },
            )
            .map_err(|_| Unsupported("goal trace rendering resource limit"))?;
        total = total
            .checked_add(text.len())
            .filter(|n| *n <= 16 * 1024 * 1024)
            .ok_or(Unsupported("goal trace output limit"))?;
        displayed.push(text);
    }
    Ok(displayed.join("\n\n"))
}
