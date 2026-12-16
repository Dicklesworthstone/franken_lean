//! Raw expression messages (Lean/Util/PPExt.lean and library/print.cpp).
//! These display the checked term, including implicit arguments and universe
//! levels. The syntax tree depth option does not apply to expressions.
use super::*;
use fln_core::options::DataValue;
use std::collections::BTreeSet;

const UNSTABLE_ID: Unsupported = Unsupported("a raw identifier local to the elaborator");
const OUTPUT_LIMIT: usize = 16 * 1024 * 1024;

#[derive(Clone, Copy)]
enum Position {
    Root,
    Child,
    Function,
    ArrowBody,
    LambdaBody,
    ForallBody,
}

enum Step<'a> {
    Term(&'a Expr, Position),
    Text(&'static str),
    Index(u64),
    Enter(Option<String>),
    Leave,
}

fn atomic(term: &Expr) -> bool {
    matches!(
        term.node(),
        ExprNode::Const { .. }
            | ExprNode::BVar { .. }
            | ExprNode::FVar { .. }
            | ExprNode::MVar { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Lit { .. }
    )
}

// The debug printer quotes double quotes only. It reads the bytes up
// to the first NUL, including literal tabs, newlines and backslashes.
fn escaped(text: &str) -> String {
    text.split('\0')
        .next()
        .unwrap_or_default()
        .replace('"', "\\\"")
}

impl Printer<'_> {
    /// Choose a binder name after accounting for the free variables that
    /// opening the *outer* binders would have introduced into this body.
    /// An unused outer name can be shadowed. A constant's root is reserved.
    fn raw_binder(&mut self, hint: &Name, body: &Expr, locals: &[Option<String>]) -> Printed {
        if internal_name(hint) || hint.is_anonymous() {
            return Err(UNSTABLE_ID);
        }
        let base = hint.to_display_string();
        let mut used = BTreeSet::new();
        let mut todo = vec![(body, 1usize)];
        while let Some((e, depth)) = todo.pop() {
            self.tick()?;
            match e.node() {
                ExprNode::Const { name, .. } => {
                    let mut root = name.clone();
                    while !root.parent().is_anonymous() {
                        root = root.parent();
                    }
                    used.insert(root.to_display_string());
                }
                ExprNode::BVar { idx } => {
                    if let Some(index) = (*idx as usize).checked_sub(depth)
                        && let Some(Some(name)) = locals.iter().rev().nth(index)
                    {
                        used.insert(name.clone());
                    }
                }
                ExprNode::App { f, a } => todo.extend([(f, depth), (a, depth)]),
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    todo.extend([(binder_type, depth), (body, depth + 1)]);
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    todo.extend([(type_, depth), (value, depth), (body, depth + 1)]);
                }
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                    todo.push((expr, depth))
                }
                _ => {}
            }
        }
        let mut name = base.clone();
        let mut index = 0;
        while used.contains(&name) {
            self.tick()?;
            index += 1;
            name = format!("{base}_{index}");
        }
        Ok(name)
    }

    fn raw_level(&mut self, level: &Level, out: &mut String) -> Result<(), Unsupported> {
        enum Part<'a> {
            Level(&'a Level, bool),
            Text(&'static str),
        }
        let mut work = vec![Part::Level(level, false)];
        while let Some(part) = work.pop() {
            self.tick()?;
            if out.len() > OUTPUT_LIMIT {
                return Err(Unsupported("raw level output limit"));
            }
            let (level, child) = match part {
                Part::Text(text) => {
                    out.push_str(text);
                    continue;
                }
                Part::Level(l, child) => (l, child),
            };
            if level.is_explicit() {
                out.push_str(&level.get_offset().to_string());
                continue;
            }
            if child && !matches!(level.view(), LevelView::Param(_)) {
                out.push('(');
                work.push(Part::Text(")"));
            }
            match level.view() {
                LevelView::Param(name) => out.push_str(&name.to_display_string()),
                LevelView::Succ(inner) => {
                    out.push_str("succ ");
                    work.push(Part::Level(inner, true));
                }
                LevelView::Max(left, right) | LevelView::IMax(left, right) => {
                    let max = matches!(level.view(), LevelView::Max(..));
                    out.push_str(if max { "max " } else { "imax " });
                    let mut args = vec![left];
                    let mut tail = right;
                    loop {
                        let (a, b) = match tail.view() {
                            LevelView::Max(a, b) if max => (a, b),
                            LevelView::IMax(a, b) if !max => (a, b),
                            _ => break,
                        };
                        self.tick()?;
                        args.push(a);
                        tail = b;
                    }
                    work.push(Part::Level(tail, true));
                    for arg in args.into_iter().rev() {
                        work.extend([Part::Text(" "), Part::Level(arg, true)]);
                    }
                }
                LevelView::MVar(_) => return Err(UNSTABLE_ID),
                LevelView::Zero => unreachable!("explicit levels handled above"),
            }
        }
        Ok(())
    }

    /// Use an explicit stack. Opening a binder is a slot in this stack,
    /// not a substitution through the rest of a potentially shared term.
    pub(super) fn raw_expr(&mut self, e: &Expr) -> Printed {
        use Position::*;
        use Step::*;
        let mut work = vec![Term(e, Root)];
        let mut out = String::new();
        let mut locals = Vec::new();
        while let Some(step) = work.pop() {
            self.tick()?;
            if out.len() > OUTPUT_LIMIT {
                return Err(Unsupported("raw expression output limit"));
            }
            let (e, pos) = match step {
                Text(text) => {
                    out.push_str(text);
                    continue;
                }
                Index(i) => {
                    out.push('.');
                    out.push_str(&(u128::from(i) + 1).to_string());
                    continue;
                }
                Enter(name) => {
                    locals.push(name);
                    continue;
                }
                Leave => {
                    locals.pop();
                    continue;
                }
                Term(e, pos) => (e, pos),
            };
            // The source checker represents a type ascription by an anonymous
            // identity let. Lean elaborates that annotation away.
            if let ExprNode::LetE {
                decl_name,
                value,
                body,
                ..
            } = e.node()
                && decl_name.is_anonymous()
                && matches!(body.node(), ExprNode::BVar { idx: 0 })
            {
                work.push(Term(value, pos));
                continue;
            }
            let arrow = matches!(e.node(), ExprNode::ForallE {
                binder_info: BinderInfo::Default, body, ..
            } if !body.has_loose_bvar(0));
            let lambda = matches!(e.node(), ExprNode::Lam { .. });
            let forall = matches!(e.node(), ExprNode::ForallE { .. }) && !arrow;
            // Projections inherit their base's atomicity. Walk each link once,
            // even when every intermediate projection needs parentheses.
            let mut base = e;
            let mut projections = Vec::new();
            while let ExprNode::Proj { idx, expr, .. } = base.node() {
                self.tick()?;
                projections.push(*idx);
                base = expr;
            }
            let parens = match pos {
                Child => !atomic(base),
                Function => !matches!(e.node(), ExprNode::App { .. }) && !atomic(base),
                ArrowBody => !arrow && !atomic(base),
                LambdaBody if !lambda => {
                    out.push_str(" => ");
                    false
                }
                ForallBody if !forall => {
                    out.push_str(", ");
                    false
                }
                _ => false,
            };
            if parens {
                out.push('(');
                work.push(Text(")"));
            }
            match e.node() {
                ExprNode::BVar { idx } => {
                    let name = locals
                        .iter()
                        .rev()
                        .nth(*idx as usize)
                        .and_then(Option::as_deref)
                        .ok_or(UNSTABLE_ID)?;
                    out.push_str(name);
                }
                ExprNode::FVar { .. } | ExprNode::MVar { .. } => return Err(UNSTABLE_ID),
                ExprNode::Sort { level } => {
                    if level.is_zero() {
                        out.push_str("Prop");
                    } else if let LevelView::Succ(inner) = level.view() {
                        out.push_str("Type");
                        if !inner.is_zero() {
                            out.push_str(".{");
                            self.raw_level(inner, &mut out)?;
                            out.push('}');
                        }
                    } else {
                        out.push_str("Sort.{");
                        self.raw_level(level, &mut out)?;
                        out.push('}');
                    }
                }
                ExprNode::Const { name, levels } => {
                    if internal_name(name) || is_private(name) {
                        return Err(UNSTABLE_ID);
                    }
                    out.push_str(&name.to_display_string());
                    for (i, level) in levels.iter().enumerate() {
                        out.push_str(if i == 0 { ".{" } else { ", " });
                        self.raw_level(level, &mut out)?;
                    }
                    if !levels.is_empty() {
                        out.push('}');
                    }
                }
                ExprNode::App { f, a } => {
                    work.extend([Term(a, Child), Text(" "), Term(f, Function)])
                }
                ExprNode::ForallE {
                    binder_type, body, ..
                } if arrow => {
                    work.extend([
                        Leave,
                        Term(body, ArrowBody),
                        Enter(None),
                        Text(" -> "),
                        Term(binder_type, Child),
                    ]);
                }
                ExprNode::Lam {
                    binder_info,
                    binder_name,
                    binder_type,
                    body,
                }
                | ExprNode::ForallE {
                    binder_info,
                    binder_name,
                    binder_type,
                    body,
                } => {
                    if lambda && !matches!(pos, LambdaBody) {
                        out.push_str("fun");
                    } else if forall && !matches!(pos, ForallBody) {
                        out.push_str("forall");
                    }
                    let (open, close) = match binder_info {
                        BinderInfo::Default => (" (", ")"),
                        BinderInfo::Implicit => (" {", "}"),
                        BinderInfo::StrictImplicit => (" {{", "}}"),
                        BinderInfo::InstImplicit => (" [", "]"),
                    };
                    let name = self.raw_binder(binder_name, body, &locals)?;
                    out.push_str(open);
                    out.push_str(&name);
                    out.push_str(" : ");
                    let tail = if lambda { LambdaBody } else { ForallBody };
                    work.extend([
                        Leave,
                        Term(body, tail),
                        Enter(Some(name)),
                        Text(close),
                        Term(binder_type, Root),
                    ]);
                }
                ExprNode::LetE {
                    decl_name,
                    type_,
                    value,
                    body,
                    non_dep,
                } => {
                    let name = self.raw_binder(decl_name, body, &locals)?;
                    out.push_str(if *non_dep { "have " } else { "let " });
                    out.push_str(&name);
                    out.push_str(" : ");
                    work.extend([
                        Leave,
                        Term(body, Root),
                        Enter(Some(name)),
                        Text("; "),
                        Term(value, Root),
                        Text(" := "),
                        Term(type_, Root),
                    ]);
                }
                ExprNode::Lit { literal } => match literal {
                    Literal::Nat(n) => out.push_str(&nat_decimal(n)),
                    Literal::Str(text) => {
                        out.push('"');
                        out.push_str(&escaped(text));
                        out.push('"');
                    }
                },
                ExprNode::Proj { .. } => {
                    let mut indices = projections.into_iter().peekable();
                    while let Some(idx) = indices.next() {
                        work.push(Index(idx));
                        if !atomic(base) && indices.peek().is_some() {
                            out.push('(');
                            work.push(Text(")"));
                        }
                    }
                    work.push(Term(base, Child));
                }
                ExprNode::MData { data, expr } => {
                    out.push_str("[mdata ");
                    for (key, value) in data.entries() {
                        self.tick()?;
                        if out.len() > OUTPUT_LIMIT {
                            return Err(Unsupported("raw expression output limit"));
                        }
                        out.push_str(&key.to_display_string());
                        out.push(':');
                        match value {
                            DataValue::OfBool(b) => out.push(if *b { '1' } else { '0' }),
                            DataValue::OfNat(n) => out.push_str(&n.to_string()),
                            DataValue::OfName(n) => out.push_str(&n.to_display_string()),
                            DataValue::OfString(s) => out.push_str(&escaped(s)),
                            _ => return Err(Unsupported("raw expression metadata")),
                        }
                        out.push(' ');
                    }
                    work.extend([Text("]"), Term(expr, Root)]);
                }
            }
        }
        if out.len() > OUTPUT_LIMIT {
            return Err(Unsupported("raw expression output limit"));
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn name(text: &str) -> Name {
        Name::from_components([text])
    }

    fn constant(text: &str) -> Expr {
        Expr::const_(name(text), vec![])
    }

    #[test]
    fn opening_binders_respects_shadowing_and_empty_arrow_slots() {
        let env = Environment::new();
        let mut printer = Printer::new(&env);
        let lam = |body| Expr::lam(name("x"), constant("Nat"), body, BinderInfo::Default);
        let var = |idx| Expr::bvar(idx).unwrap();
        for (body, expected) in [
            (var(0), "fun (x : Nat) (x : Nat) => x"),
            (var(1), "fun (x : Nat) (x_1 : Nat) => x"),
        ] {
            assert_eq!(printer.raw_expr(&lam(lam(body))).unwrap(), expected);
        }
        let arrow = Expr::forall_e(name("a"), constant("Nat"), var(1), BinderInfo::Default);
        assert_eq!(
            printer.raw_expr(&lam(arrow)).unwrap(),
            "fun (x : Nat) => Nat -> x"
        );
    }

    #[test]
    fn projection_children_keep_application_parentheses_and_use_one_based_indices() {
        let env = Environment::new();
        let mut printer = Printer::new(&env);
        let proj = |idx, base| Expr::proj(name("Prod"), idx, base);
        for (base, expected) in [
            (constant("p"), "g p.1.2"),
            (Expr::app(constant("f"), constant("x")), "g (((f x).1).2)"),
        ] {
            let term = Expr::app(constant("g"), proj(1, proj(0, base)));
            assert_eq!(printer.raw_expr(&term).unwrap(), expected);
        }
    }

    #[test]
    fn only_right_nested_maxima_flatten() {
        let env = Environment::new();
        let mut printer = Printer::new(&env);
        let u = Level::param(name("u"));
        let v = Level::param(name("v"));
        let w = Level::param(name("w"));
        let max = |l, r| Level::max(l, r).unwrap();
        let left = max(max(u.clone(), v.clone()), w.clone());
        let right = max(u, max(v, w));
        assert_eq!(
            printer.raw_expr(&Expr::sort(left)).unwrap(),
            "Sort.{max (max u v) w}"
        );
        assert_eq!(
            printer.raw_expr(&Expr::sort(right)).unwrap(),
            "Sort.{max u v w}"
        );
    }

    #[test]
    fn shared_subterms_cannot_expand_past_the_printer_budget() {
        let env = Environment::new();
        let mut term = constant("x");
        for _ in 0..32 {
            term = Expr::app(term.clone(), term);
        }
        let mut printer = Printer::new(&env);
        printer.budget = 64;
        assert!(matches!(
            printer.raw_expr(&term),
            Err(Unsupported("the term is too large to print"))
        ));
    }
}
