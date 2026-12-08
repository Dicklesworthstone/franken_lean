//! Bind only the scalar coercions actually erased by template normalization.
//!
//! A pair is checked by elaborating a fresh, arbitrary argument in the original
//! source scope. This invokes ordinary CoeT selection, including custom CoeTC
//! and CoeDep paths. Checking Coe alone would miss those overrides. The closed
//! result must reduce to the pin's raw-preserving conversion and may reference
//! only the independently extracted runtime model. Implicit declId coercions
//! need a template-origin representation before their source info is preserved.

use super::*;
use crate::{Budget, Outcome};
use fln_core::expr::ExprNode;
use fln_elab::source::scope::SourceScope;
use fln_kernel::verdict::Verdict;
use fln_syntax::source::{BytePos, ByteSpan, SourceInfo};
use std::collections::HashSet;

fn supported(actual: &Name, expected: &Name) -> bool {
    (*expected == name("term")
        && ["ident", "num", "str", "char", "name", "scientific"]
            .into_iter()
            .any(|kind| *actual == name(kind)))
        || (*actual == name("num")
            && ["prec", "prio"]
                .into_iter()
                .any(|kind| *expected == name(kind)))
}

fn atom(text: &str) -> Syntax {
    Syntax::atom(SourceInfo::None, text)
}

fn null(values: Vec<Syntax>) -> Syntax {
    Syntax::node(name("null"), values)
}

fn local() -> Syntax {
    Syntax::Ident {
        info: SourceInfo::None,
        raw_val: ByteSpan::empty_at(BytePos(0)).into(),
        val: name("_fln_scalar_macro_coercion"),
        preresolved: Vec::new(),
    }
}

fn syntax_type(category: &Name) -> Syntax {
    use super::selection::{application, identifier};
    let literal = Syntax::node(
        name("Lean.Parser.Term.quotedName"),
        vec![Syntax::node(
            name("name"),
            vec![atom(&format!("`{}", category.to_display_string()))],
        )],
    );
    application(
        identifier("Lean.TSyntax"),
        vec![application(
            identifier("List.cons"),
            vec![literal, identifier("List.nil")],
        )],
    )
}

/// Canonical syntax avoids re-parsing the query through user notation. The
/// simple binder shadows any same-named source/global declaration lexically.
fn query(actual: &Name, expected: &Name) -> Syntax {
    let body = Syntax::node(
        name("Lean.Parser.Term.show"),
        vec![
            atom("show"),
            syntax_type(expected),
            Syntax::node(
                name("Lean.Parser.Term.fromTerm"),
                vec![atom("from"), local()],
            ),
        ],
    );
    let lambda = Syntax::node(
        name("Lean.Parser.Term.fun"),
        vec![
            atom("fun"),
            Syntax::node(
                name("Lean.Parser.Term.basicFun"),
                vec![
                    null(vec![local()]),
                    null(vec![Syntax::node(
                        name("Lean.Parser.Term.typeSpec"),
                        vec![atom(":"), syntax_type(actual)],
                    )]),
                    atom("=>"),
                    body,
                ],
            ),
        ],
    );
    Syntax::node(
        name("Lean.Parser.Command.check"),
        vec![atom("#check"), lambda],
    )
}

fn constant(label: &str) -> Expr {
    Expr::const_(name(label), Vec::new())
}

fn call(label: &str, levels: Vec<Level>, arguments: impl IntoIterator<Item = Expr>) -> Expr {
    arguments
        .into_iter()
        .fold(Expr::const_(name(label), levels), Expr::app)
}

fn quoted(category: &Name) -> Expr {
    // supported() admits only these fixed, string-component parser categories.
    category.to_display_string().split('.').fold(
        constant("Lean.Name.anonymous"),
        |parent, component| {
            call(
                "Lean.Name.str",
                Vec::new(),
                [parent, Expr::lit(Literal::Str(component.to_owned()))],
            )
        },
    )
}

fn list(type_: Expr, values: impl IntoIterator<Item = Expr>) -> Expr {
    let values = values.into_iter().collect::<Vec<_>>();
    let nil = call("List.nil", vec![Level::zero()], [type_.clone()]);
    values.into_iter().rev().fold(nil, |tail, value| {
        call(
            "List.cons",
            vec![Level::zero()],
            [type_.clone(), value, tail],
        )
    })
}

/// Observed from the pin's elaborated fresh-argument conversions, obtained by
/// importing Lean and printing all eight definitions with pp.all. These
/// conversions are TSyntax.mk (TSyntax.raw x), preserving the captured syntax.
fn expected(actual: &Name, target: &Name) -> Expr {
    let actual_kinds = list(constant("Lean.SyntaxNodeKind"), [quoted(actual)]);
    let target_kinds = list(constant("Lean.SyntaxNodeKind"), [quoted(target)]);
    let domain = call("Lean.TSyntax", Vec::new(), [actual_kinds.clone()]);
    let raw = call(
        "Lean.TSyntax.raw",
        Vec::new(),
        [
            actual_kinds,
            Expr::bvar(0).expect("fixed macro coercion binder"),
        ],
    );
    let body = call("Lean.TSyntax.mk", Vec::new(), [target_kinds, raw]);
    Expr::lam(name("value"), domain, body, BinderInfo::Default)
}

fn pinned_expression(value: &Expr) -> Result<(), EngineExecutionError> {
    const MAX_NODES: usize = 4096;
    let known = |name: &Name| super::model::contains(name) || super::model::contains_coercion(name);
    let mut pending = vec![value];
    let mut seen = HashSet::new();
    let mut work = 0usize;
    while let Some(value) = pending.pop() {
        work += 1;
        if work > MAX_NODES {
            return Err(limit("source macro selected scalar coercion", MAX_NODES));
        }
        if !seen.insert(value.allocation_identity()) {
            continue;
        }
        match value.node() {
            ExprNode::Const { name, .. } if !known(name) => {
                return Err(unsupported(
                    "an exported scalar macro with a custom selected coercion",
                ));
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
            ExprNode::Proj {
                struct_name, expr, ..
            } => {
                if !known(struct_name) {
                    return Err(unsupported(
                        "an exported scalar macro with a custom selected coercion",
                    ));
                }
                pending.push(expr);
            }
            ExprNode::MData { expr, .. } => pending.push(expr),
            ExprNode::FVar { .. } | ExprNode::MVar { .. } => {
                return Err(unsupported(
                    "an exported macro with a local or unresolved scalar coercion",
                ));
            }
            _ => {}
        }
    }
    Ok(())
}

pub(in crate::source_check::grammar) fn validate(
    environment: &Environment,
    scope: &SourceScope,
    budget: Budget,
    pairs: &[(Name, Name)],
) -> Result<Outcome<()>, EngineExecutionError> {
    if pairs.len() > 9 {
        return Err(limit("source macro scalar coercion pairs", 9));
    }
    for (actual, target) in pairs {
        // Unlike an explicit `$n:ident` quoted declaration wrapper, the pin's
        // implicit Coe wrapper has SourceInfo.none. Normalized templates do not
        // yet retain that origin, so compiling it with quotation info is wrong.
        if *actual == name("ident") && *target == name("Lean.Parser.Command.declId") {
            return Err(unsupported(
                "an implicit declaration-name coercion in an exported scalar macro",
            ));
        }
        if !supported(actual, target) {
            return Err(unsupported(
                "a scalar macro coercion outside the normalized syntax algebra",
            ));
        }
        let (candidate, captured) = match crate::source_records::elaboration_outcome(
            fln_elab::elaborate_check_in_scope_with_budget(
                &query(actual, target),
                Name::num(Name::anonymous(), u64::MAX - 1),
                environment,
                budget,
                scope,
            ),
        )? {
            Outcome::Complete(candidate) => candidate,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let Declaration::Defn(candidate) = candidate else {
            return Err(unsupported(
                "a scalar macro coercion without a checked query candidate",
            ));
        };
        if !captured.is_empty() || !candidate.base.level_params.is_empty() {
            return Err(unsupported(
                "an exported macro with a section-dependent scalar coercion",
            ));
        }
        pinned_expression(&candidate.value)?;
        match fln_kernel::check_def_eq(
            environment,
            &[],
            &candidate.value,
            &expected(actual, target),
            budget,
        ) {
            Outcome::Complete(Verdict::Accepted { .. }) => {}
            Outcome::Complete(_) => {
                return Err(unsupported(
                    "an exported scalar macro with changed coercion semantics",
                ));
            }
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        }
    }
    Ok(Outcome::Complete(()))
}

#[cfg(test)]
#[path = "coercions_tests.rs"]
mod tests;
