//! Bind template normalization to the dictionaries selected at its source site.
//!
//! The pin's mkSyntaxQuotation searches Pure, Bind, Monad, MonadRef and
//! MonadQuotation separately. elabMacro adds Functor.map and macro_rules adds
//! MonadExcept's fallback. A later source instance must not silently inherit
//! the fixed, state-preserving implementation emitted by this compiler.

use super::*;
use crate::{Budget, Outcome};
use fln_core::expr::ExprNode;
use fln_elab::source::scope::SourceScope;
use fln_kernel::verdict::Verdict;
use fln_syntax::source::{BytePos, ByteSpan, SourceInfo};
use std::collections::HashSet;

pub(super) fn identifier(label: &str) -> Syntax {
    Syntax::Ident {
        info: SourceInfo::None,
        raw_val: ByteSpan::empty_at(BytePos(0)).into(),
        val: Name::str(Name::anonymous(), "_root_").append_core(&name(label)),
        preresolved: Vec::new(),
    }
}

pub(super) fn application(head: Syntax, arguments: Vec<Syntax>) -> Syntax {
    Syntax::node(
        name("Lean.Parser.Term.app"),
        vec![head, Syntax::node(name("null"), arguments)],
    )
}

fn pinned_term(value: &Expr) -> Result<(), EngineExecutionError> {
    const MAX_NODES: usize = 4096;
    let mut pending = vec![value];
    let mut seen = HashSet::new();
    let mut work = 0usize;
    while let Some(value) = pending.pop() {
        work += 1;
        if work > MAX_NODES {
            return Err(limit("source macro selected dictionary", MAX_NODES));
        }
        if !seen.insert(value.allocation_identity()) {
            continue;
        }
        match value.node() {
            ExprNode::Const { name, .. } if !super::model::contains(name) => {
                return Err(unsupported(
                    "exported scalar macros require their selected pinned dictionaries",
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
                if !super::model::contains(struct_name) {
                    return Err(unsupported(
                        "exported scalar macros require their selected pinned dictionaries",
                    ));
                }
                pending.push(expr);
            }
            ExprNode::MData { expr, .. } => pending.push(expr),
            ExprNode::FVar { .. } | ExprNode::MVar { .. } => {
                return Err(unsupported(
                    "an exported macro with a local or unresolved dictionary",
                ));
            }
            _ => {}
        }
    }
    Ok(())
}

pub(super) fn synthesize(
    environment: &Environment,
    scope: &SourceScope,
    budget: Budget,
    goal: Syntax,
) -> Result<Outcome<Expr>, EngineExecutionError> {
    let query = Syntax::node(
        name("Lean.Parser.Command.synth"),
        vec![Syntax::atom(SourceInfo::None, "#synth"), goal],
    );
    let (candidate, captured) = match crate::source_records::elaboration_outcome(
        fln_elab::elaborate_check_in_scope_with_budget(
            &query,
            Name::num(Name::anonymous(), u64::MAX),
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
            "a source macro dictionary without a checked query candidate",
        ));
    };
    if !captured.is_empty() || !candidate.base.level_params.is_empty() {
        return Err(unsupported(
            "an exported macro with a section-dependent dictionary",
        ));
    }
    pinned_term(&candidate.value)?;
    Ok(Outcome::Complete(candidate.value))
}

fn call(label: &str, levels: Vec<Level>, arguments: impl IntoIterator<Item = Expr>) -> Expr {
    arguments
        .into_iter()
        .fold(Expr::const_(name(label), levels), Expr::app)
}

fn constant(label: &str) -> Expr {
    Expr::const_(name(label), Vec::new())
}

/// Exact #synth terms observed from the pinned Init.Notation import. Aliases
/// and projection reduction are compared by the kernel, not by printer text.
fn expected() -> Vec<(&'static str, Expr)> {
    let exception = constant("Lean.Macro.Exception");
    let state = constant("Lean.Macro.State");
    let context = constant("Lean.Macro.Context");
    let macro_m = constant("Lean.MacroM");
    let state_m = call(
        "EStateM",
        vec![Level::zero()],
        [exception.clone(), state.clone()],
    );
    let state_monad = call(
        "EStateM.instMonad",
        vec![Level::zero()],
        [exception.clone(), state.clone()],
    );
    let reader_monad = call(
        "ReaderT.instMonad",
        vec![Level::zero(); 2],
        [context.clone(), state_m.clone(), state_monad.clone()],
    );
    let applicative = call(
        "ReaderT.instApplicativeOfMonad",
        vec![Level::zero(); 2],
        [context.clone(), state_m.clone(), state_monad.clone()],
    );
    let state_except = call(
        "EStateM.instMonadExceptOfOfBacktrackable",
        vec![Level::zero()],
        [
            exception.clone(),
            state.clone(),
            Expr::const_(name("PUnit"), vec![Level::one()]),
            call("EStateM.nonBacktrackable", vec![Level::zero()], [state]),
        ],
    );
    let reader_except = call(
        "ReaderT.instMonadExceptOf",
        vec![Level::zero(); 3],
        [
            context.clone(),
            state_m.clone(),
            exception.clone(),
            state_except,
        ],
    );
    vec![
        (
            "Pure",
            call(
                "Applicative.toPure",
                vec![Level::zero(); 2],
                [macro_m.clone(), applicative],
            ),
        ),
        (
            "Bind",
            call(
                "Monad.toBind",
                vec![Level::zero(); 2],
                [macro_m.clone(), reader_monad.clone()],
            ),
        ),
        (
            "Functor",
            call(
                "ReaderT.instFunctorOfMonad",
                vec![Level::zero(); 2],
                [context, state_m, state_monad],
            ),
        ),
        ("Monad", reader_monad),
        ("Lean.MonadRef", constant("Lean.Macro.instMonadRefMacroM")),
        (
            "Lean.MonadQuotation",
            constant("Lean.Macro.instMonadQuotationMacroM"),
        ),
        (
            "MonadExcept",
            call(
                "instMonadExceptOfMonadExceptOf",
                vec![Level::zero(); 3],
                [exception, macro_m, reader_except],
            ),
        ),
    ]
}

pub(in crate::source_check::grammar) fn validate(
    environment: &Environment,
    scope: &SourceScope,
    budget: Budget,
) -> Result<Outcome<()>, EngineExecutionError> {
    for (class, expected) in expected() {
        let mut arguments = Vec::new();
        if class == "MonadExcept" {
            arguments.push(identifier("Lean.Macro.Exception"));
        }
        arguments.push(identifier("Lean.MacroM"));
        let value = match synthesize(
            environment,
            scope,
            budget,
            application(identifier(class), arguments),
        )? {
            Outcome::Complete(value) => value,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        match fln_kernel::check_def_eq(environment, &[], &value, &expected, budget) {
            Outcome::Complete(Verdict::Accepted { .. }) => {}
            Outcome::Complete(_) => {
                return Err(unsupported(
                    "an exported scalar macro with changed selected monad semantics",
                ));
            }
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        }
    }
    Ok(Outcome::Complete(()))
}

#[cfg(test)]
#[path = "selection_tests.rs"]
mod tests;
