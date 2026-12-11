//! Standalone macro_rules must convert their final typed syntax to raw Syntax.
//! The selected conversion belongs to their source scope. In addition to an
//! ordinary arbitrary-value query, inspect all potentially applicable
//! value-dependent instances: a quotation constructs TSyntax.mk and Syntax.nodeN,
//! so a shape-specific CoeDep or CoeT can differ from an arbitrary-value probe.

use super::*;
use crate::{Budget, Outcome};
use fln_core::expr::{ExprNode, MVarId};
use fln_elab::instances::{InstanceRegistry, InstanceRegistryError};
use fln_elab::source::scope::SourceScope;
use fln_syntax::source::{BytePos, ByteSpan, SourceInfo};

fn constant(label: &str) -> Expr {
    Expr::const_(name(label), Vec::new())
}

fn call(label: &str, arguments: impl IntoIterator<Item = Expr>) -> Expr {
    arguments.into_iter().fold(constant(label), Expr::app)
}

fn singleton(value: Expr) -> Expr {
    let element = constant("Lean.SyntaxNodeKind");
    let nil = Expr::app(
        Expr::const_(name("List.nil"), vec![Level::zero()]),
        element.clone(),
    );
    [element, value, nil].into_iter().fold(
        Expr::const_(name("List.cons"), vec![Level::zero()]),
        Expr::app,
    )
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
        val: name("_fln_raw_macro_coercion"),
        preresolved: Vec::new(),
    }
}

fn query(category: Syntax) -> Syntax {
    use super::selection::{application, identifier};
    let type_ = application(
        identifier("Lean.TSyntax"),
        vec![application(
            identifier("List.cons"),
            vec![category, identifier("List.nil")],
        )],
    );
    let body = Syntax::node(
        name("Lean.Parser.Term.show"),
        vec![
            atom("show"),
            identifier("Lean.Syntax"),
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
                        vec![atom(":"), type_],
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

fn registry_error(error: InstanceRegistryError) -> EngineExecutionError {
    if matches!(error, InstanceRegistryError::Limit) {
        limit(
            "source macro raw coercion instance index",
            Limits::default().max_nodes,
        )
    } else {
        unsupported("invalid source macro raw coercion instance metadata")
    }
}

fn refuse_value_dependent(
    environment: &Environment,
    registry: &InstanceRegistry,
    type_: &Expr,
    work_left: &mut usize,
) -> Result<(), EngineExecutionError> {
    for class in ["CoeDep", "CoeT"] {
        // A metavariable intentionally matches every value shape, including
        // constructors nested beneath TSyntax.mk. This is an index query only;
        // it is never submitted to admission or treated as a solved instance.
        let goal = [
            type_.clone(),
            Expr::mvar(MVarId(name("_fln_any_quoted_syntax"))),
            constant("Lean.Syntax"),
        ]
        .into_iter()
        .fold(Expr::const_(name(class), vec![Level::one(); 2]), Expr::app);
        for candidate in registry
            .potential_candidates(environment, &name(class), &goal, work_left)
            .map_err(registry_error)?
        {
            *work_left = work_left.checked_sub(1).ok_or_else(|| {
                limit(
                    "source macro raw coercion candidates",
                    Limits::default().max_nodes,
                )
            })?;
            if !super::model::is_pinned_coercion(environment, &candidate.declaration) {
                return Err(unsupported(
                    "an exported macro_rules result with a potentially applicable value-dependent coercion",
                ));
            }
        }
    }
    Ok(())
}

fn rigid_inductive(environment: &Environment, mut value: &Expr) -> Option<Name> {
    for _ in 0..Limits::default().max_depth {
        match value.node() {
            ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } => value = f,
            ExprNode::Const { name, .. }
                if matches!(environment.find(name), Some(ConstantInfo::Induct(_))) =>
            {
                return Some(name.clone());
            }
            _ => return None,
        }
    }
    None
}

/// Section instance parameters are not registry rows. A shape-specific one
/// can be selected by a constructed quotation while the generic probe ignores
/// it; the pin then rejects the generated Macro owner for its extra parameter.
fn refuse_section_dependencies(
    environment: &Environment,
    scope: &SourceScope,
) -> Result<(), EngineExecutionError> {
    for local in scope.variables.declared() {
        if local.binder_info != BinderInfo::InstImplicit {
            continue;
        }
        let mut value = &local.type_;
        let mut work = 0usize;
        loop {
            work += 1;
            if work > Limits::default().max_nodes {
                return Err(limit(
                    "source macro section coercion parameters",
                    Limits::default().max_nodes,
                ));
            }
            match value.node() {
                ExprNode::ForallE { body, .. } | ExprNode::MData { expr: body, .. } => value = body,
                _ => break,
            }
        }
        let mut arguments = Vec::new();
        while let ExprNode::App { f, a } = value.node() {
            work += 1;
            if work > Limits::default().max_nodes {
                return Err(limit(
                    "source macro section coercion parameters",
                    Limits::default().max_nodes,
                ));
            }
            arguments.push(a);
            value = f;
        }
        if let ExprNode::Const { name: class, .. } = value.node() {
            // A different rigid class cannot be selected as a value-dependent
            // raw conversion. Alias or variable heads remain conservative.
            if *class != name("CoeDep")
                && *class != name("CoeT")
                && matches!(environment.find(class), Some(ConstantInfo::Induct(_)))
            {
                continue;
            }
            if (*class == name("CoeDep") || *class == name("CoeT")) && arguments.len() == 3 {
                let domain = rigid_inductive(environment, arguments[2]);
                let range = rigid_inductive(environment, arguments[0]);
                if domain.is_some_and(|domain| domain != name("Lean.TSyntax"))
                    || range.is_some_and(|range| range != name("Lean.Syntax"))
                {
                    continue;
                }
            }
        }
        return Err(unsupported(
            "an exported macro_rules result with a potentially applicable section-instance coercion",
        ));
    }
    Ok(())
}

pub(in crate::source_check::grammar) fn validate(
    environment: &Environment,
    scope: &SourceScope,
    budget: Budget,
    categories: &[Name],
) -> Result<Outcome<()>, EngineExecutionError> {
    const MAX_CATEGORIES: usize = 64;
    if categories.is_empty() {
        return Ok(Outcome::Complete(()));
    }
    if categories.len() > MAX_CATEGORIES {
        return Err(limit("source macro raw result categories", MAX_CATEGORIES));
    }
    refuse_section_dependencies(environment, scope)?;
    let registry = InstanceRegistry::read_with_scopes(environment, &scope.instance_scopes)
        .map_err(registry_error)?;
    let mut work_left = Limits::default().max_nodes;
    let mut usage = Usage { work: 0, bytes: 0 };
    let mut seen = BTreeSet::new();
    for category in categories {
        if category.is_anonymous() {
            return Err(unsupported("an anonymous source macro result category"));
        }
        super::measure_name(category, &mut usage, Limits::default())?;
        if !seen.insert(category) {
            continue;
        }
        let (literal, value) = super::coercions::kind_literal(category);
        let kinds = singleton(value);
        let type_ = call("Lean.TSyntax", [kinds.clone()]);
        refuse_value_dependent(environment, &registry, &type_, &mut work_left)?;
        let expected = Expr::lam(
            name("value"),
            type_,
            call(
                "Lean.TSyntax.raw",
                [kinds, Expr::bvar(0).expect("fixed raw coercion binder")],
            ),
            BinderInfo::Default,
        );
        match super::coercions::check_conversion(
            environment,
            scope,
            budget,
            query(literal),
            expected,
            "an exported macro_rules result with changed raw syntax coercion semantics",
        )? {
            Outcome::Complete(()) => {}
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        }
    }
    Ok(Outcome::Complete(()))
}

#[cfg(test)]
mod tests;
