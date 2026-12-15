//! Checked companions of `declare_syntax_cat` (Lean/Elab/Syntax.lean).
//!
//! A category registration names a real public-meta marker definition and a
//! quotation parser. Neither a same-named axiom nor a private parser-table
//! entry is authority to export a category to another source module.

use super::declarations::Limits;
use crate::{EngineExecutionError, Environment};
use fln_core::expr::Expr;
use fln_core::level::Level;
use fln_core::name::{LeafView, Name};
use fln_env::constants::{
    ConstantInfo, ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints,
};
use fln_parse::extensions::{Descr, SyntaxDecl};

fn name(spelling: &str) -> Name {
    Name::from_components(spelling.split('.'))
}

fn unsupported(feature: &'static str) -> EngineExecutionError {
    EngineExecutionError::NotImplemented { feature }
}

pub(super) fn owner(category: &Name) -> Name {
    name("Lean.Parser.Category").append_core(category)
}

/// The pin keeps the category's written name global. The caller resolves the
/// quotation declaration in its command scope, including `_root_` escapes.
pub(super) fn quotation(
    module: &Name,
    declaration: &Name,
    category: &Name,
) -> Result<SyntaxDecl, EngineExecutionError> {
    quotation_named(module, declaration, category)
}

fn quotation_named(
    module: &Name,
    declaration: &Name,
    category: &Name,
) -> Result<SyntaxDecl, EngineExecutionError> {
    let LeafView::Str(suffix) = category.leaf_view() else {
        return Err(unsupported("a syntax category without a string name"));
    };
    // Lean.Parser.maxPrec, also used by the native source-description builder.
    let max_prec = 1024;
    Ok(SyntaxDecl {
        module: module.clone(),
        decl: declaration.clone(),
        category: Some(name("term")),
        leading: true,
        priority: 1000,
        scope: None,
        descr: Descr::Node {
            kind: name("Lean.Parser.Term.quot"),
            prec: max_prec,
            body: Box::new(Descr::Node {
                // `quote name` is evaluated before the generated definition
                // is elaborated in the surrounding command namespace.
                kind: Name::str(category.clone(), "quot"),
                prec: max_prec,
                body: Box::new(Descr::Binary(
                    name("andthen"),
                    Box::new(Descr::Symbol(format!("`({suffix}| "))),
                    Box::new(Descr::Binary(
                        name("andthen"),
                        Box::new(Descr::Cat(category.clone(), 0)),
                        Box::new(Descr::Symbol(")".into())),
                    )),
                )),
            }),
        },
    })
}

/// Recognize only the exact generated description. In particular, an arbitrary
/// parser whose outer node kind differs from its declaration is not admitted.
pub(super) fn quotation_category(declaration: &SyntaxDecl) -> Option<Name> {
    let Descr::Node { body, .. } = &declaration.descr else {
        return None;
    };
    let Descr::Node { body, .. } = body.as_ref() else {
        return None;
    };
    let Descr::Binary(_, _, body) = body.as_ref() else {
        return None;
    };
    let Descr::Binary(_, category, _) = body.as_ref() else {
        return None;
    };
    let Descr::Cat(category, _) = category.as_ref() else {
        return None;
    };
    let expected = quotation_named(&declaration.module, &declaration.decl, category).ok()?;
    (*declaration == expected).then(|| category.clone())
}

pub(super) fn definition(
    category: &Name,
    environment: &Environment,
    limits: Limits,
) -> Result<DefinitionVal, EngineExecutionError> {
    let owner = owner(category);
    let mut current = owner.clone();
    let mut depth = 0;
    let mut bytes = 0usize;
    while !current.is_anonymous() {
        depth += 1;
        if depth > limits.max_depth.min(64) || depth > limits.max_nodes {
            return Err(EngineExecutionError::SourceScopeLimit {
                resource: "source syntax category name depth",
                limit: limits.max_depth.min(64),
            });
        }
        if let LeafView::Str(component) = current.leaf_view() {
            bytes = bytes.saturating_add(component.len());
            if bytes > limits.max_bytes {
                return Err(EngineExecutionError::SourceScopeLimit {
                    resource: "source syntax category name bytes",
                    limit: limits.max_bytes,
                });
            }
        }
        current = current.parent();
    }
    if !matches!(category.leaf_view(), LeafView::Str(_)) {
        return Err(unsupported("a syntax category without a string name"));
    }
    let type_name = name("Lean.Parser.Category");
    let constructor = name("Lean.Parser.Category.mk");
    if !is_marker_type(environment, &type_name, &constructor) {
        return Err(unsupported(
            "source syntax categories require the checked Lean.Parser.Category structure",
        ));
    }
    Ok(DefinitionVal {
        base: ConstantVal {
            name: owner.clone(),
            level_params: Vec::new(),
            type_: Expr::const_(type_name, Vec::new()),
        },
        value: Expr::const_(constructor, Vec::new()),
        hints: ReducibilityHints::Regular(1),
        safety: DefinitionSafety::Safe,
        all: vec![owner],
    })
}

pub(in crate::source_check) fn is_marker_type(
    environment: &Environment,
    type_name: &Name,
    constructor: &Name,
) -> bool {
    // The real pin declares an empty, monomorphic structure in Init.Notation.
    // A same-spelled axiom or a changed constructor cannot stand in for it.
    let valid_type = matches!(environment.find(type_name), Some(ConstantInfo::Induct(value))
        if value.base.level_params.is_empty()
            && value.base.type_ == Expr::sort(Level::one())
            && value.num_params == 0
            && value.num_indices == 0
            && value.all.as_slice() == std::slice::from_ref(type_name)
            && value.ctors.as_slice() == std::slice::from_ref(constructor)
            && value.num_nested == 0
            && !value.is_unsafe
            && !value.is_rec);
    let type_ = Expr::const_(type_name.clone(), Vec::new());
    let valid_constructor = matches!(environment.find(constructor), Some(ConstantInfo::Ctor(value))
        if value.base.level_params.is_empty()
            && value.base.type_ == type_
            && &value.induct == type_name
            && value.cidx == 0
            && value.num_params == 0
            && value.num_fields == 0
            && !value.is_unsafe);
    valid_type && valid_constructor
}

pub(super) fn validate_admitted(
    category: &Name,
    private: &Environment,
    public: Option<&Environment>,
) -> Result<(), EngineExecutionError> {
    let expected = definition(category, private, Limits::default())?;
    if !matches!(private.find(&expected.base.name), Some(ConstantInfo::Defn(actual))
        if *actual == expected)
    {
        return Err(unsupported(
            "a module category without its exact checked private definition",
        ));
    }
    if let Some(public) = public {
        let valid = match public.find(&expected.base.name) {
            Some(ConstantInfo::Axiom(value)) => !value.is_unsafe && value.base == expected.base,
            Some(ConstantInfo::Defn(value)) => *value == expected,
            _ => false,
        };
        if !valid {
            return Err(unsupported(
                "a module category without its independently checked public interface",
            ));
        }
    }
    Ok(())
}
