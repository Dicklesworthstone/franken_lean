//! Which fixed-width words and word operations are the library's own.
//!
//! The pinned compiler gives `UInt64` a machine word and calls the operation its
//! `extern` attribute names. Here the attribute alone is not enough: the
//! declaration and every definition it computes with must also be the pinned
//! ones. A word that is not stays an ordinary structure, and an operation that is
//! not keeps its logical body, which means the same and only runs slower.
//!
//! `words/dependencies.txt` has one row for every declaration reachable from the
//! roots, with its digest. Proofs are listed by name alone and are not entered.
//! The term that mentions a proof is itself bound by its digest and has been
//! checked, so the proof has the right statement, and no result depends on which
//! proof of a statement is given. (A module exports its theorems as axioms.)
//!
//! Regenerate with `FLN_REFERENCE_LIB=<pinned lib/lean> cargo run -p fln
//! --example extract_text_equality -- Words`.

use super::*;
use fln_core::name::LeafView;
use std::collections::HashMap;
use std::sync::OnceLock;

const DEPENDENCIES: &str = include_str!("words/dependencies.txt");

/// The declarations found to be the pinned ones, together with all they reach.
#[derive(Default)]
pub(crate) struct Verified(HashSet<Name>);

fn inventory() -> &'static HashMap<Name, Option<&'static str>> {
    static ROWS: OnceLock<HashMap<Name, Option<&'static str>>> = OnceLock::new();
    ROWS.get_or_init(|| {
        DEPENDENCIES
            .lines()
            .map(|line| {
                let (encoded, digest) = line.split_once('\t').expect("fixed word dependency row");
                let label = encoded.split('/').fold(Name::anonymous(), |label, part| {
                    if let Some(text) = part.strip_prefix("s:") {
                        Name::str(label, text)
                    } else {
                        let number = part.strip_prefix("n:").expect("fixed word name component");
                        Name::num(label, number.parse().expect("fixed word name number"))
                    }
                });
                (label, (digest != "-").then_some(digest))
            })
            .collect()
    })
}

/// Whether `requested` carries the pinned `extern` attribute and means what the
/// pinned library means by it.
pub(crate) fn matches(
    environment: &Environment,
    requested: &Name,
    verified: &mut Verified,
    initializers: Option<&BTreeSet<Name>>,
    externs: &mut Option<fln_elab::externs::ExternTable>,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<bool, IngressError> {
    if !extern_attribute_matches(environment, requested, true, externs, visited, limits)? {
        return Ok(false);
    }
    closure_matches(
        environment,
        requested,
        verified,
        initializers,
        externs,
        visited,
        limits,
    )
}

/// As [`matches`], for a declaration without an `extern` attribute of its own.
pub(crate) fn closure_matches(
    environment: &Environment,
    requested: &Name,
    verified: &mut Verified,
    initializers: Option<&BTreeSet<Name>>,
    externs: &mut Option<fln_elab::externs::ExternTable>,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<bool, IngressError> {
    let allocation = |requested| IngressError::AllocationFailure {
        resource: IngressResource::Nodes,
        requested,
    };
    let mut pending = vec![requested.clone()];
    // Only a finished walk vouches for what it saw.
    let mut found = HashSet::new();
    let mut expressions_seen = HashSet::new();
    while let Some(label) = pending.pop() {
        charge_catalog_node(visited, limits)?;
        if verified.0.contains(&label) || found.contains(&label) {
            continue;
        }
        let (Some(expected), Some(info)) =
            (inventory().get(&label), environment.find(&label).cloned())
        else {
            return Ok(false);
        };
        found
            .try_reserve(1)
            .map_err(|_| allocation(found.len().saturating_add(1)))?;
        found.insert(label.clone());
        let Some(expected) = expected else {
            if matches!(info, ConstantInfo::Thm(_) | ConstantInfo::Axiom(_)) {
                continue;
            }
            return Ok(false);
        };
        if environment
            .decl_digest(&label)
            .is_none_or(|actual| actual.to_hex() != **expected)
            || initializers.is_some_and(|names| names.contains(&label))
        {
            return Ok(false);
        }
        // A digest does not cover attributes. An altered one on a helper says that
        // this environment runs something else there.
        check_selected_extern_attribute(environment, &label, externs, visited, limits)?;
        let mut expressions = vec![&info.constant_val().type_];
        match &info {
            ConstantInfo::Defn(value) => {
                expressions.push(&value.value);
                pending.extend(value.all.iter().cloned());
            }
            ConstantInfo::Opaque(value) => {
                expressions.push(&value.value);
                pending.extend(value.all.iter().cloned());
            }
            ConstantInfo::Induct(value) => {
                pending.extend(value.all.iter().cloned());
                pending.extend(value.ctors.iter().cloned());
            }
            ConstantInfo::Ctor(value) => pending.push(value.induct.clone()),
            ConstantInfo::Rec(value) => {
                pending.extend(value.all.iter().cloned());
                expressions.extend(value.rules.iter().map(|rule| &rule.rhs));
            }
            ConstantInfo::Thm(_) | ConstantInfo::Axiom(_) | ConstantInfo::Quot(_) => {}
        }
        while let Some(expression) = expressions.pop() {
            charge_catalog_node(visited, limits)?;
            if !expressions_seen.insert(expression.allocation_identity()) {
                continue;
            }
            match expression.node() {
                ExprNode::Const { name, .. } => pending.push(name.clone()),
                ExprNode::App { f, a } => expressions.extend([f, a]),
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => expressions.extend([binder_type, body]),
                ExprNode::LetE {
                    type_, value, body, ..
                } => expressions.extend([type_, value, body]),
                ExprNode::Proj {
                    struct_name, expr, ..
                } => {
                    pending.push(struct_name.clone());
                    expressions.push(expr);
                }
                ExprNode::MData { expr, .. } => expressions.push(expr),
                _ => {}
            }
        }
        // The addresses above are only meaningful while the declaration is alive.
        expressions_seen.clear();
    }
    verified
        .0
        .try_reserve(found.len())
        .map_err(|_| allocation(verified.0.len().saturating_add(found.len())))?;
    verified.0.extend(found);
    Ok(true)
}

/// The two-argument comparisons whose native result is a Boolean.
pub(crate) fn is_decision(method: &Name) -> bool {
    matches!(
        method.leaf_view(),
        LeafView::Str("decEq" | "decLt" | "decLe")
    )
}

#[cfg(test)]
mod tests;
#[cfg(test)]
pub(crate) use tests::{emptied, environment, registered, replace};
