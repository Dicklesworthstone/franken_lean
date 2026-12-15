//! Preflight the work of the core's iterative, capture-avoiding transforms.
//!
//! A substitution visits only nodes whose cached loose-variable range crosses
//! its cutoff, and lifts a replacement only at an occurrence of the replaced
//! variable. Charging the product of both whole syntax trees charged unrelated
//! closed proofs repeatedly and made small dependent programs unexecutable.
//!
//! This envelope follows the same cutoff rules as Expr::{subst,lift}_loose.
//! Every enter/exit is charged before the core runs; replacement lifts are
//! preflighted too. Reuse completed compound templates by exact syntax and
//! binder depth in both substitution and lifting, with a fresh memo table per
//! lift matching the core. Variable occurrences and their replacement lifts
//! retain the conservative per-occurrence charge. Fuel never depends on
//! allocation identity.
use super::*;

#[derive(Clone, Copy)]
pub(super) enum Operation<'a> {
    Substitute(&'a Expr),
    SubstituteMany(&'a [Expr]),
    Lift(u32),
}

fn charge_lift(
    preparation: &mut Preparation<'_>,
    source: &Expr,
    amount: u32,
    outer_pending: usize,
) -> Result<(), IngressError> {
    let mut work = Vec::new();
    work.try_reserve(1)
        .map_err(|_| IngressError::AllocationFailure {
            resource: IngressResource::ProgramTables,
            requested: 1,
        })?;
    work.push((source, 0u32));
    let mut seen = HashSet::new();
    let max_work = preparation.limits.max_nodes.saturating_sub(outer_pending);
    while let Some((current, cutoff)) = work.pop() {
        preparation.tick()?;
        if current.loose_bvar_range() <= cutoff || amount == 0 {
            continue;
        }
        if !matches!(current.node(), ExprNode::BVar { .. }) {
            let key = (current.clone(), cutoff);
            if seen.contains(&key) {
                continue;
            }
            seen.try_reserve(1)
                .map_err(|_| IngressError::AllocationFailure {
                    resource: IngressResource::Nodes,
                    requested: seen.len().saturating_add(1),
                })?;
            seen.insert(key);
        }
        preparation.tick()?; // reconstruction/exit; memo hits are cheaper
        let mut push = |child, cut| -> Result<(), IngressError> {
            reserve(&mut work, max_work)?;
            work.push((child, cut));
            Ok(())
        };
        match current.node() {
            ExprNode::App { f, a } => {
                push(a, cutoff)?;
                push(f, cutoff)?;
            }
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                push(body, cutoff.saturating_add(1))?;
                push(binder_type, cutoff)?;
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                push(body, cutoff.saturating_add(1))?;
                push(value, cutoff)?;
                push(type_, cutoff)?;
            }
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                push(expr, cutoff)?;
            }
            ExprNode::BVar { .. }
            | ExprNode::FVar { .. }
            | ExprNode::MVar { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Const { .. }
            | ExprNode::Lit { .. } => {}
        }
    }
    Ok(())
}

pub(super) fn charge<'a>(
    preparation: &mut Preparation<'_>,
    source: &'a Expr,
    operation: Operation<'a>,
) -> Result<(), IngressError> {
    let replacements = match operation {
        Operation::Lift(amount) => return charge_lift(preparation, source, amount, 0),
        Operation::Substitute(value) => std::slice::from_ref(value),
        Operation::SubstituteMany(values) => {
            if values.is_empty() {
                preparation.tick()?;
                return Ok(());
            }
            u32::try_from(values.len()).map_err(|_| unsupported("runtime substitution scope"))?;
            values
        }
    };
    let mut work = vec![(source, 0u32)];
    let mut seen = HashSet::new();
    while let Some((current, cutoff)) = work.pop() {
        preparation.tick()?;
        // The core returns a clone without walking this subtree. This is a
        // syntactic scope test, never permission to erase runtime computation.
        if current.loose_bvar_range() <= cutoff {
            continue;
        }
        if !matches!(current.node(), ExprNode::BVar { .. }) {
            let key = (current.clone(), cutoff);
            if seen.contains(&key) {
                continue;
            }
            seen.try_reserve(1)
                .map_err(|_| IngressError::AllocationFailure {
                    resource: IngressResource::Nodes,
                    requested: seen.len().saturating_add(1),
                })?;
            seen.insert(key);
        }
        preparation.tick()?; // reconstruction/exit; memo hits are cheaper
        let mut push = |child, cut| -> Result<(), IngressError> {
            reserve(&mut work, preparation.limits.max_nodes)?;
            work.push((child, cut));
            Ok(())
        };
        match current.node() {
            ExprNode::BVar { idx } => {
                if let Some(offset) = idx.checked_sub(cutoff)
                    && let Ok(j) = usize::try_from(offset)
                    && j < replacements.len()
                {
                    let replacement = &replacements[replacements.len() - 1 - j];
                    // The core lifts this open replacement under precisely
                    // cutoff binders with its own fresh memo; it does not
                    // substitute inside it or share the substitution memo.
                    charge_lift(preparation, replacement, cutoff, work.len())?;
                }
            }
            ExprNode::App { f, a } => {
                push(a, cutoff)?;
                push(f, cutoff)?;
            }
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                push(body, cutoff.saturating_add(1))?;
                push(binder_type, cutoff)?;
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                push(body, cutoff.saturating_add(1))?;
                push(value, cutoff)?;
                push(type_, cutoff)?;
            }
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                push(expr, cutoff)?;
            }
            ExprNode::FVar { .. }
            | ExprNode::MVar { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Const { .. }
            | ExprNode::Lit { .. } => {}
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests;
