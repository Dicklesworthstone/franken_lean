//! Axiom dependencies of kernel declarations, following the pinned
//! `Lean.Util.CollectAxioms` traversal over decoded types and bodies.

use crate::{ConstantInfo, ExprNode, Name};
use std::collections::{HashSet, VecDeque};

/// A partial walk still contains the axioms and missing references it observed.
pub struct AxiomClosure {
    pub axioms: Vec<Name>,
    pub visited: usize,
    pub unresolved: Vec<Name>,
    pub truncated: bool,
}

/// Inspect each declaration in breadth-first order. Constant identity is the
/// structural Lean name, even when two names have the same printed spelling.
/// The lookup lends immutable declarations for the duration of the walk.
pub fn collect<'a>(
    root: &Name,
    lookup: impl Fn(&Name) -> Option<&'a ConstantInfo>,
    max_constants: usize,
    max_term_visits: usize,
) -> AxiomClosure {
    let mut queued = HashSet::from([root.clone()]);
    let mut pending = VecDeque::from([root.clone()]);
    let mut seen_terms = HashSet::new();
    let mut visits = 0_usize;
    let mut result = AxiomClosure {
        axioms: Vec::new(),
        visited: 0,
        unresolved: Vec::new(),
        truncated: false,
    };
    while let Some(name) = pending.pop_front() {
        if result.visited == max_constants {
            result.truncated = true;
            break;
        }
        result.visited += 1;
        let Some(info) = lookup(&name) else {
            result.unresolved.push(name);
            continue;
        };
        let mut enqueue = |name: &Name| {
            if queued.insert(name.clone()) {
                pending.push_back(name.clone());
            }
        };
        let mut terms = vec![&info.constant_val().type_];
        match info {
            ConstantInfo::Axiom(_) => result.axioms.push(name),
            ConstantInfo::Defn(v) => terms.push(&v.value),
            ConstantInfo::Thm(v) => terms.push(&v.value),
            ConstantInfo::Opaque(v) => terms.push(&v.value),
            ConstantInfo::Induct(v) => v.ctors.iter().for_each(&mut enqueue),
            ConstantInfo::Quot(_) => continue,
            ConstantInfo::Ctor(_) | ConstantInfo::Rec(_) => {}
        }
        while let Some(term) = terms.pop() {
            if visits == max_term_visits {
                result.truncated = true;
                return result;
            }
            visits += 1;
            // The borrowed declarations outlive the walk. A shared subterm
            // therefore has one stable allocation across all declarations.
            if !seen_terms.insert(std::ptr::from_ref(term.node())) {
                continue;
            }
            match term.node() {
                ExprNode::Const { name, .. } => enqueue(name),
                ExprNode::App { f, a } => terms.extend([a, f]),
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => terms.extend([body, binder_type]),
                ExprNode::LetE {
                    type_, value, body, ..
                } => terms.extend([body, value, type_]),
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => terms.push(expr),
                ExprNode::BVar { .. }
                | ExprNode::FVar { .. }
                | ExprNode::MVar { .. }
                | ExprNode::Sort { .. }
                | ExprNode::Lit { .. } => {}
            }
        }
    }
    result
}
