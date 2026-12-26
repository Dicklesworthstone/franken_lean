//! Axiom dependencies of kernel declarations, following the pinned
//! `Lean.Util.CollectAxioms` traversal over decoded types and bodies.

use crate::{ConstantInfo, Expr, ExprNode, Name};
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::sync::Arc;

/// Which declarations of an environment are there without their bodies, and the axioms behind
/// each. A `module` file sees the theorems of its imports like that.
pub use fln_elab::original_const_kinds::OriginalConstKinds as Erased;

/// A partial walk still contains the axioms and missing references it observed.
pub struct AxiomClosure {
    pub axioms: Vec<Name>,
    pub visited: usize,
    pub unresolved: Vec<Name>,
    pub truncated: bool,
}

/// Visit each constant that a declaration mentions, reading every term once that is not in
/// `seen`. Gives false if that takes more than `left` visits.
fn mentioned<'a>(
    info: &'a ConstantInfo,
    seen: &mut HashSet<*const ExprNode>,
    left: &mut usize,
    mut mention: impl FnMut(&'a Name),
) -> bool {
    let mut terms: Vec<&'a Expr> = vec![&info.constant_val().type_];
    match info {
        ConstantInfo::Defn(v) => terms.push(&v.value),
        ConstantInfo::Thm(v) => terms.push(&v.value),
        ConstantInfo::Opaque(v) => terms.push(&v.value),
        ConstantInfo::Induct(v) => v.ctors.iter().for_each(&mut mention),
        ConstantInfo::Quot(_) => return true,
        ConstantInfo::Axiom(_) | ConstantInfo::Ctor(_) | ConstantInfo::Rec(_) => {}
    }
    while let Some(term) = terms.pop() {
        let Some(less) = left.checked_sub(1) else {
            return false;
        };
        *left = less;
        // The borrowed declarations outlive the walk. A shared subterm
        // therefore has one stable allocation across all declarations.
        if !seen.insert(std::ptr::from_ref(term.node())) {
            continue;
        }
        match term.node() {
            ExprNode::Const { name, .. } => mention(name),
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
    true
}

/// Inspect each declaration in breadth-first order. Constant identity is the
/// structural Lean name, even when two names have the same printed spelling.
/// The lookup lends immutable declarations for the duration of the walk.
///
/// `behind` answers for an axiom that stands for an erased declaration ([`Erased::axioms`]): it
/// is not an axiom itself, and depends on those that its module lists.
pub fn collect<'a>(
    root: &Name,
    lookup: impl Fn(&Name) -> Option<&'a ConstantInfo>,
    behind: impl Fn(&Name) -> Option<&'a [Name]>,
    max_constants: usize,
    max_term_visits: usize,
) -> AxiomClosure {
    let mut queued = HashSet::from([root.clone()]);
    let mut pending = VecDeque::from([root.clone()]);
    let mut seen_terms = HashSet::new();
    let mut found = HashSet::new();
    let mut left = max_term_visits;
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
        if matches!(info, ConstantInfo::Axiom(_)) {
            if let Some(behind) = behind(&name) {
                let new = behind.iter().filter(|axiom| found.insert((*axiom).clone()));
                result.axioms.extend(new.cloned());
                continue;
            }
            if found.insert(name.clone()) {
                result.axioms.push(name);
            }
        }
        let complete = mentioned(info, &mut seen_terms, &mut left, |name| {
            if queued.insert(name.clone()) {
                pending.push_back(name.clone());
            }
        });
        if !complete {
            result.truncated = true;
            break;
        }
    }
    result
}

/// What each of `roots` depends on, in the order of `Name.lt`: [`collect`] for all of them, but
/// reading every declaration once. `charge` is told of the work and may refuse to go on.
///
/// The pin's walk stops at a declaration that it is still working on and then keeps what it has
/// found by then for the rest of the cycle, so its tables lack axioms of some inductive types and
/// constructors, and of what mentions them. These lists are complete.
pub fn collect_each<'a, E>(
    roots: &[Name],
    lookup: impl Fn(&Name) -> Option<&'a ConstantInfo>,
    behind: impl Fn(&Name) -> Option<&'a [Name]>,
    mut charge: impl FnMut(usize) -> Result<(), E>,
) -> Result<Vec<Arc<[Name]>>, E> {
    // Constants are numbered as they are met; `users[n]` are those that mention number `n`.
    let mut numbers: HashMap<Name, usize> = HashMap::new();
    let mut names: Vec<Name> = Vec::new();
    let mut users: Vec<Vec<usize>> = Vec::new();
    let mut number = |name: &Name, names: &mut Vec<Name>, users: &mut Vec<Vec<usize>>| {
        *numbers.entry(name.clone()).or_insert_with(|| {
            names.push(name.clone());
            users.push(Vec::new());
            names.len() - 1
        })
    };
    let places: Vec<usize> = roots
        .iter()
        .map(|root| number(root, &mut names, &mut users))
        .collect();
    // In the order of `Name.lt`, so that every list comes out sorted.
    let mut axioms: BTreeMap<Name, Vec<usize>> = BTreeMap::new();
    let mut at = 0;
    while let Some(name) = names.get(at).cloned() {
        let info = lookup(&name);
        let listed = match info {
            Some(ConstantInfo::Axiom(_)) => behind(&name),
            _ => None,
        };
        if let Some(listed) = listed {
            for axiom in listed {
                axioms.entry(axiom.clone()).or_default().push(at);
            }
        } else if let Some(info) = info {
            if matches!(info, ConstantInfo::Axiom(_)) {
                axioms.entry(name).or_default().push(at);
            }
            // A term that another declaration shares counts for this one as well.
            let mut left = usize::MAX;
            mentioned(info, &mut HashSet::new(), &mut left, |mention| {
                let mentioned = number(mention, &mut names, &mut users);
                if users[mentioned].last() != Some(&at) {
                    users[mentioned].push(at);
                }
            });
            charge(usize::MAX - left)?;
        }
        at += 1;
    }
    // From each axiom back to everything that leads to it, also around a cycle such as that of
    // an inductive type and its constructors.
    let mut lists: Vec<Vec<Name>> = vec![Vec::new(); names.len()];
    for (axiom, mut pending) in axioms {
        while let Some(at) = pending.pop() {
            if lists[at].last() != Some(&axiom) {
                lists[at].push(axiom.clone());
                charge(users[at].len())?;
                pending.extend(&users[at]);
            }
        }
    }
    Ok(places
        .into_iter()
        .map(|at| Arc::from(lists[at].as_slice()))
        .collect())
}

#[cfg(test)]
mod tests;
