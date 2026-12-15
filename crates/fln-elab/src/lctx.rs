//! Local context (`LocalContext`) and local declaration (`LocalDecl`) models
//! for Athanor (plan §10.1).
//!
//! Tracks free variables, binder names, types, optional let-values, binder info,
//! and declaration order.

use fln_core::expr::{BinderInfo, Expr, FVarId};
use fln_core::name::Name;
use std::collections::HashMap;
use std::sync::Arc;

/// A local declaration in a local context (Lean.LocalDecl).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LocalDecl {
    pub id: FVarId,
    pub user_name: Name,
    pub type_: Expr,
    pub value: Option<Expr>,
    pub binder_info: BinderInfo,
    pub index: usize,
}

impl LocalDecl {
    pub fn is_let(&self) -> bool {
        self.value.is_some()
    }

    pub fn is_param(&self) -> bool {
        self.value.is_none()
    }
}

/// A local context representing in-scope free variables (Lean.LocalContext).
#[derive(Clone, Default)]
pub struct LocalContext {
    data: Arc<ContextData>,
}

#[derive(Clone, Default)]
struct ContextData {
    decls: Vec<LocalDecl>,
    // Preserve first-match lookup even for a malformed duplicate. The
    // length mismatch exposes duplicates until the offending suffix is popped.
    positions: HashMap<FVarId, usize>,
}

impl std::fmt::Debug for LocalContext {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("LocalContext")
            .field("decls", &self.data.decls)
            .finish()
    }
}

impl PartialEq for LocalContext {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.data, &other.data) || self.decls() == other.decls()
    }
}

impl Eq for LocalContext {}

impl LocalContext {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn is_empty(&self) -> bool {
        self.data.decls.is_empty()
    }

    pub fn len(&self) -> usize {
        self.data.decls.len()
    }

    pub fn decls(&self) -> &[LocalDecl] {
        &self.data.decls
    }

    /// Every insertion sets the index from the current length and no public
    /// operation mutates a declaration. Uniqueness is the remaining condition.
    pub(crate) fn unique_positions(&self) -> Option<&HashMap<FVarId, usize>> {
        (self.data.positions.len() == self.len()).then_some(&self.data.positions)
    }

    pub fn find(&self, fvar: &FVarId) -> Option<&LocalDecl> {
        self.data.positions.get(fvar).map(|&i| &self.data.decls[i])
    }

    /// Finish naming a header local without changing its identity or older snapshots.
    pub(crate) fn set_user_name(&mut self, fvar: &FVarId, name: Name) -> Option<()> {
        let index = *self.data.positions.get(fvar)?;
        Arc::make_mut(&mut self.data).decls[index].user_name = name;
        Some(())
    }

    pub fn find_by_user_name(&self, name: &Name) -> Option<&LocalDecl> {
        self.decls()
            .iter()
            .rev()
            .find(|decl| &decl.user_name == name)
    }

    pub fn contains(&self, fvar: &FVarId) -> bool {
        self.data.positions.contains_key(fvar)
    }

    fn push(&mut self, local: LocalDecl) -> &LocalDecl {
        let data = Arc::make_mut(&mut self.data);
        let index = data.decls.len();
        data.positions.entry(local.id.clone()).or_insert(index);
        data.decls.push(local);
        &data.decls[index]
    }

    /// Add a parameter declaration (non-let binder).
    pub fn add_param(
        &mut self,
        id: FVarId,
        user_name: Name,
        type_: Expr,
        binder_info: BinderInfo,
    ) -> &LocalDecl {
        self.push(LocalDecl {
            id,
            user_name,
            type_,
            value: None,
            binder_info,
            index: self.len(),
        })
    }

    /// Add a let-bound local declaration.
    pub fn add_let(&mut self, id: FVarId, user_name: Name, type_: Expr, value: Expr) -> &LocalDecl {
        self.push(LocalDecl {
            id,
            user_name,
            type_,
            value: Some(value),
            binder_info: BinderInfo::Default,
            index: self.len(),
        })
    }

    /// Pop declarations added past `checkpoint` length.
    pub fn truncate(&mut self, checkpoint: usize) {
        if checkpoint >= self.len() {
            return;
        }
        let data = Arc::make_mut(&mut self.data);
        for removed in data.decls.drain(checkpoint..) {
            if data.positions.get(&removed.id) == Some(&removed.index) {
                data.positions.remove(&removed.id);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::level::Level;

    #[test]
    fn snapshot_lookup_and_duplicate_detection_survive_truncation() {
        let x = FVarId(Name::from_components(["x"]));
        let y = FVarId(Name::from_components(["y"]));
        let label = Name::from_components(["same"]);
        let ty = Expr::sort(Level::one());
        let mut ctx = LocalContext::new();
        ctx.add_param(x.clone(), label.clone(), ty.clone(), BinderInfo::Implicit);
        let saved = ctx.clone();
        ctx.add_let(y.clone(), label.clone(), ty.clone(), Expr::fvar(x.clone()));
        assert_eq!(ctx.unique_positions().unwrap()[&y], 1);
        assert_eq!(ctx.find_by_user_name(&label).unwrap().id, y);
        assert!(!saved.contains(&y));

        ctx.add_param(x.clone(), label.clone(), ty.clone(), BinderInfo::Default);
        let invalid = ctx.clone();
        assert!(ctx.unique_positions().is_none());
        assert_eq!(ctx.find(&x).unwrap().index, 0);
        ctx.truncate(2);
        assert_eq!(ctx.unique_positions().unwrap()[&x], 0);
        ctx.truncate(1);
        assert_eq!(ctx, saved);
        assert!(!ctx.contains(&y));
        assert!(invalid.unique_positions().is_none());
        ctx.truncate(0);
        ctx.add_param(y.clone(), label, ty, BinderInfo::Default);
        assert_eq!(ctx.unique_positions().unwrap()[&y], 0);
        assert!(!ctx.contains(&x));
    }
}
