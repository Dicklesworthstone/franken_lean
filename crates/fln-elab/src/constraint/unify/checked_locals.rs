//! Local-context validation for assignment obligations. A transaction may
//! retain a checked prefix, but only the successful K1 path can construct it.
//! Referenced locals always remain part of the assignment's own telescope.
use super::{Engine, UnificationError, ValidationTarget, same_terms};
use crate::lctx::{LocalContext, LocalDecl};
use fln_core::expr::MVarId;
use fln_env::environment::Environment;
use fln_kernel::verdict::Budget;
use std::sync::Arc;

pub(crate) struct CheckedLocals {
    env: Environment,
    locals: Vec<LocalDecl>,
    allow_unsafe: bool,
    kernel: Budget,
    unrestricted: bool,
}

impl std::fmt::Debug for CheckedLocals {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CheckedLocals")
            .field("len", &self.locals.len())
            .finish_non_exhaustive()
    }
}

impl Engine<'_> {
    pub(super) fn check_assignment(&mut self, id: &MVarId) -> Result<(), UnificationError> {
        let (prepared, reused) = self.prepare_assignment_check(id)?;
        self.check_prepared_value(&ValidationTarget::Assignment(id.clone()), prepared)?;
        self.remember_checked_locals(id, reused)
    }

    /// Retain only a closed prefix of a K1-checked context. An unresolved
    /// expression hole is conditional on a residual's local context. Stop
    /// before it, or before any reference outside the retained prefix.
    fn remember_checked_locals(
        &mut self,
        id: &MVarId,
        reused: usize,
    ) -> Result<(), UnificationError> {
        let locals = self
            .work
            .mvars
            .get_decl(id)
            .expect("checked assignment")
            .lctx
            .clone();
        if reused == locals.len() {
            return Ok(());
        }
        let positions = self.index_local_context(&locals)?;
        let mut prefix = Vec::with_capacity(locals.len());
        if let Some(checked) = &self.work.checked_locals {
            for local in &checked.locals[..reused] {
                self.meter.tick()?;
                prefix.push(local.clone());
            }
        }
        'next: for local in &locals.decls()[reused..] {
            let mut item = local.clone();
            for field in std::iter::once(&mut item.type_).chain(&mut item.value) {
                *field = self.instantiate(field)?;
                if field.has_expr_mvar() {
                    break 'next;
                }
                if field.has_fvar() {
                    // Caching must not trigger a second traversal of a type
                    // whose formation was already discharged on the shared DAG.
                    let Some((_, facts)) = self.fact_cache.get(&field.allocation_identity()) else {
                        break 'next;
                    };
                    // Pay for every lookup even on an open prefix. The
                    // iteration order of this set must not affect fuel.
                    let mut closed = true;
                    for id in &facts.fvars {
                        self.meter.node()?;
                        closed &= positions.get(id).is_some_and(|&i| i < item.index);
                    }
                    if !closed {
                        break 'next;
                    }
                }
            }
            prefix.push(item);
        }
        if prefix.len() == reused {
            return Ok(());
        }
        self.work.checked_locals = Some(Arc::new(CheckedLocals {
            env: self.work.env.clone(),
            locals: prefix,
            allow_unsafe: self.work.allow_unsafe,
            kernel: self.budget.kernel,
            unrestricted: self.budget.transparency
                == super::UnificationTransparency::SafeDefinitions,
        }));
        Ok(())
    }

    /// Reinstantiate in the current stores, even when the original syntax
    /// is shared. A successful universal check covers the same free universe
    /// variables, but a changed assignment must be compared again.
    pub(super) fn checked_prefix(
        &mut self,
        locals: &LocalContext,
    ) -> Result<usize, UnificationError> {
        let Some(checked) = self.work.checked_locals.clone() else {
            return Ok(0);
        };
        if checked.allow_unsafe != self.work.allow_unsafe
            || checked.kernel != self.budget.kernel
            || checked.unrestricted
                != (self.budget.transparency == super::UnificationTransparency::SafeDefinitions)
            || !checked.env.has_same_snapshot(&self.work.env)
        {
            return Ok(0);
        }
        let mut count = 0;
        for (old, current) in checked.locals.iter().zip(locals.decls()) {
            self.meter.tick()?;
            if old.id != current.id || old.is_let() != current.is_let() {
                break;
            }
            for (prior, raw) in std::iter::once((&old.type_, &current.type_))
                .chain(old.value.iter().zip(&current.value))
            {
                // Pinned allocation identity suffices only for stable fields.
                if !raw.has_expr_mvar()
                    && !raw.has_level_mvar()
                    && raw.allocation_identity() == prior.allocation_identity()
                {
                    continue;
                }
                if !same_terms(prior, &self.instantiate(raw)?, &mut self.meter)? {
                    return Ok(count);
                }
            }
            count += 1;
        }
        Ok(count)
    }
}
