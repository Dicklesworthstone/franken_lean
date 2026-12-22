//! Specialize static arguments at their actual positions in a lambda telescope.
//!
//! Retained values are parameters, not constants to substitute or cache. Static
//! selection preserves strict let stages and never evaluates an initializer or
//! a call that computes a function.
//! The generated declarations are private compiler inputs, not logical facts.
use super::*;

mod factories;

pub(super) type InstanceKey = (Name, Vec<Level>, Vec<(usize, Expr)>);

struct RetainedBinder {
    type_name: Name,
    type_domain: Expr,
    type_info: BinderInfo,
    value_name: Name,
    value_domain: Expr,
    value_info: BinderInfo,
}

/// Type and value telescopes differ once a strict initializer occurs between
/// application stages. Keep the value-only binders in source order; the type
/// telescope must never gain a runtime let or have its de Bruijn indices lifted.
enum Retained {
    Parameter(RetainedBinder),
    StrictLet {
        name: Name,
        type_: Expr,
        value: Expr,
        non_dep: bool,
    },
}

struct PreparedArguments {
    type_: Expr,
    value: Expr,
    static_arguments: Vec<(usize, Expr)>,
    /// The same positions with the values the specialized body receives, and whether each is a
    /// type.
    static_values: Vec<(usize, Expr, bool)>,
    runtime_arguments: Vec<Expr>,
}

#[derive(Clone)]
enum PendingSpecSlot {
    Retained(usize),
    Static(Expr),
}

struct LastStaticSnapshot {
    type_: Expr,
    value: Expr,
    retained_len: usize,
    type_retained: usize,
    pending_type: Vec<PendingSpecSlot>,
    pending_value: Vec<PendingSpecSlot>,
    type_batch_start: usize,
    value_batch_start: usize,
}

fn spec_pending_is_identity(
    pending: &[PendingSpecSlot],
    target_depth: usize,
    batch_start_depth: usize,
) -> bool {
    target_depth == batch_start_depth.saturating_add(pending.len())
        && pending.iter().enumerate().all(|(index, slot)| {
            matches!(slot, PendingSpecSlot::Retained(slot_index) if *slot_index == batch_start_depth + index)
        })
}

impl Preparation<'_> {
    fn materialize_spec_pending(
        &mut self,
        pending: &[PendingSpecSlot],
        target_depth: usize,
    ) -> Result<Vec<Expr>, IngressError> {
        let mut substs = Vec::new();
        for slot in pending {
            self.tick()?;
            let expr = match slot {
                PendingSpecSlot::Retained(slot_index) => {
                    let index = target_depth
                        .checked_sub(slot_index.saturating_add(1))
                        .and_then(|value| u32::try_from(value).ok())
                        .ok_or_else(|| unsupported("runtime specialization scope"))?;
                    Expr::bvar(index).map_err(|_| unsupported("runtime specialization scope"))?
                }
                PendingSpecSlot::Static(expr) => expr.clone(),
            };
            reserve(&mut substs, self.limits.max_application_args)?;
            substs.push(expr);
        }
        Ok(substs)
    }

    fn flush_spec_pending(
        &mut self,
        expr: Expr,
        pending: &mut Vec<PendingSpecSlot>,
        target_depth: usize,
        batch_start_depth: usize,
    ) -> Result<Expr, IngressError> {
        if pending.is_empty() || spec_pending_is_identity(pending, target_depth, batch_start_depth)
        {
            pending.clear();
            return Ok(expr);
        }
        let substs = self.materialize_spec_pending(pending, target_depth)?;
        pending.clear();
        self.substitutions(&expr, &substs)
    }

    fn flush_spec_pending_under_binder(
        &mut self,
        body: Expr,
        pending: &mut Vec<PendingSpecSlot>,
        target_depth: usize,
        batch_start_depth: usize,
    ) -> Result<Expr, IngressError> {
        if pending.is_empty() || spec_pending_is_identity(pending, target_depth, batch_start_depth)
        {
            pending.clear();
            return Ok(body);
        }
        let substs = self.materialize_spec_pending(pending, target_depth)?;
        pending.clear();
        let wrapped = Expr::lam(
            Name::anonymous(),
            Expr::sort(Level::zero()),
            body,
            BinderInfo::Default,
        );
        let flushed = self.substitutions(&wrapped, &substs)?;
        let ExprNode::Lam {
            body: flushed_body, ..
        } = flushed.node()
        else {
            return Err(unsupported("runtime specialization scope"));
        };
        Ok(flushed_body.clone())
    }
    /// A runtime callback with a type parameter cannot use a single ground ABI.
    /// Classify its admitted telescope without evaluating the supplied value.
    pub(in crate::runtime) fn polymorphic_callback_type(
        &mut self,
        input: &Expr,
    ) -> Result<bool, IngressError> {
        let mut type_ = self.type_head(input)?;
        let mut depth = 0usize;
        loop {
            self.tick()?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = type_.node()
            else {
                return Ok(false);
            };
            depth = depth.saturating_add(1);
            self.producer_depth(depth)?;
            if self.type_parameter(binder_type)? {
                return Ok(true);
            }
            type_ = self.type_head(body)?;
        }
    }

    fn specialize_arguments(
        &mut self,
        initial_type: Expr,
        initial_value: Expr,
        args: &[Expr],
    ) -> Result<PreparedArguments, IngressError> {
        if args.len() > self.limits.max_application_args {
            return Err(IngressError::ResourceLimit {
                resource: IngressResource::ApplicationArguments,
                limit: self.limits.max_application_args,
                observed: args.len(),
            });
        }
        let mut type_ = initial_type.clone();
        let mut value = initial_value.clone();
        let mut retained = Vec::new();
        let mut type_retained = 0usize;
        let mut pending_type = Vec::new();
        let mut pending_value = Vec::new();
        let mut type_batch_start = 0usize;
        let mut value_batch_start = 0usize;
        let mut type_base_closed = !type_.has_loose_bvars();
        let mut value_base_closed = !value.has_loose_bvars();
        let mut static_arguments = Vec::new();
        let mut static_values = Vec::new();
        let mut last_static = None;
        for (index, argument) in args.iter().enumerate() {
            self.tick()?;
            if !matches!(type_.node(), ExprNode::ForallE { .. }) {
                if !pending_type.is_empty() {
                    type_ = self.flush_spec_pending(
                        type_,
                        &mut pending_type,
                        type_retained,
                        type_batch_start,
                    )?;
                    type_batch_start = type_retained;
                    type_base_closed = !type_.has_loose_bvars();
                }
                type_ = self.type_head(&type_)?;
            }
            let ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } = type_.node()
            else {
                break;
            };
            // Recover literal callback stages without executing, substituting,
            // duplicating, or dropping their strict initializers. Closed static
            // arguments can be substituted under these value-only binders;
            // ordinary runtime arguments stay outside the specialization key.
            if !matches!(value.node(), ExprNode::Lam { .. }) {
                if !pending_value.is_empty() {
                    value = self.flush_spec_pending(
                        value,
                        &mut pending_value,
                        retained.len(),
                        value_batch_start,
                    )?;
                    value_batch_start = retained.len();
                    value_base_closed = !value.has_loose_bvars();
                }
                loop {
                    value = self.static_head(&value)?;
                    let ExprNode::LetE {
                        decl_name,
                        type_,
                        value: initializer,
                        body,
                        non_dep,
                    } = value.node()
                    else {
                        break;
                    };
                    self.tick()?;
                    // `let callback := initializer; callback` is the initializer
                    // itself, including all of its strict work. Removing only the
                    // administrative return slot exposes a literal polymorphic
                    // callback without substituting or evaluating its initializer.
                    // Its expression already lives outside the removed let scope.
                    let mut returned = body;
                    while let ExprNode::MData { expr, .. } = returned.node() {
                        self.tick()?;
                        returned = expr;
                    }
                    if matches!(returned.node(), ExprNode::BVar { idx: 0 }) {
                        value = initializer.clone();
                        continue;
                    }
                    reserve(&mut retained, self.limits.max_context_depth)?;
                    retained.push(Retained::StrictLet {
                        name: decl_name.clone(),
                        type_: type_.clone(),
                        value: initializer.clone(),
                        non_dep: *non_dep,
                    });
                    value = body.clone();
                    value_batch_start = retained.len();
                    value_base_closed = !value.has_loose_bvars();
                }
            }
            // A computed function result still is not a syntactic telescope.
            // Speculatively collected lets are discarded unless a later static
            // argument is selected, leaving the original body unchanged.
            let ExprNode::Lam {
                binder_name: value_name,
                binder_type: value_domain,
                body: value_body,
                binder_info: value_info,
            } = value.node()
            else {
                break;
            };
            let binder_type = if pending_type.is_empty()
                || !binder_type.has_loose_bvars()
                || spec_pending_is_identity(&pending_type, type_retained, type_batch_start)
            {
                binder_type.clone()
            } else {
                let substs = self.materialize_spec_pending(&pending_type, type_retained)?;
                self.substitutions(binder_type, &substs)?
            };
            // A dictionary or callback indexed by an earlier retained value
            // is not a global specialization, even for a literal argument.
            // A type-valued motive can mention that value only in domains
            // which disappear under the checked representation erasure (for
            // example `fuel -> x < fuel -> Type`). Its represented domain must
            // be completely closed before a concrete motive may cross those
            // retained binders. Runtime arguments keep their original slots.
            let proposition = self.erased_proposition_argument(&binder_type)?;
            let is_proposition = proposition.is_some();
            let type_argument = !is_proposition && self.type_parameter(&binder_type)?;
            let runtime_type = if type_argument {
                Some(if closed(argument) {
                    argument.clone()
                } else {
                    self.erase_type_argument(argument, &[])?
                })
            } else {
                None
            };
            let independent_domain = !binder_type.has_loose_bvars()
                || (runtime_type.as_ref().is_some_and(closed)
                    && closed(&self.erase_runtime_type(&binder_type)?));
            let selected = if is_proposition {
                proposition
            } else if !independent_domain {
                None
            } else if let Some(type_) = runtime_type {
                closed(&type_).then_some(type_)
            } else if closed(argument)
                && (*binder_info == BinderInfo::InstImplicit
                    || self.polymorphic_callback_type(&binder_type)?)
            {
                // Explicit polymorphic callbacks need the same private static
                // substitution as dictionaries. Only an independently closed,
                // inert value may enter a global body; computed producers and
                // captured runtime locals keep their original strict slots.
                self.instance_factory_value(argument)?
            } else {
                None
            };
            if let Some(selected) = selected {
                reserve(&mut pending_type, self.limits.max_application_args)?;
                pending_type.push(PendingSpecSlot::Static(selected.clone()));
                reserve(&mut pending_value, self.limits.max_application_args)?;
                pending_value.push(PendingSpecSlot::Static(selected.clone()));
                reserve(&mut static_arguments, self.limits.max_application_args)?;
                // Hidden-type arguments use their verified closed form, never
                // context-relative receiver indices in a global key. Ordinary
                // dictionaries and callbacks retain their original cache identity.
                reserve(&mut static_values, self.limits.max_application_args)?;
                static_values.push((index, selected.clone(), type_argument));
                static_arguments.push((
                    index,
                    if is_proposition || type_argument {
                        selected
                    } else {
                        argument.clone()
                    },
                ));
                type_ = body.clone();
                value = value_body.clone();
                // Trailing runtime arguments must not change the cached body.
                // Remember the exact boundary after the last erased argument;
                // a partial and a saturated use then share one specialization.
                last_static = Some(LastStaticSnapshot {
                    type_: type_.clone(),
                    value: value.clone(),
                    retained_len: retained.len(),
                    type_retained,
                    pending_type: pending_type.clone(),
                    pending_value: pending_value.clone(),
                    type_batch_start,
                    value_batch_start,
                });
            } else {
                let value_domain = if pending_value.is_empty()
                    || !value_domain.has_loose_bvars()
                    || spec_pending_is_identity(&pending_value, retained.len(), value_batch_start)
                {
                    value_domain.clone()
                } else {
                    let substs = self.materialize_spec_pending(&pending_value, retained.len())?;
                    self.substitutions(value_domain, &substs)?
                };
                let next_type = if type_base_closed {
                    body.clone()
                } else {
                    self.flush_spec_pending_under_binder(
                        body.clone(),
                        &mut pending_type,
                        type_retained,
                        type_batch_start,
                    )?
                };
                let next_value = if value_base_closed {
                    value_body.clone()
                } else {
                    self.flush_spec_pending_under_binder(
                        value_body.clone(),
                        &mut pending_value,
                        retained.len(),
                        value_batch_start,
                    )?
                };
                let type_slot = type_retained;
                let value_slot = retained.len();
                reserve(&mut retained, self.limits.max_context_depth)?;
                retained.push(Retained::Parameter(RetainedBinder {
                    type_name: binder_name.clone(),
                    type_domain: binder_type,
                    type_info: *binder_info,
                    value_name: value_name.clone(),
                    value_domain,
                    value_info: *value_info,
                }));
                type_retained = type_retained.saturating_add(1);
                if type_base_closed {
                    reserve(&mut pending_type, self.limits.max_application_args)?;
                    pending_type.push(PendingSpecSlot::Retained(type_slot));
                } else {
                    type_batch_start = type_retained;
                    type_base_closed = !next_type.has_loose_bvars();
                }
                if value_base_closed {
                    reserve(&mut pending_value, self.limits.max_application_args)?;
                    pending_value.push(PendingSpecSlot::Retained(value_slot));
                } else {
                    value_batch_start = retained.len();
                    value_base_closed = !next_value.has_loose_bvars();
                }
                type_ = next_type;
                value = next_value;
            }
        }
        let (type_, value) = if let Some(mut snapshot) = last_static {
            retained.truncate(snapshot.retained_len);
            let mut type_ = self.flush_spec_pending(
                snapshot.type_,
                &mut snapshot.pending_type,
                snapshot.type_retained,
                snapshot.type_batch_start,
            )?;
            let mut value = self.flush_spec_pending(
                snapshot.value,
                &mut snapshot.pending_value,
                snapshot.retained_len,
                snapshot.value_batch_start,
            )?;
            for binder in retained.into_iter().rev() {
                self.tick()?;
                match binder {
                    Retained::Parameter(binder) => {
                        type_ = Expr::forall_e(
                            binder.type_name,
                            binder.type_domain,
                            type_,
                            binder.type_info,
                        );
                        value = Expr::lam(
                            binder.value_name,
                            binder.value_domain,
                            value,
                            binder.value_info,
                        );
                    }
                    Retained::StrictLet {
                        name,
                        type_,
                        value: initializer,
                        non_dep,
                    } => {
                        value = Expr::let_e(name, type_, initializer, value, non_dep);
                    }
                }
            }
            (type_, value)
        } else {
            (initial_type, initial_value)
        };
        let mut runtime_arguments = Vec::new();
        let mut selected = static_arguments.iter().peekable();
        for (index, argument) in args.iter().enumerate() {
            self.tick()?;
            if selected
                .peek()
                .is_some_and(|(position, _)| *position == index)
            {
                selected.next();
            } else {
                reserve(&mut runtime_arguments, self.limits.max_application_args)?;
                runtime_arguments.push(argument.clone());
            }
        }
        Ok(PreparedArguments {
            type_,
            value,
            static_arguments,
            static_values,
            runtime_arguments,
        })
    }

    /// Specialize closed types, dictionaries and polymorphic callbacks at
    /// their actual positions. Static positions and original inert callback
    /// syntax identify the cache; retained runtime values never enter its key.
    pub(in crate::runtime) fn specialize_call(
        &mut self,
        head: &Expr,
        args: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        if let Some(replacement) = self.implemented_by_call(head, args)? {
            return Ok(Some(replacement));
        }
        if let Some(fold) = self.imported_nat_recursion(head, args)? {
            return Ok(Some(fold));
        }
        if let Some(fold) = self.imported_list_recursion(head, args)? {
            return Ok(Some(fold));
        }
        let ExprNode::Const {
            name: original,
            levels,
        } = head.node()
        else {
            return Ok(None);
        };
        let Some(mut definition) = self.executable_definition(original)? else {
            return Ok(None);
        };
        if definition.base.level_params.len() != levels.len()
            || levels.iter().any(|l| l.has_mvar() || l.has_param())
        {
            return Ok(None);
        }
        let type_ = self.universe_instance(
            &definition.base.type_,
            &definition.base.level_params,
            levels,
        )?;
        let value =
            self.universe_instance(&definition.value, &definition.base.level_params, levels)?;
        let canonical = if args.first().is_some_and(closed)
            && self.phantom_first_type_parameter(&definition, levels, &type_, &value)?
        {
            let mut canonical = Vec::new();
            for (index, argument) in args.iter().enumerate() {
                self.tick()?;
                reserve(&mut canonical, self.limits.max_application_args)?;
                canonical.push(if index == 0 {
                    Expr::const_(name("Nat"), vec![])
                } else {
                    argument.clone()
                });
            }
            Some(canonical)
        } else {
            None
        };
        // Use the same representative in the body, telescope and cache key.
        // Runtime arguments retain their exact original values and positions.
        let prepared =
            self.specialize_arguments(type_, value, canonical.as_deref().unwrap_or(args))?;
        // An earlier universe or dictionary specialization can still contain
        // an open motive, exposed later by a checked local type binding. Allow
        // another specialization only when a new static argument is removed.
        // Canonical definitions have no universes left, so this gate also
        // prevents a private entry from repeatedly specializing an unchanged
        // telescope. Each such step strictly removes a supplied binder.
        if prepared.static_arguments.is_empty() && levels.is_empty() {
            return Ok(None);
        }
        let key = (
            definition.base.name.clone(),
            levels.clone(),
            prepared.static_arguments,
        );
        let known = match self.specializations.instances.get(&key) {
            Some(name) => Some(name),
            None => self.specializations.spellings.get(&key),
        };
        if let Some(name) = known {
            return Ok(Some(application(
                Expr::const_(name.clone(), vec![]),
                prepared.runtime_arguments,
            )));
        }
        // A recursive call spells its caller's arguments as the prepared body does: `Monad.mk ..`
        // for `Id.instMonad`, with `Id σ` reduced to `σ` in its types. That call is to the same
        // specialization. Compare in that form, so a body never asks for another copy of itself.
        let mut values = Vec::new();
        for (position, value, is_type) in prepared.static_values {
            reserve(&mut values, self.limits.max_application_args)?;
            values.push((
                position,
                if is_type {
                    self.normalize_type(&value)?
                } else {
                    self.erase_proofs(&value, None)?
                },
            ));
        }
        let value_key = (key.0.clone(), key.1.clone(), values);
        self.specializations.spellings.try_reserve(1).map_err(|_| {
            IngressError::AllocationFailure {
                resource: IngressResource::ProgramTables,
                requested: self.specializations.spellings.len().saturating_add(1),
            }
        })?;
        let known = self.specializations.spellings.get(&value_key).cloned();
        let name = if let Some(name) = known {
            self.specializations.spellings.insert(key, name.clone());
            name
        } else {
            let count = self.specializations.definitions.len();
            if count >= self.limits.fir.max_functions {
                return Err(IngressError::ResourceLimit {
                    resource: IngressResource::ProgramTables,
                    limit: self.limits.fir.max_functions,
                    observed: count.saturating_add(1),
                });
            }
            let serial =
                u64::try_from(count).map_err(|_| unsupported("specialization identity"))?;
            let name = Name::num(
                Name::from_components(["_fln_runtime_specialization"]),
                serial,
            );
            if self.environment.contains(&name) {
                return Err(unsupported("runtime specialization name collision"));
            }
            definition.base.name = name.clone();
            definition.base.level_params.clear();
            definition.base.type_ = prepared.type_;
            definition.value = prepared.value;
            definition.all.clear();
            self.specializations.instances.try_reserve(1).map_err(|_| {
                IngressError::AllocationFailure {
                    resource: IngressResource::ProgramTables,
                    requested: count.saturating_add(1),
                }
            })?;
            self.specializations
                .spellings
                .insert(value_key, name.clone());
            self.specializations.instances.insert(key, name.clone());
            self.specializations
                .definitions
                .insert(name.clone(), definition);
            name
        };
        Ok(Some(application(
            Expr::const_(name, vec![]),
            prepared.runtime_arguments,
        )))
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod aliases;
