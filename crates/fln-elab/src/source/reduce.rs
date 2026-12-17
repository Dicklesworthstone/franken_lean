//! Metered source weak-head reduction, with heap continuations for eliminators.
//!
//! This is an elaboration aid, not a checker. Constructor reduction uses only
//! admitted recursor rules. Stuck majors are rebuilt once and unwound, never
//! resubmitted in an unproductive loop. Neither reduction nor transparency can
//! publish a declaration or eliminate an original source typing obligation.
mod imported_smart;
mod matcher;
mod meta;
pub(in crate::source) use meta::ReduceConfig;
#[cfg(test)]
mod demand_tests;
#[cfg(test)]
mod projection_tests;
mod quotient;
#[cfg(test)]
mod selected_k_tests;
mod structure_eta;

use super::*;
use fln_env::constants::{ConstantInfo, DefinitionVal, RecursorVal};

/// The pin's `Simp.mkMetaConfig`: simplification uses the same reduction rules for
/// normalization and definitional equality. This does not change kernel reduction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::source) struct SimpReductionConfig {
    pub(in crate::source) beta: bool,
    pub(in crate::source) iota: bool,
    pub(in crate::source) zeta: bool,
    pub(in crate::source) zeta_have: bool,
    pub(in crate::source) zeta_unused: bool,
    pub(in crate::source) zeta_delta: bool,
    pub(in crate::source) proj: bool,
}

impl Default for SimpReductionConfig {
    fn default() -> Self {
        Self {
            beta: true,
            iota: true,
            zeta: true,
            zeta_have: true,
            zeta_unused: true,
            zeta_delta: false,
            proj: true,
        }
    }
}

impl SimpReductionConfig {
    pub(in crate::source) fn configure(self, budget: &mut UnificationBudget) {
        budget.beta = self.beta;
        budget.iota = self.iota;
        budget.zeta = self.zeta;
        budget.zeta_have = self.zeta_have;
        budget.zeta_unused = self.zeta_unused;
        budget.zeta_delta = self.zeta_delta;
        budget.proj = self.proj;
    }
}

enum Continuation {
    Quotient {
        head: Expr,
        arguments: Vec<Expr>,
        major: usize,
    },
    Projection {
        structure: Name,
        index: u64,
        receiver: Expr,
        arguments: Vec<Expr>,
    },
    ClassProjection {
        head: Expr,
        arguments: Vec<Expr>,
        projection: crate::records::projection::ClassProjection,
        demand_transparency: UnificationTransparency,
    },
    Recursor {
        head: Expr,
        recursor: RecursorVal,
        arguments: Vec<Expr>,
    },
}

/// A demanded major uses full WHNF at the ambient transparency even when the
/// enclosing expression is reduced by `whnfCore`. Restore the caller's policy
/// before reducing the selected branch; failed probes preserve the original
/// expression, including any sharing it had before the demand.
struct DemandFrame {
    continuation: Continuation,
    transparency: UnificationTransparency,
    changed: bool,
}

/// Ordinary WHNF keeps its syntactic K gate. Explicitly selected unfolding
/// may check closed endpoint equations to traverse dependent branch transports.
#[derive(Clone, Copy)]
enum KEndpointCheck {
    Syntactic,
    Kernel,
}

/// [`Context::smart_unfolding`]'s verdict on one delta step.
enum SmartUnfolding {
    /// Not a source structural definition: ordinary delta.
    Plain,
    /// A match did not reach an alternative, or the application is partial: nothing unfolds.
    Folded,
    /// The alternative reached, standing for the application to the first `consumed` arguments.
    Alternative { value: Expr, consumed: usize },
}

fn recursor_prefix(recursor: &RecursorVal) -> Result<usize, NatDefinitionElabError> {
    (recursor.num_params as usize)
        .checked_add(recursor.num_motives as usize)
        .and_then(|n| n.checked_add(recursor.num_minors as usize))
        .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))
}

fn recursor_major(recursor: &RecursorVal) -> Result<usize, NatDefinitionElabError> {
    recursor_prefix(recursor)?
        .checked_add(recursor.num_indices as usize)
        .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))
}

#[derive(Clone, Copy)]
enum SelectedUnfolding {
    Explicit,
    Simp { unfold_partial: bool },
    Coercion,
}

impl Context {
    /// `withSimpMetaConfig` is local to reduction queries. Rule elaboration and
    /// generated proof checking retain their ordinary reduction behavior.
    pub(in crate::source) fn with_simp_reduction_config<T>(
        &mut self,
        run: impl FnOnce(&mut Self) -> Result<T, NatDefinitionElabError>,
    ) -> Result<T, NatDefinitionElabError> {
        let Some(config) = self.simp_reductions else {
            return run(self);
        };
        let previous = self.simp_active_reductions.replace(config);
        let result = run(self);
        self.simp_active_reductions = previous;
        result
    }

    pub(super) fn reduce_source_head(
        &mut self,
        expr: &Expr,
        transparency: UnificationTransparency,
        zeta_delta: bool,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.reduce_source_head_with_demand(expr, transparency, transparency, zeta_delta)
    }

    /// `whnfCore` does not delta-reduce the head, but recursor/quotient majors
    /// and projection receivers still use `whnf` at the ambient transparency
    /// (`Lean/Meta/WHNF.lean`). Keep those policies distinct for `simp only`.
    pub(super) fn reduce_source_core(
        &mut self,
        expr: &Expr,
        transparency: UnificationTransparency,
        zeta_delta: bool,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.reduce_source_head_with_demand(
            expr,
            UnificationTransparency::None,
            transparency,
            zeta_delta,
        )
    }

    fn reduce_source_head_with_demand(
        &mut self,
        expr: &Expr,
        transparency: UnificationTransparency,
        demand_transparency: UnificationTransparency,
        zeta_delta: bool,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.reduce_source_head_with_depth(expr, transparency, demand_transparency, zeta_delta, 0)
    }

    pub(super) fn reduce_source_head_with_depth(
        &mut self,
        expr: &Expr,
        mut transparency: UnificationTransparency,
        mut demand_transparency: UnificationTransparency,
        zeta_delta: bool,
        structure_eta_depth: u8,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut head = self.instantiate(expr)?;
        let reductions = self.simp_active_reductions.unwrap_or_default();
        let zeta_delta = self
            .simp_active_reductions
            .map_or(zeta_delta, |config| config.zeta_delta);
        let original = head.clone();
        let mut changed = false;
        let mut arguments = Vec::new();
        // A reduction exposing a lambda may consume the application's existing
        // arguments even with `beta := false` (the pin's `whnfCore`). Newly
        // encountered lambda-headed applications still obey the beta switch.
        let mut exposed_arguments = 0;
        let mut continuations = Vec::new();
        'reduce: loop {
            loop {
                self.tick()?;
                match head.node() {
                    ExprNode::Proj {
                        struct_name,
                        idx,
                        expr,
                    } if reductions.proj => {
                        continuations.push(DemandFrame {
                            continuation: Continuation::Projection {
                                structure: struct_name.clone(),
                                index: *idx,
                                receiver: expr.clone(),
                                arguments: std::mem::take(&mut arguments),
                            },
                            transparency,
                            changed,
                        });
                        transparency = demand_transparency;
                        head = expr.clone();
                        exposed_arguments = 0;
                    }
                    ExprNode::MData { expr, .. } => {
                        changed = true;
                        head = expr.clone();
                        exposed_arguments = arguments.len();
                    }
                    ExprNode::App { f, a } => {
                        arguments.push(a.clone());
                        head = f.clone();
                    }
                    ExprNode::LetE {
                        decl_name,
                        body,
                        value,
                        non_dep,
                        ..
                    } if reductions.zeta && (!non_dep || reductions.zeta_have)
                        || reductions.zeta_unused && !body.has_loose_bvars()
                        // Source ascriptions are checking scaffolding. Lean
                        // erases the annotation, so -zeta must not retain it.
                        || decl_name.is_anonymous()
                            && !non_dep
                            && matches!(body.node(), ExprNode::BVar { idx: 0 }) =>
                    {
                        let ascription = decl_name.is_anonymous()
                            && !non_dep
                            && matches!(body.node(), ExprNode::BVar { idx: 0 });
                        changed = true;
                        head = self.substitute(body, value)?;
                        // Erasing source scaffolding must not turn a direct
                        // lambda application into a beta-exempt let reduction.
                        if !ascription {
                            exposed_arguments = arguments.len();
                        }
                    }
                    ExprNode::Lam { body, .. }
                        if !arguments.is_empty()
                            && (reductions.beta || arguments.len() <= exposed_arguments) =>
                    {
                        changed = true;
                        let value = arguments.pop().expect("guarded application");
                        head = self.substitute(body, &value)?;
                        exposed_arguments = exposed_arguments.min(arguments.len());
                    }
                    ExprNode::FVar { id } if zeta_delta => {
                        let value = self.txn.lctx.find(id).and_then(|local| local.value.clone());
                        match value {
                            Some(value) => {
                                changed = true;
                                head = value;
                                exposed_arguments = arguments.len();
                            }
                            None => break,
                        }
                    }
                    ExprNode::Const { name, levels } => match self.txn.env.find(name).cloned() {
                        Some(ConstantInfo::Defn(definition)) => {
                            if (crate::source::matcher::journal::matcher_shaped(name)
                                || self.matcher_unfold)
                                && !arguments.is_empty()
                            {
                                match self.try_reduce_matcher_const(
                                    &definition,
                                    levels,
                                    &arguments,
                                    reductions.iota,
                                    demand_transparency,
                                    zeta_delta,
                                )? {
                                    matcher::MatcherHeadStep::Reduced(reduced) => {
                                        changed = true;
                                        arguments.clear();
                                        exposed_arguments = 0;
                                        head = reduced;
                                        continue;
                                    }
                                    matcher::MatcherHeadStep::Stuck => break,
                                    matcher::MatcherHeadStep::NotHandled => {}
                                }
                            }
                            // `whnfCore` unfolds applied auxiliary recursors even
                            // when ordinary delta is disabled. Their admitted
                            // journal, not a casesOn/brecOn suffix, selects them.
                            let auxiliary = !arguments.is_empty()
                                && ((reductions.iota && self.is_auxiliary_recursor(name)?)
                                    || self.unfolds_at_matcher(name));
                            if definition.safety != DefinitionSafety::Safe {
                                break;
                            }
                            if !auxiliary
                                && !transparency
                                    .can_unfold(&self.txn.env, name, definition.hints)
                                    .map_err(|error| {
                                        failure(SourceInferenceError::Unification(Box::new(
                                            UnificationError::Reducibility(error),
                                        )))
                                    })?
                            {
                                // Class fields stay semireducible in the pin,
                                // but `unfoldProjInst?` can project a dictionary
                                // whose constructor is exposed at instances
                                // transparency. Do not unfold a named ordinary
                                // definition supplying that dictionary.
                                if !reductions.proj
                                    || !transparency.projects_instances()
                                    || definition.base.level_params.len() != levels.len()
                                {
                                    break;
                                }
                                let env = self.txn.env.clone();
                                let Some(projection) =
                                    crate::records::projection::class_projection(
                                        &env,
                                        &definition,
                                        || self.tick(),
                                    )?
                                else {
                                    break;
                                };
                                if arguments.len() <= projection.parameters
                                    || crate::reducibility::table(&self.txn.env)
                                        .map_err(|error| {
                                            failure(SourceInferenceError::Unification(Box::new(
                                                UnificationError::Reducibility(error),
                                            )))
                                        })?
                                        .status(name)
                                        == crate::reducibility::Reducibility::Irreducible
                                    || !self.instance_registry()?.is_class(&projection.structure)
                                {
                                    break;
                                }
                                let receiver =
                                    arguments[arguments.len() - projection.parameters - 1].clone();
                                continuations.push(DemandFrame {
                                    continuation: Continuation::ClassProjection {
                                        head,
                                        arguments: std::mem::take(&mut arguments),
                                        projection,
                                        demand_transparency,
                                    },
                                    transparency,
                                    changed,
                                });
                                // unfoldProjInst? forces .instances even inside .implicit.
                                demand_transparency = UnificationTransparency::Instances;
                                transparency = demand_transparency;
                                head = receiver;
                                exposed_arguments = 0;
                                continue;
                            }
                            if definition.base.level_params.len() != levels.len() {
                                return Err(failure(SourceInferenceError::Scope));
                            }
                            let unfolding = match self.smart_unfolding(
                                &definition,
                                levels,
                                &arguments,
                                transparency,
                                zeta_delta,
                                KEndpointCheck::Syntactic,
                            )? {
                                SmartUnfolding::Plain => self.imported_smart_unfolding_whnf(
                                    &definition,
                                    levels,
                                    &arguments,
                                    transparency,
                                    zeta_delta,
                                )?,
                                other => other,
                            };
                            match unfolding {
                                SmartUnfolding::Plain => {}
                                SmartUnfolding::Folded => break,
                                SmartUnfolding::Alternative { value, consumed } => {
                                    changed = true;
                                    arguments.truncate(arguments.len() - consumed);
                                    head = value;
                                    exposed_arguments = arguments.len();
                                    continue;
                                }
                            }
                            changed = true;
                            head = self.instantiate_params(
                                &definition.value,
                                &definition.base.level_params,
                                levels,
                            )?;
                            exposed_arguments = arguments.len();
                        }
                        Some(ConstantInfo::Quot(_)) if reductions.iota => {
                            let Some(major) = self.source_quotient_major(&head, arguments.len())?
                            else {
                                break;
                            };
                            let value = arguments[arguments.len() - major - 1].clone();
                            continuations.push(DemandFrame {
                                continuation: Continuation::Quotient {
                                    head,
                                    arguments: std::mem::take(&mut arguments),
                                    major,
                                },
                                transparency,
                                changed,
                            });
                            transparency = demand_transparency;
                            head = value;
                            exposed_arguments = 0;
                        }
                        Some(ConstantInfo::Rec(recursor)) if reductions.iota => {
                            let major = recursor_major(&recursor)?;
                            let Some(ConstantInfo::Induct(owner)) = recursor
                                .all
                                .first()
                                .and_then(|name| self.txn.env.find(name))
                            else {
                                break;
                            };
                            if recursor.is_unsafe
                                || recursor.all.is_empty()
                                || Some(recursor.num_motives as usize)
                                    != recursor.all.len().checked_add(owner.num_nested as usize)
                                || levels.len() != recursor.base.level_params.len()
                                || major >= arguments.len()
                            {
                                break;
                            }
                            let major_value = arguments[arguments.len() - major - 1].clone();
                            continuations.push(DemandFrame {
                                continuation: Continuation::Recursor {
                                    head,
                                    recursor,
                                    arguments: std::mem::take(&mut arguments),
                                },
                                transparency,
                                changed,
                            });
                            transparency = demand_transparency;
                            head = major_value;
                            exposed_arguments = 0;
                        }
                        _ => break,
                    },
                    _ => break,
                }
            }
            while let Some(DemandFrame {
                continuation,
                transparency: caller_transparency,
                changed: caller_changed,
            }) = continuations.pop()
            {
                self.tick()?;
                transparency = caller_transparency;
                changed = caller_changed;
                match continuation {
                    Continuation::Quotient {
                        head: eliminator,
                        arguments: mut outer,
                        major,
                    } => {
                        if let Some(reduced) =
                            self.source_quotient_step(&eliminator, &outer, &head, &arguments)?
                        {
                            changed = true;
                            outer.truncate(outer.len() - major - 1);
                            head = reduced;
                            arguments = outer;
                            exposed_arguments = arguments.len();
                            continue 'reduce;
                        }
                        head = eliminator;
                        arguments = outer;
                    }
                    Continuation::Projection {
                        structure,
                        index,
                        receiver,
                        arguments: outer,
                    } => {
                        if let Some(field) = crate::records::constructor_field(
                            &self.txn.env,
                            &structure,
                            index,
                            &head,
                            &arguments,
                        ) {
                            changed = true;
                            head = field;
                            arguments = outer;
                            exposed_arguments = arguments.len();
                            continue 'reduce;
                        }
                        head = Expr::proj(structure, index, receiver);
                        arguments = outer;
                    }
                    Continuation::ClassProjection {
                        head: projection_head,
                        arguments: mut outer,
                        projection,
                        demand_transparency: caller_demand,
                    } => {
                        demand_transparency = caller_demand;
                        if let Some(field) = crate::records::constructor_field(
                            &self.txn.env,
                            &projection.structure,
                            projection.index,
                            &head,
                            &arguments,
                        ) {
                            changed = true;
                            outer.truncate(outer.len() - projection.parameters - 1);
                            head = field;
                            arguments = outer;
                            exposed_arguments = arguments.len();
                            continue 'reduce;
                        }
                        head = projection_head;
                        arguments = outer;
                    }
                    Continuation::Recursor {
                        head: rec_head,
                        recursor,
                        arguments: mut outer,
                    } => {
                        // Mirror Lean 4's `reduceRec` (`WHNF.lean:244`): clean up `Nat` offset
                        // majors (`Nat.succ (Nat.add j 0)` -> `Nat.succ j`, `j + 1` -> `Nat.succ j`)
                        // *before* `source_iota` so reducing `Nat.rec`/`Nat.casesOn` never leaks
                        // `Nat.add _ 0` into the successor branch (issue #3022).
                        let cleaned = if recursor.all == [Name::from_components(["Nat"])] {
                            self.cleanup_nat_offset_major(&head, &arguments)?
                        } else {
                            None
                        };
                        let reduced = match cleaned {
                            Some((cleaned_head, cleaned_args)) => self.source_iota(
                                &rec_head,
                                &recursor,
                                &outer,
                                &cleaned_head,
                                &cleaned_args,
                            )?,
                            None => {
                                self.source_iota(&rec_head, &recursor, &outer, &head, &arguments)?
                            }
                        };
                        let reduced = match reduced {
                            Some(reduced) => Some(reduced),
                            None => {
                                let endpoints = if self.matcher_unfold {
                                    KEndpointCheck::Kernel
                                } else {
                                    KEndpointCheck::Syntactic
                                };
                                match self.source_k_iota_checked(
                                    &rec_head, &recursor, &outer, endpoints,
                                )? {
                                    Some(reduced) => Some(reduced),
                                    None => self.source_structure_eta_iota(
                                        &rec_head,
                                        &recursor,
                                        &outer,
                                        &head,
                                        &arguments,
                                        demand_transparency,
                                        zeta_delta,
                                        structure_eta_depth,
                                    )?,
                                }
                            }
                        };
                        if let Some(reduced) = reduced {
                            changed = true;
                            let prefix = recursor_major(&recursor)?;
                            outer.truncate(outer.len() - prefix - 1);
                            head = reduced;
                            arguments = outer;
                            exposed_arguments = arguments.len();
                            continue 'reduce;
                        }
                        head = rec_head;
                        arguments = outer;
                    }
                }
            }
            // A no-op query must not split sharing by rebuilding an unchanged
            // application spine. This matters when simp visits a shared DAG.
            return if changed {
                self.rebuild_application(head, arguments)
            } else {
                Ok(original)
            };
        }
    }

    /// One explicitly selected simp unfolding. Keep a structural definition's
    /// head intact until enough arguments expose a checked smart alternative;
    /// unfolding its bare constant first loses the recursive call identities.
    pub(in crate::source) fn unfold_selected_definition(
        &mut self,
        term: &Expr,
        definition: &DefinitionVal,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.unfold_definition_at_spine(term, definition, SelectedUnfolding::Explicit)
    }

    pub(in crate::source) fn unfold_simp_definition(
        &mut self,
        term: &Expr,
        definition: &DefinitionVal,
        unfold_partial: bool,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.with_simp_reduction_config(|this| {
            this.unfold_definition_at_spine(
                term,
                definition,
                SelectedUnfolding::Simp { unfold_partial },
            )
        })
    }

    /// One tagged coercion step. The caller checks instances transparency;
    /// structural helpers still select their checked smart alternative before
    /// head beta, without reducing the resulting untagged conversion function.
    pub(in crate::source) fn unfold_coercion_definition(
        &mut self,
        term: &Expr,
        definition: &DefinitionVal,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.unfold_definition_at_spine(term, definition, SelectedUnfolding::Coercion)
    }

    /// `Simp.reduceProjFn?` selects class fields at instances transparency.
    /// Semireducible fields use `unfoldProjInst?`: the receiver must expose its
    /// admitted constructor, or the named application stays unchanged. Only
    /// the receiver receives that transparency; the returned field does not.
    fn unfold_simp_class_projection(
        &mut self,
        term: &Expr,
        definition: &DefinitionVal,
        arguments: &[Expr],
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let env = self.txn.env.clone();
        let Some(projection) =
            crate::records::projection::class_projection(&env, definition, || self.tick())?
        else {
            return Ok(None);
        };
        if !self.instance_registry()?.is_class(&projection.structure) {
            return Ok(None);
        }
        let status = crate::reducibility::table(&env)
            .map_err(|error| {
                failure(SourceInferenceError::Unification(Box::new(
                    UnificationError::Reducibility(error),
                )))
            })?
            .status(&definition.base.name);
        if self
            .simp_active_reductions
            .is_some_and(|config| !config.proj)
            || arguments.len() <= projection.parameters
            || status == crate::reducibility::Reducibility::Irreducible
        {
            return Ok(Some(term.clone()));
        }
        // A field already unfoldable at instances transparency takes the
        // ordinary delta branch of `unfoldDefinition?`, not its conditional
        // class-projection fallback. Its exposed `.proj` retains simp policy.
        if status.unfolds_at_instances() {
            return Ok(None);
        }
        let receiver = &arguments[arguments.len() - projection.parameters - 1];
        let mut receiver =
            self.reduce_source_head(receiver, UnificationTransparency::Instances, false)?;
        let mut receiver_arguments = Vec::new();
        while let ExprNode::App { f, a } = receiver.node() {
            self.tick()?;
            receiver_arguments.push(a.clone());
            receiver = f.clone();
        }
        let Some(field) = crate::records::constructor_field(
            &env,
            &projection.structure,
            projection.index,
            &receiver,
            &receiver_arguments,
        ) else {
            return Ok(Some(term.clone()));
        };
        let trailing = arguments[..arguments.len() - projection.parameters - 1].to_vec();
        Ok(Some(self.rebuild_unfolded_application(field, trailing)?))
    }

    fn unfold_definition_at_spine(
        &mut self,
        term: &Expr,
        definition: &DefinitionVal,
        mode: SelectedUnfolding,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut head = term.clone();
        let mut arguments = Vec::new();
        while let ExprNode::App { f, a } = head.node() {
            self.tick()?;
            arguments.push(a.clone());
            head = f.clone();
        }
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(term.clone());
        };
        if name != &definition.base.name || definition.safety != DefinitionSafety::Safe {
            return Ok(term.clone());
        }
        if definition.base.level_params.len() != levels.len() {
            return Err(failure(SourceInferenceError::Scope));
        }
        if matches!(mode, SelectedUnfolding::Simp { .. })
            && let Some(projected) =
                self.unfold_simp_class_projection(term, definition, &arguments)?
        {
            return Ok(projected);
        }
        let (transparency, zeta_delta, endpoint) = match mode {
            SelectedUnfolding::Coercion => (
                UnificationTransparency::Instances,
                true,
                KEndpointCheck::Syntactic,
            ),
            SelectedUnfolding::Explicit | SelectedUnfolding::Simp { .. } => {
                (UnificationTransparency::None, false, KEndpointCheck::Kernel)
            }
        };
        let unfolding = self.smart_unfolding(
            definition,
            levels,
            &arguments,
            transparency,
            zeta_delta,
            endpoint,
        )?;
        let unfolding = match unfolding {
            SmartUnfolding::Plain => self.imported_smart_unfolding_at(
                definition,
                levels,
                &arguments,
                transparency,
                zeta_delta,
            )?,
            result => result,
        };
        let value = match unfolding {
            // Only an occurrence applied to every parameter: the pin's unfold equation matches
            // none other, and a bare or partial application is visited here as the function
            // of the application that holds it.
            SmartUnfolding::Folded
                if !matches!(mode, SelectedUnfolding::Coercion)
                    && self.unfold_tactic
                    && arguments.len() >= lambda_count(&definition.value) =>
            {
                return Err(failure(SourceInferenceError::Tactic(
                    tactics::TacticError::UnfoldStuckMatch(name.clone()),
                )));
            }
            SmartUnfolding::Folded => return Ok(term.clone()),
            SmartUnfolding::Plain => {
                // Mirror Lean's lifted `where`/`let rec` body shape: replace any leading
                // inline local-helper redex with its admitted, K1-defeq `owner.helper`
                // constant before unfolding so `unfold f` exposes `f.aux` instead of
                // substituting the raw compiled recursor body.
                let def_value = match mode {
                    SelectedUnfolding::Explicit | SelectedUnfolding::Simp { .. } => self
                        .replace_lifted_local_functions(definition)?
                        .unwrap_or_else(|| definition.value.clone()),
                    SelectedUnfolding::Coercion => definition.value.clone(),
                };
                // Simp.unfold? counts head lambdas of the value (not arrows of its type).
                // Stop at the first missing argument, including when the constant is bare.
                if let SelectedUnfolding::Simp { unfold_partial } = mode {
                    let mut body = &def_value;
                    let mut supplied = arguments.iter();
                    while let ExprNode::Lam { body: inner, .. } = body.node() {
                        self.tick()?;
                        if supplied.next().is_none() {
                            if !unfold_partial {
                                return Ok(term.clone());
                            }
                            // Simp.unfold? excludes projections: reduceProjFn? handles them
                            // separately. This switch cannot supply a missing receiver.
                            let env = self.txn.env.clone();
                            if crate::records::projection::generated_projection(
                                &env,
                                definition,
                                || self.tick(),
                            )?
                            .is_some()
                            {
                                return Ok(term.clone());
                            }
                            break;
                        }
                        body = inner;
                    }
                }
                self.instantiate_params(&def_value, &definition.base.level_params, levels)?
            }
            SmartUnfolding::Alternative { value, consumed } => {
                arguments.truncate(arguments.len() - consumed);
                value
            }
        };
        self.rebuild_unfolded_application(value, arguments)
    }

    /// Automatic simplification unfolds only a selected source match or a structural smart
    /// unfolding companion. In particular `Plain` is not permission to delta-reduce an
    /// arbitrary definition. Source match selection never contributes a replacement term:
    /// this function instantiates only the admitted definition's actual value.
    pub(in crate::source) fn unfold_auto_definition(
        &mut self,
        term: &Expr,
        definition: &DefinitionVal,
        selected_match: bool,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.with_simp_reduction_config(|this| {
            this.unfold_auto_definition_with_config(term, definition, selected_match)
        })
    }

    fn unfold_auto_definition_with_config(
        &mut self,
        term: &Expr,
        definition: &DefinitionVal,
        selected_match: bool,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut head = term.clone();
        let mut arguments = Vec::new();
        while let ExprNode::App { f, a } = head.node() {
            self.tick()?;
            arguments.push(a.clone());
            head = f.clone();
        }
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(term.clone());
        };
        if name != &definition.base.name || definition.safety != DefinitionSafety::Safe {
            return Ok(term.clone());
        }
        if definition.base.level_params.len() != levels.len() {
            return Err(failure(SourceInferenceError::Scope));
        }
        let unfolding = self.smart_unfolding(
            definition,
            levels,
            &arguments,
            UnificationTransparency::Abbreviations,
            false,
            KEndpointCheck::Kernel,
        )?;
        let unfolding = match unfolding {
            SmartUnfolding::Plain => {
                self.imported_smart_unfolding(definition, levels, &arguments)?
            }
            result => result,
        };
        let value = match unfolding {
            SmartUnfolding::Plain if selected_match => {
                self.instantiate_params(&definition.value, &definition.base.level_params, levels)?
            }
            SmartUnfolding::Plain | SmartUnfolding::Folded => return Ok(term.clone()),
            SmartUnfolding::Alternative { value, consumed } => {
                arguments.truncate(arguments.len() - consumed);
                value
            }
        };
        self.rebuild_unfolded_application(value, arguments)
    }

    /// Delta reduction instantiates the definition's own parameters even when
    /// the simplifier has disabled reduction of existing lambda applications.
    fn rebuild_unfolded_application(
        &mut self,
        mut head: Expr,
        mut arguments: Vec<Expr>,
    ) -> Result<Expr, NatDefinitionElabError> {
        while let ExprNode::Lam { body, .. } = head.node() {
            let Some(argument) = arguments.pop() else {
                break;
            };
            self.tick()?;
            head = self.substitute(body, &argument)?;
        }
        self.rebuild_application(head, arguments)
    }

    /// The pin's smart unfolding (vendored Lean/Meta/WHNF.lean:871-930) of a source structural
    /// definition applied to `arguments`, this reduction's reversed spine. The pin unfolds such a
    /// definition only through its `_sunfold` companion
    /// (Lean/Elab/PreDefinition/Structural/SmartUnfolding.lean): the original body, recursive
    /// calls still naming the definition, whose matches must reach an alternative, or nothing
    /// unfolds at all. So `Tower 1` is `Tower 0 → Tower 0` there, never the compiled recursor's
    /// `Nat.rec … 0 → Nat.rec … 0`, whose domain even instance transparency reduces to `Nat`
    /// (a numeral at it would find `instOfNatNat`); and `Tower n` stays `Tower n`. A source
    /// structural definition carries that body as its original-body obligation
    /// (`recursion::structural_obligation_name`). A `match` compiles to recursor applications,
    /// so each fully applied recursor met at the head before an alternative is one of them.
    /// Dependent index matching also inserts equality transports. During selected
    /// unfolding, the kernel may establish their closed endpoint equations;
    /// otherwise a known constructor branch could be discarded as a stuck match.
    /// Ordinary WHNF does not gain this conversion step.
    fn smart_unfolding(
        &mut self,
        definition: &DefinitionVal,
        levels: &[Level],
        arguments: &[Expr],
        transparency: UnificationTransparency,
        zeta_delta: bool,
        endpoints: KEndpointCheck,
    ) -> Result<SmartUnfolding, NatDefinitionElabError> {
        let mut body = &definition.value;
        let mut lambdas = 0usize;
        while let ExprNode::Lam { body: inner, .. } = body.node() {
            self.tick()?;
            lambdas += 1;
            body = inner;
        }
        let ExprNode::LetE {
            decl_name, value, ..
        } = body.node()
        else {
            return Ok(SmartUnfolding::Plain);
        };
        let Some(header) = super::recursion::structural_obligation_parameters(decl_name) else {
            return Ok(SmartUnfolding::Plain);
        };
        let ExprNode::Lam { body: checked, .. } = value.node() else {
            return Ok(SmartUnfolding::Plain);
        };
        let ExprNode::LetE {
            value: original, ..
        } = checked.node()
        else {
            return Ok(SmartUnfolding::Plain);
        };
        let Some(outer) = lambdas.checked_sub(header) else {
            return Ok(SmartUnfolding::Plain);
        };
        // The pin unfolds neither a bare `f` nor an application missing the argument its match
        // inspects; an application short of any parameter stays folded here.
        if arguments.len() < lambdas {
            return Ok(SmartUnfolding::Folded);
        }
        let supplied: Vec<Expr> = arguments.iter().rev().take(lambdas).cloned().collect();
        // `self` is the definition at the parameters bound outside its header (section
        // variables): the reference its recursive calls were elaborated against.
        let mut reference = Expr::const_(definition.base.name.clone(), levels.to_vec());
        for argument in &supplied[..outer] {
            self.tick()?;
            reference = Expr::app(reference, argument.clone());
        }
        let original = self.instantiate_params(original, &definition.base.level_params, levels)?;
        let mut substitution = supplied.clone();
        substitution.push(reference);
        let mut current = original
            .subst_loose(0, &substitution)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        let mut matched_recursor = false;
        loop {
            self.tick()?;
            let mut head = current.clone();
            let mut spine = Vec::new();
            while let ExprNode::App { f, a } = head.node() {
                self.tick()?;
                spine.push(a.clone());
                head = f.clone();
            }
            current = match head.node() {
                ExprNode::MData { expr, .. } => self.rebuild_application(expr.clone(), spine)?,
                ExprNode::LetE {
                    value,
                    body,
                    non_dep,
                    ..
                } if self.simp_active_reductions.is_none_or(|config| {
                    config.zeta && (!non_dep || config.zeta_have)
                        || config.zeta_unused && !body.has_loose_bvars()
                }) =>
                {
                    let body = self.substitute(body, value)?;
                    self.rebuild_application(body, spine)?
                }
                ExprNode::Lam { body, .. }
                    if !spine.is_empty()
                        && self.simp_active_reductions.is_none_or(|config| config.beta) =>
                {
                    let argument = spine.pop().expect("nonempty application spine");
                    let body = self.substitute(body, &argument)?;
                    self.rebuild_application(body, spine)?
                }
                ExprNode::Const { name, .. } => {
                    let Some(ConstantInfo::Rec(recursor)) = self.txn.env.find(name).cloned() else {
                        break;
                    };
                    let major = recursor_major(&recursor)?;
                    if recursor.is_unsafe || major >= spine.len() {
                        break;
                    }
                    let position = spine.len() - major - 1;
                    // The pin reads an offset major as `Nat.succ a` (`cleanupNatOffsetMajor`), so
                    // `Tower (n + 1)` exposes `Tower n`, never the seed `Nat.add`'s recursion.
                    let mut major_head = match super::pattern_typing::offset_major(&spine[position])
                    {
                        Some(major) => major,
                        None => {
                            self.reduce_source_head(&spine[position], transparency, zeta_delta)?
                        }
                    };
                    let mut major_arguments = Vec::new();
                    while let ExprNode::App { f, a } = major_head.node() {
                        self.tick()?;
                        major_arguments.push(a.clone());
                        major_head = f.clone();
                    }
                    let cleaned = if recursor.all == [Name::from_components(["Nat"])] {
                        self.cleanup_nat_offset_major(&major_head, &major_arguments)?
                    } else {
                        None
                    };
                    let iota = match cleaned {
                        Some((cleaned_head, cleaned_args)) => self.source_iota(
                            &head,
                            &recursor,
                            &spine,
                            &cleaned_head,
                            &cleaned_args,
                        )?,
                        None => self.source_iota(
                            &head,
                            &recursor,
                            &spine,
                            &major_head,
                            &major_arguments,
                        )?,
                    };
                    let reduced = match iota {
                        Some(reduced) => Some(reduced),
                        None => self.source_k_iota_checked(&head, &recursor, &spine, endpoints)?,
                    };
                    let Some(reduced) = reduced else {
                        return Ok(SmartUnfolding::Folded);
                    };
                    matched_recursor = true;
                    spine.truncate(position);
                    self.rebuild_application(reduced, spine)?
                }
                _ => break,
            };
        }
        // When the structural body was not headed by a recursor (e.g. `if hi : ... then ... else
        // match j with ...` in `Fin.reverseInduction.go`), the loop broke without firing `iota`.
        // Verify closed kernel definitional equality before claiming `Alternative`, matching
        // `imported_smart_unfolding`: otherwise a stuck variable major (`j = i.val`) would
        // unsafely emit an unproved definitional unfolding that K1 rejects.
        if !matched_recursor {
            let mut original_app = Expr::const_(definition.base.name.clone(), levels.to_vec());
            for argument in &supplied {
                self.tick()?;
                original_app = Expr::app(original_app, argument.clone());
            }
            let original_app = self.instantiate(&original_app)?;
            let candidate = self.instantiate(&current)?;
            if original_app.has_expr_mvar()
                || original_app.has_level_mvar()
                || original_app.has_loose_bvars()
                || candidate.has_expr_mvar()
                || candidate.has_level_mvar()
                || candidate.has_loose_bvars()
                || !self.coercion_kernel_eq(original_app, candidate)?
            {
                return Ok(SmartUnfolding::Folded);
            }
        }
        Ok(SmartUnfolding::Alternative {
            value: current,
            consumed: lambdas,
        })
    }

    /// An admitted nullary K recursor can reduce an unknown proof only when
    /// its spine-derived major domain is exactly the constructor result. This
    /// sufficient gate does not equate unknown indices or assign metavariables.
    /// Telescope substitution is capture-avoiding, including under open binders.
    fn source_k_iota(
        &mut self,
        head: &Expr,
        recursor: &RecursorVal,
        arguments: &[Expr],
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.source_k_iota_checked(head, recursor, arguments, KEndpointCheck::Syntactic)
    }

    /// Selected unfolding may encounter dependent equality transports after the
    /// constructor branch is known. Their endpoints need not be syntactically
    /// identical. Validate that equation without assigning holes; ordinary
    /// reduction retains its narrower syntactic gate.
    fn source_k_iota_checked(
        &mut self,
        head: &Expr,
        recursor: &RecursorVal,
        arguments: &[Expr],
        endpoints: KEndpointCheck,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        if self
            .simp_active_reductions
            .is_some_and(|config| !config.iota)
        {
            return Ok(None);
        }
        if !recursor.k
            || recursor.all.len() != 1
            || recursor.num_motives != 1
            || recursor.rules.len() != 1
            || recursor.num_minors != 1
        {
            return Ok(None);
        }
        let ExprNode::Const { levels, .. } = head.node() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Induct(family)) = self.txn.env.find(&recursor.all[0]).cloned()
        else {
            return Ok(None);
        };
        let rule = &recursor.rules[0];
        let Some(ConstantInfo::Ctor(ctor)) = self.txn.env.find(&rule.ctor).cloned() else {
            return Ok(None);
        };
        if family.is_unsafe
            || family.num_nested != 0
            || family.ctors != [rule.ctor.clone()]
            || family.all != recursor.all
            || family.num_indices != recursor.num_indices
            || family.num_params != recursor.num_params
            || ctor.is_unsafe
            || ctor.induct != family.base.name
            || ctor.num_params != family.num_params
            || ctor.num_fields != 0
            || rule.nfields != 0
        {
            return Ok(None);
        }
        let family_levels = if recursor.base.level_params == family.base.level_params {
            levels.as_slice()
        } else if recursor.base.level_params.len() == family.base.level_params.len() + 1
            && recursor.base.level_params[1..] == family.base.level_params
        {
            &levels[1..]
        } else {
            return Ok(None);
        };
        if ctor.base.level_params != family.base.level_params {
            return Ok(None);
        }
        let major = recursor_major(recursor)?;
        let mut domain =
            self.instantiate_params(&recursor.base.type_, &recursor.base.level_params, levels)?;
        for argument in arguments.iter().rev().take(major) {
            self.tick()?;
            let ExprNode::ForallE { body, .. } = domain.node() else {
                return Ok(None);
            };
            domain = self.substitute(body, argument)?;
        }
        let ExprNode::ForallE { binder_type, .. } = domain.node() else {
            return Ok(None);
        };
        let mut result =
            self.instantiate_params(&ctor.base.type_, &ctor.base.level_params, family_levels)?;
        for parameter in arguments.iter().rev().take(recursor.num_params as usize) {
            self.tick()?;
            let ExprNode::ForallE { body, .. } = result.node() else {
                return Ok(None);
            };
            result = self.substitute(body, parameter)?;
        }
        self.tick()?;
        if result != *binder_type
            && (matches!(endpoints, KEndpointCheck::Syntactic)
                || result.has_loose_bvars()
                || binder_type.has_loose_bvars()
                || !self.coercion_kernel_eq(result, binder_type.clone())?)
        {
            return Ok(None);
        }
        let mut value = self.instantiate_params(&rule.rhs, &recursor.base.level_params, levels)?;
        for argument in arguments.iter().rev().take(recursor_prefix(recursor)?) {
            self.tick()?;
            value = Expr::app(value, argument.clone());
        }
        Ok(Some(value))
    }

    fn rebuild_application(
        &mut self,
        mut head: Expr,
        arguments: Vec<Expr>,
    ) -> Result<Expr, NatDefinitionElabError> {
        for argument in arguments.into_iter().rev() {
            self.tick()?;
            head = Expr::app(head, argument);
        }
        Ok(head)
    }

    /// Mirror Lean 4's `cleanupNatOffsetMajor` (`Lean/Meta/WHNF.lean:219-245`) and
    /// `isOffset?` (`Lean/Meta/Offset.lean:89-103`): before `Nat.rec` fires, collapse
    /// canonical `Nat` offset chains (such as `Nat.succ (Nat.add j 0)` left by unfolding
    /// `Nat.add` at `Instances`, or unreduced `j + 1`, `j + k`, `OfNat.ofNat Nat k`) into
    /// `Nat.succ base` / `Nat.succ (base + (k - 1))` / `Literal::Nat` so `Nat.rec`/`Nat.casesOn`
    /// never exposes `Nat.add _ 0` (Lean 4 issue #3022).
    fn cleanup_nat_offset_major(
        &mut self,
        major_head: &Expr,
        major_arguments: &[Expr],
    ) -> Result<Option<(Expr, Vec<Expr>)>, NatDefinitionElabError> {
        if self
            .simp_active_reductions
            .is_some_and(|config| !config.iota)
        {
            return Ok(None);
        }
        self.tick()?;
        fn peel_mdata(mut expr: &Expr) -> &Expr {
            while let ExprNode::MData { expr: inner, .. } = expr.node() {
                expr = inner;
            }
            expr
        }
        fn is_const(expr: &Expr, parts: &[&str]) -> bool {
            matches!(
                peel_mdata(expr).node(),
                ExprNode::Const { name, .. }
                    if *name == Name::from_components(parts.iter().copied())
            )
        }
        fn is_safe_defn(env: &Environment, parts: &[&str]) -> bool {
            matches!(
                env.find(&Name::from_components(parts.iter().copied())),
                Some(ConstantInfo::Defn(defn)) if defn.safety == DefinitionSafety::Safe
            )
        }
        fn pinned_nat_lit(env: &Environment, mut expr: &Expr) -> Option<u64> {
            let mut acc = 0u64;
            loop {
                expr = peel_mdata(expr);
                if let ExprNode::Lit {
                    literal: Literal::Nat(v),
                } = expr.node()
                {
                    return acc.checked_add(v.to_u64()?);
                }
                if is_const(expr, &["Nat", "zero"]) {
                    return Some(acc);
                }
                let mut head = expr;
                let mut args = Vec::new();
                while let ExprNode::App { f, a } = head.node() {
                    args.push(peel_mdata(a));
                    head = peel_mdata(f);
                }
                args.reverse();
                if is_const(head, &["Nat", "succ"]) && args.len() == 1 {
                    acc = acc.checked_add(1)?;
                    expr = args[0];
                    continue;
                }
                if is_const(head, &["OfNat", "ofNat"])
                    && args.len() == 3
                    && is_const(args[0], &["Nat"])
                    && is_safe_defn(env, &["OfNat", "ofNat"])
                    && is_safe_defn(env, &["instOfNatNat"])
                    && let ExprNode::Lit {
                        literal: Literal::Nat(v),
                    } = args[1].node()
                    && let ExprNode::App {
                        f: inst_f,
                        a: inst_a,
                    } = args[2].node()
                    && is_const(inst_f, &["instOfNatNat"])
                    && peel_mdata(inst_a) == args[1]
                {
                    return acc.checked_add(v.to_u64()?);
                }
                return None;
            }
        }
        fn is_inst_hadd_nat(expr: &Expr) -> bool {
            let expr = peel_mdata(expr);
            let ExprNode::App { f, a } = expr.node() else {
                return false;
            };
            if !is_const(a, &["instAddNat"]) {
                return false;
            }
            let ExprNode::App { f: head, a: ty } = peel_mdata(f).node() else {
                return false;
            };
            is_const(head, &["instHAdd"]) && is_const(ty, &["Nat"])
        }
        fn peel_offset_step<'a>(
            env: &Environment,
            head: &Expr,
            args_fwd: &[&'a Expr],
        ) -> Option<(&'a Expr, u64, bool)> {
            let ExprNode::Const { name, .. } = peel_mdata(head).node() else {
                return None;
            };
            if *name == Name::from_components(["Nat", "succ"]) && args_fwd.len() == 1 {
                return Some((peel_mdata(args_fwd[0]), 1, false));
            }
            if *name == Name::from_components(["Nat", "add"])
                && args_fwd.len() == 2
                && is_safe_defn(env, &["Nat", "add"])
            {
                let v = pinned_nat_lit(env, args_fwd[1])?;
                return Some((peel_mdata(args_fwd[0]), v, true));
            }
            if *name == Name::from_components(["Add", "add"])
                && args_fwd.len() == 4
                && is_const(args_fwd[0], &["Nat"])
                && is_const(args_fwd[1], &["instAddNat"])
                && is_safe_defn(env, &["Add", "add"])
                && is_safe_defn(env, &["instAddNat"])
                && is_safe_defn(env, &["Nat", "add"])
            {
                let v = pinned_nat_lit(env, args_fwd[3])?;
                return Some((peel_mdata(args_fwd[2]), v, true));
            }
            if *name == Name::from_components(["HAdd", "hAdd"])
                && args_fwd.len() == 6
                && is_const(args_fwd[0], &["Nat"])
                && is_const(args_fwd[1], &["Nat"])
                && is_const(args_fwd[2], &["Nat"])
                && is_inst_hadd_nat(args_fwd[3])
                && is_safe_defn(env, &["HAdd", "hAdd"])
                && is_safe_defn(env, &["instHAdd"])
                && is_safe_defn(env, &["instAddNat"])
                && is_safe_defn(env, &["Nat", "add"])
            {
                let v = pinned_nat_lit(env, args_fwd[5])?;
                return Some((peel_mdata(args_fwd[4]), v, true));
            }
            None
        }
        let top_args_fwd: Vec<&Expr> = major_arguments.iter().rev().map(peel_mdata).collect();
        let Some((mut base, mut offset, mut saw_add)) =
            peel_offset_step(&self.txn.env, major_head, &top_args_fwd)
        else {
            return Ok(None);
        };
        let mut inner_args: Vec<&Expr> = Vec::new();
        loop {
            self.tick()?;
            inner_args.clear();
            let mut inner_head = peel_mdata(base);
            while let ExprNode::App { f, a } = inner_head.node() {
                inner_args.push(peel_mdata(a));
                inner_head = peel_mdata(f);
            }
            inner_args.reverse();
            let Some((next_base, step, step_add)) =
                peel_offset_step(&self.txn.env, inner_head, &inner_args)
            else {
                break;
            };
            let Some(sum) = offset.checked_add(step) else {
                return Ok(None);
            };
            base = next_base;
            offset = sum;
            saw_add |= step_add;
        }
        // A pure `Nat.succ ...` chain with no `Nat.add`/`Add.add`/`HAdd.hAdd` already
        // exposes no `Nat.add`; let `source_iota` consume it directly without rebuilding.
        if !saw_add {
            return Ok(None);
        }
        if let Some(base_val) = pinned_nat_lit(&self.txn.env, base) {
            let Some(total) = base_val.checked_add(offset) else {
                return Ok(None);
            };
            return Ok(Some((
                Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(total))),
                Vec::new(),
            )));
        }
        if offset == 0 {
            return Ok(None);
        }
        let succ_head = Expr::const_(Name::from_components(["Nat", "succ"]), Vec::new());
        if offset == 1 {
            return Ok(Some((succ_head, vec![base.clone()])));
        }
        let km1 = Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(offset - 1)));
        let pred = if is_safe_defn(&self.txn.env, &["HAdd", "hAdd"])
            && is_safe_defn(&self.txn.env, &["instHAdd"])
            && is_safe_defn(&self.txn.env, &["instAddNat"])
            && is_safe_defn(&self.txn.env, &["OfNat", "ofNat"])
            && is_safe_defn(&self.txn.env, &["instOfNatNat"])
        {
            let nat = Expr::const_(Name::from_components(["Nat"]), Vec::new());
            let km1_ofnat = Expr::app(
                Expr::app(
                    Expr::app(
                        Expr::const_(
                            Name::from_components(["OfNat", "ofNat"]),
                            vec![Level::zero()],
                        ),
                        nat.clone(),
                    ),
                    km1.clone(),
                ),
                Expr::app(
                    Expr::const_(Name::from_components(["instOfNatNat"]), Vec::new()),
                    km1,
                ),
            );
            let inst = Expr::app(
                Expr::app(
                    Expr::const_(Name::from_components(["instHAdd"]), vec![Level::zero()]),
                    nat.clone(),
                ),
                Expr::const_(Name::from_components(["instAddNat"]), Vec::new()),
            );
            [nat.clone(), nat.clone(), nat, inst, base.clone(), km1_ofnat]
                .into_iter()
                .fold(
                    Expr::const_(
                        Name::from_components(["HAdd", "hAdd"]),
                        vec![Level::zero(), Level::zero(), Level::zero()],
                    ),
                    Expr::app,
                )
        } else {
            Expr::app(
                Expr::app(
                    Expr::const_(Name::from_components(["Nat", "add"]), Vec::new()),
                    base.clone(),
                ),
                km1,
            )
        };
        Ok(Some((succ_head, vec![pred])))
    }

    fn source_iota(
        &mut self,
        rec_head: &Expr,
        recursor: &RecursorVal,
        arguments: &[Expr],
        major_head: &Expr,
        major_arguments: &[Expr],
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        if self
            .simp_active_reductions
            .is_some_and(|config| !config.iota)
        {
            return Ok(None);
        }
        let ExprNode::Const { levels, .. } = rec_head.node() else {
            return Ok(None);
        };
        // The major's constructor selects the rule family. A nested auxiliary
        // eliminates the original container, while `all` still names only the
        // main inductive block. Its parameters and universes can therefore
        // differ from the constructor's; the instantiated major domain below
        // establishes which container application this recursor eliminates.
        let family_name = match major_head.node() {
            ExprNode::Const { name, .. } => match self.txn.env.find(name) {
                Some(ConstantInfo::Ctor(ctor)) => ctor.induct.clone(),
                _ => return Ok(None),
            },
            ExprNode::Lit {
                literal: Literal::Nat(_),
            } if recursor.all == [Name::from_components(["Nat"])] => recursor.all[0].clone(),
            _ => return Ok(None),
        };
        let Some(ConstantInfo::Induct(family)) = self.txn.env.find(&family_name).cloned() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Induct(owner)) = recursor
            .all
            .first()
            .and_then(|name| self.txn.env.find(name))
            .cloned()
        else {
            return Ok(None);
        };
        if recursor.is_unsafe
            || levels.len() != recursor.base.level_params.len()
            || family.is_unsafe
            || family.num_indices != recursor.num_indices
            || recursor.rules.len() != family.ctors.len()
        {
            return Ok(None);
        }
        // A nested block's recursor also takes a motive per auxiliary family, and minors for
        // the auxiliaries' constructors, which are not constants of their own.
        let nested = owner.num_nested as usize;
        for (rule, constructor) in recursor.rules.iter().zip(&family.ctors) {
            self.tick()?;
            if &rule.ctor != constructor {
                return Ok(None);
            }
        }
        let mut members = std::collections::HashSet::new();
        let mut minors = 0usize;
        for member in &recursor.all {
            self.tick()?;
            let Some(ConstantInfo::Induct(info)) = self.txn.env.find(member) else {
                return Ok(None);
            };
            if !members.insert(member)
                || &info.base.name != member
                || info.is_unsafe
                || info.num_nested != owner.num_nested
                || info.all != recursor.all
                || info.num_params != recursor.num_params
                || info.base.level_params != owner.base.level_params
            {
                return Ok(None);
            }
            minors = minors
                .checked_add(info.ctors.len())
                .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
        }
        let all_minors = recursor.num_minors as usize;
        let auxiliary = !members.contains(&family_name);
        if (auxiliary && nested == 0)
            || Some(recursor.num_motives as usize) != members.len().checked_add(nested)
            || (nested == 0 && all_minors != minors)
            || (nested != 0 && all_minors <= minors)
            || (recursor.base.level_params != owner.base.level_params
                && (recursor.base.level_params.len() != owner.base.level_params.len() + 1
                    || recursor.base.level_params[1..] != owner.base.level_params))
        {
            return Ok(None);
        }
        let (constructor_name, constructor_levels, fields) = match major_head.node() {
            ExprNode::Const { name, levels } => {
                let Some(ConstantInfo::Ctor(ctor)) = self.txn.env.find(name).cloned() else {
                    return Ok(None);
                };
                if ctor.is_unsafe
                    || ctor.induct != family_name
                    || ctor.num_params != family.num_params
                    || !family.ctors.contains(name)
                    || ctor.base.level_params != family.base.level_params
                    || ctor.base.level_params.len() != levels.len()
                    || Some(major_arguments.len())
                        != (ctor.num_params as usize).checked_add(ctor.num_fields as usize)
                {
                    return Ok(None);
                }
                let fields = major_arguments
                    .iter()
                    .rev()
                    .skip(ctor.num_params as usize)
                    .cloned()
                    .collect::<Vec<_>>();
                (name.clone(), levels.clone(), fields)
            }
            ExprNode::Lit {
                literal: Literal::Nat(value),
            } if major_arguments.is_empty()
                && family_name == Name::from_components(["Nat"])
                && family.num_params == 0
                && family.base.level_params.is_empty() =>
            {
                // Retain the predecessor as a compact literal. Charge all input
                // limbs before the arithmetic module allocates proportional data.
                let zero = Name::from_components(["Nat", "zero"]);
                let successor = Name::from_components(["Nat", "succ"]);
                if family.ctors != [zero.clone(), successor.clone()] || !family.is_rec {
                    return Ok(None);
                }
                if value.limbs_le().is_empty() {
                    (zero, Vec::new(), Vec::new())
                } else {
                    for _ in value.limbs_le() {
                        self.tick()?;
                    }
                    let previous = fln_bignum::nat::BigNatView::from_limbs_le(value.limbs_le())
                        .sub(fln_bignum::nat::BigNatView::from_limbs_le(&[1]));
                    let literal = fln_bignum::interop::literal_from_bignat(&previous);
                    (
                        successor,
                        Vec::new(),
                        vec![Expr::lit(Literal::Nat(literal))],
                    )
                }
            }
            _ => return Ok(None),
        };
        let Some(ConstantInfo::Ctor(ctor)) = self.txn.env.find(&constructor_name).cloned() else {
            return Ok(None);
        };
        if ctor.is_unsafe
            || ctor.induct != family_name
            || ctor.num_fields as usize != fields.len()
            || ctor.num_params != family.num_params
        {
            return Ok(None);
        }
        let levels_equiv = |lhs: &[Level], rhs: &[Level]| {
            lhs.len() == rhs.len() && lhs.iter().zip(rhs).all(|(a, b)| a.is_equiv(b))
        };
        let compatible = if auxiliary {
            self.source_nested_major_matches(
                recursor,
                levels,
                arguments,
                &ctor,
                &constructor_levels,
                major_arguments,
            )?
        } else if recursor.base.level_params == family.base.level_params {
            levels_equiv(levels, &constructor_levels)
        } else {
            recursor.base.level_params.len() == family.base.level_params.len() + 1
                && recursor.base.level_params[1..] == family.base.level_params
                && levels.len() == constructor_levels.len() + 1
                && levels_equiv(&levels[1..], &constructor_levels)
        };
        if !compatible {
            return Ok(None);
        }
        let Some(rule) = recursor
            .rules
            .iter()
            .find(|rule| rule.ctor == constructor_name)
            .cloned()
        else {
            return Ok(None);
        };
        if rule.nfields as usize != fields.len() {
            return Ok(None);
        }
        let mut result = self.instantiate_params(&rule.rhs, &recursor.base.level_params, levels)?;
        let prefix = recursor_prefix(recursor)?;
        for argument in arguments.iter().rev().take(prefix).chain(fields.iter()) {
            self.tick()?;
            result = Expr::app(result, argument.clone());
        }
        Ok(Some(result))
    }

    /// A restored auxiliary recursor consumes a specialized container such as
    /// `List (Tree α)`, not the main family's parameter telescope. Check its
    /// actual major type before firing an admitted rule for `List.cons`.
    fn source_nested_major_matches(
        &mut self,
        recursor: &RecursorVal,
        levels: &[Level],
        arguments: &[Expr],
        constructor: &fln_env::constants::ConstructorVal,
        constructor_levels: &[Level],
        constructor_arguments: &[Expr],
    ) -> Result<bool, NatDefinitionElabError> {
        let major = recursor_major(recursor)?;
        if major >= arguments.len() {
            return Ok(false);
        }
        let mut telescope =
            self.instantiate_params(&recursor.base.type_, &recursor.base.level_params, levels)?;
        for argument in arguments.iter().rev().take(major) {
            self.tick()?;
            let ExprNode::ForallE { body, .. } = telescope.node() else {
                return Ok(false);
            };
            telescope = self.substitute(body, argument)?;
        }
        let ExprNode::ForallE { binder_type, .. } = telescope.node() else {
            return Ok(false);
        };
        let mut result = self.instantiate_params(
            &constructor.base.type_,
            &constructor.base.level_params,
            constructor_levels,
        )?;
        for argument in constructor_arguments.iter().rev() {
            self.tick()?;
            let ExprNode::ForallE { body, .. } = result.node() else {
                return Ok(false);
            };
            result = self.substitute(body, argument)?;
        }
        Ok(result == *binder_type
            || (!result.has_loose_bvars()
                && !binder_type.has_loose_bvars()
                && self.coercion_kernel_eq(result, binder_type.clone())?))
    }
}

/// The leading lambdas of a definition's value: the parameters its unfolding takes.
fn lambda_count(value: &Expr) -> usize {
    let mut count = 0;
    let mut body = value;
    while let ExprNode::Lam { body: inner, .. } = body.node() {
        count += 1;
        body = inner;
    }
    count
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::expr::NatLit;
    use fln_core::outcome::Outcome;
    use fln_env::environment::DeclarationBudget;
    use fln_env::pmap::CollisionBudget;
    use fln_kernel::capability::{Published, admit};
    use fln_kernel::council::{Council, CouncilOutcome, convene};

    fn environment() -> Environment {
        let budget = Budget::for_stack_bytes(2 * 1024 * 1024);
        let mut env = Environment::new();
        for declaration in [
            crate::seed::nat_inductive_seed_declaration(),
            crate::seed::bool_seed_declaration(),
        ] {
            let Outcome::Complete(admitted) = admit(&env, declaration, budget) else {
                panic!("kernel nonanswer");
            };
            let CouncilOutcome::Agreed(checked) = convene(&Council::nobody_was_asked(), admitted)
            else {
                panic!("kernel rejection");
            };
            let Outcome::Complete(Published::BlockCommitted(publication)) = checked.publish(
                DeclarationBudget::default(),
                CollisionBudget::default(),
                None,
            ) else {
                panic!("publication refused");
            };
            env = publication.environment;
        }
        env
    }
    fn bool_() -> Expr {
        Expr::const_(Name::from_components(["Bool"]), Vec::new())
    }
    fn truth() -> Expr {
        Expr::const_(Name::from_components(["Bool", "true"]), Vec::new())
    }
    fn select(major: Expr) -> Expr {
        let motive = Expr::lam(Name::anonymous(), bool_(), bool_(), BinderInfo::Default);
        let mut expr = Expr::const_(Name::from_components(["Bool", "rec"]), vec![Level::one()]);
        for value in [
            motive,
            Expr::const_(Name::from_components(["Bool", "false"]), Vec::new()),
            truth(),
            major,
        ] {
            expr = Expr::app(expr, value);
        }
        expr
    }

    #[test]
    fn source_nested_auxiliary_iota_checks_the_instantiated_container_type() {
        use crate::inductive::{ConstructorSpec, InductiveSpec};
        use crate::records::{RecordBudget, fresh, fv};

        fn publish(env: &Environment, declaration: Declaration) -> Environment {
            let Outcome::Complete(admitted) = admit(env, declaration, Budget::DEFAULT) else {
                panic!("nested reduction fixture must reach a kernel verdict");
            };
            let CouncilOutcome::Agreed(checked) = convene(&Council::nobody_was_asked(), admitted)
            else {
                panic!("nested reduction fixture must be admitted");
            };
            let Outcome::Complete(Published::BlockCommitted(publication)) = checked.publish(
                DeclarationBudget::default(),
                CollisionBudget::default(),
                None,
            ) else {
                panic!("nested reduction fixture must publish");
            };
            publication.environment
        }
        let option_name = Name::from_components(["Option"]);
        let option = crate::seed::source_seed_declarations_iter()
            .find(|declaration| {
                matches!(declaration, Declaration::Inductive(block)
                    if block.types.iter().any(|family| family.base.name == option_name))
            })
            .expect("the seed includes the ordinary Option family");
        let env = publish(&environment(), option);
        let mut used = std::collections::HashSet::new();
        let universe = Level::param(Name::from_components(["u"]));
        let alpha = fresh(
            &mut used,
            "A",
            Expr::sort(universe.clone().succ().unwrap()),
            BinderInfo::Default,
        );
        let tree = Expr::app(
            Expr::const_(
                Name::from_components(["ReductionTree"]),
                vec![universe.clone()],
            ),
            fv(&alpha),
        );
        let value = fresh(&mut used, "value", fv(&alpha), BinderInfo::Default);
        let children = fresh(
            &mut used,
            "child",
            Expr::app(
                Expr::const_(option_name.clone(), vec![universe.clone()]),
                tree,
            ),
            BinderInfo::Default,
        );
        let declaration = crate::inductive::nested_inductive_declaration(
            &env,
            &[InductiveSpec {
                name: Name::from_components(["ReductionTree"]),
                level_params: vec![Name::from_components(["u"])],
                parameters: vec![alpha],
                indices: Vec::new(),
                constructors: vec![
                    ConstructorSpec {
                        name: Name::from_components(["leaf"]),
                        fields: vec![value],
                        result_indices: Vec::new(),
                    },
                    ConstructorSpec {
                        name: Name::from_components(["child"]),
                        fields: vec![children],
                        result_indices: Vec::new(),
                    },
                ],
                result_level: universe.succ().unwrap(),
            }],
            RecordBudget::default(),
            &[vec![Vec::new(), Vec::new()]],
        )
        .unwrap()
        .expect("Option creates a nested auxiliary");
        let env = publish(&env, declaration);
        let tree_of = |element| {
            Expr::app(
                Expr::const_(
                    Name::from_components(["ReductionTree"]),
                    vec![Level::zero()],
                ),
                element,
            )
        };
        let option_of = |element| {
            Expr::app(
                Expr::const_(option_name.clone(), vec![Level::zero()]),
                element,
            )
        };
        let lambda = |domain, body| Expr::lam(Name::anonymous(), domain, body, BinderInfo::Default);
        let nat = nat_const();
        let tree_nat = tree_of(nat.clone());
        let prefix = [
            nat.clone(),
            lambda(tree_nat.clone(), nat.clone()),
            lambda(option_of(tree_nat.clone()), nat.clone()),
            lambda(nat.clone(), Expr::bvar(0).unwrap()),
            lambda(
                option_of(tree_nat.clone()),
                lambda(nat.clone(), Expr::bvar(0).unwrap()),
            ),
            Expr::lit(Literal::Nat(NatLit::from_u64(0))),
            lambda(
                tree_nat.clone(),
                lambda(nat.clone(), Expr::bvar(0).unwrap()),
            ),
        ];
        let apply = |major| {
            prefix.iter().cloned().chain([major]).fold(
                Expr::const_(
                    Name::from_components(["ReductionTree", "rec_1"]),
                    vec![Level::one(), Level::zero()],
                ),
                Expr::app,
            )
        };
        let leaf = |element, value| {
            [element, value].into_iter().fold(
                Expr::const_(
                    Name::from_components(["ReductionTree", "leaf"]),
                    vec![Level::zero()],
                ),
                Expr::app,
            )
        };
        let some = |element, value| {
            [element, value].into_iter().fold(
                Expr::const_(
                    Name::from_components(["Option", "some"]),
                    vec![Level::zero()],
                ),
                Expr::app,
            )
        };
        let answer = Expr::lit(Literal::Nat(NatLit::from_u64(42)));
        let input = apply(some(tree_nat, leaf(nat.clone(), answer.clone())));
        let declaration = Declaration::Defn(DefinitionVal {
            base: fln_env::constants::ConstantVal {
                name: Name::from_components(["validNestedReduction"]),
                level_params: Vec::new(),
                type_: nat,
            },
            value: input.clone(),
            hints: fln_env::constants::ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: vec![Name::from_components(["validNestedReduction"])],
        });
        let Outcome::Complete(verdict) = fln_kernel::check(&env, &declaration, Budget::DEFAULT)
        else {
            panic!("the valid auxiliary application must reach a verdict");
        };
        assert!(verdict.is_accepted(), "{verdict:?}");
        let mut context = Context::new(&env, Budget::DEFAULT);
        assert_eq!(context.whnf(&input).unwrap(), answer);
        let budget = UnificationBudget::new(Budget::DEFAULT);
        let locals = context.txn.lctx.clone();
        assert_eq!(
            context.txn.whnf_with(&input, &locals, budget).unwrap(),
            answer
        );
        // Container parameters can be definitionally equal without having the
        // same syntax. The unifier's guard must reduce on its existing heap
        // machine, rather than recurse into another solver or assign holes.
        let alias = Expr::let_e(
            Name::from_components(["A"]),
            Expr::sort(Level::one()),
            nat_const(),
            Expr::bvar(0).unwrap(),
            false,
        );
        let convertible = apply(some(tree_of(alias.clone()), leaf(alias, answer.clone())));
        assert_eq!(context.whnf(&convertible).unwrap(), answer);
        assert_eq!(
            context
                .txn
                .whnf_with(&convertible, &locals, budget)
                .unwrap(),
            answer
        );
        for wrong in [
            apply(some(bool_(), truth())),
            apply(some(tree_of(bool_()), leaf(bool_(), truth()))),
        ] {
            assert_eq!(context.whnf(&wrong).unwrap(), wrong);
            assert_eq!(
                context.txn.whnf_with(&wrong, &locals, budget).unwrap(),
                wrong
            );
        }
        let unknown = context.hole(Expr::sort(Level::one())).unwrap();
        let child = context.hole(tree_of(unknown.clone())).unwrap();
        let blocked = apply(some(tree_of(unknown), child));
        let metavariables = context.txn.mvars.clone();
        let universes = context.txn.universes.clone();
        assert_eq!(context.whnf(&blocked).unwrap(), blocked);
        assert_eq!(
            context.txn.whnf_with(&blocked, &locals, budget).unwrap(),
            blocked
        );
        assert_eq!(context.txn.mvars, metavariables);
        assert_eq!(context.txn.universes, universes);
        assert_eq!(context.txn.env, env);
    }

    #[test]
    fn source_ascriptions_do_not_enable_disabled_beta_reduction() {
        let env = environment();
        let mut ctx = Context::new(&env, Budget::DEFAULT);
        let identity = Expr::lam(
            Name::anonymous(),
            bool_(),
            Expr::bvar(0).unwrap(),
            BinderInfo::Default,
        );
        let function_type =
            Expr::forall_e(Name::anonymous(), bool_(), bool_(), BinderInfo::Default);
        let ascription = Expr::let_e(
            Name::anonymous(),
            function_type.clone(),
            identity.clone(),
            Expr::bvar(0).unwrap(),
            false,
        );
        let input = Expr::app(ascription.clone(), truth());
        ctx.simp_reductions = Some(SimpReductionConfig {
            beta: false,
            ..Default::default()
        });
        assert_eq!(
            ctx.with_simp_reduction_config(|this| {
                this.whnf_with_transparency(&input, UnificationTransparency::None, false)
            })
            .unwrap(),
            Expr::app(identity, truth())
        );
        // A genuine let still exposes a function, including through an erased
        // annotation. Preserve that step's permission to consume its arguments.
        let named_let = Expr::app(
            Expr::let_e(
                Name::from_components(["function"]),
                function_type,
                ascription,
                Expr::bvar(0).unwrap(),
                false,
            ),
            truth(),
        );
        assert_eq!(
            ctx.with_simp_reduction_config(|this| {
                this.whnf_with_transparency(&named_let, UnificationTransparency::None, false)
            })
            .unwrap(),
            truth()
        );
        ctx.simp_reductions = Some(SimpReductionConfig::default());
        assert_eq!(
            ctx.with_simp_reduction_config(|this| {
                this.whnf_with_transparency(&input, UnificationTransparency::None, false)
            })
            .unwrap(),
            truth()
        );
    }

    #[test]
    fn source_iota_budget_exhaustion_is_typed_and_does_not_publish_state() {
        let env = environment();
        let input = select(select(truth()));
        let mut control = Context::new(&env, Budget::DEFAULT);
        assert_eq!(control.whnf(&input).unwrap(), truth());
        let spent = control.txn.budget.heartbeats_consumed;
        let mut limited = Context::new(&env, Budget::DEFAULT);
        limited.txn.budget.max_heartbeats = spent - 1;
        assert!(matches!(
            limited.whnf(&input),
            Err(NatDefinitionElabError::Inference(
                SourceInferenceError::ResourceLimit
            ))
        ));
        assert_eq!(limited.txn.env, env);
        assert!(limited.txn.mvars.is_empty());
        assert_eq!(
            Context::new(&env, Budget::DEFAULT).whnf(&input).unwrap(),
            truth()
        );
    }
    #[test]
    fn variable_and_foreign_constructor_majors_stay_stuck() {
        let env = environment();
        let mut ctx = Context::new(&env, Budget::DEFAULT);
        let local = FVarId(Name::from_components(["flag"]));
        ctx.txn
            .lctx
            .add_param(local.clone(), local.0.clone(), bool_(), BinderInfo::Default);
        for major in [
            Expr::fvar(local),
            Expr::const_(Name::from_components(["Nat", "zero"]), Vec::new()),
            Expr::lit(Literal::Nat(NatLit::from_u64(0))),
        ] {
            let input = select(major);
            assert_eq!(ctx.whnf(&input).unwrap(), input);
        }
    }
    #[test]
    fn recursor_normalization_respects_local_let_unfolding_policy() {
        let env = environment();
        let mut ctx = Context::new(&env, Budget::DEFAULT);
        let local = FVarId(Name::from_components(["flag"]));
        ctx.txn
            .lctx
            .add_let(local.clone(), local.0.clone(), bool_(), truth());
        let input = select(Expr::fvar(local));
        assert_eq!(
            ctx.whnf_with_transparency(&input, UnificationTransparency::None, false)
                .unwrap(),
            input
        );
        assert_eq!(
            ctx.whnf_with_transparency(&input, UnificationTransparency::None, true)
                .unwrap(),
            truth()
        );
    }
    #[test]
    fn deeply_nested_recursors_use_heap_continuations() {
        let env = environment();
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(move || {
                let mut input = truth();
                for _ in 0..10_000 {
                    input = select(input);
                }
                let mut ctx = Context::new(&env, Budget::for_stack_bytes(64 * 1024));
                assert_eq!(ctx.whnf(&input).unwrap(), truth());
            })
            .unwrap()
            .join()
            .unwrap();
    }

    fn conversion_environment() -> Environment {
        let budget = Budget::for_stack_bytes(2 * 1024 * 1024);
        let mut env = environment();
        for source in [
            "def Identity (A : Type) : Type := A",
            "def Forget (A : Type) : Type := Nat",
            "def Grow (A : Type) : Type := Nat -> A",
        ] {
            let checked = crate::check_definition_source(source.as_bytes(), &env, budget).unwrap();
            let Outcome::Complete(admitted) = admit(&env, checked.declaration, budget) else {
                panic!("alias admission nonanswer");
            };
            let CouncilOutcome::Agreed(checked) = convene(&Council::nobody_was_asked(), admitted)
            else {
                panic!("alias admission refused");
            };
            let Outcome::Complete(Published::Committed(
                fln_env::environment::DeclarationCommitted::Published(publication),
            )) = checked.publish(
                DeclarationBudget::default(),
                CollisionBudget::default(),
                None,
            )
            else {
                panic!("alias publication refused");
            };
            env = publication.environment;
        }
        env
    }

    fn alias(name: &str, argument: Expr) -> Expr {
        Expr::app(
            Expr::const_(Name::from_components([name]), vec![]),
            argument,
        )
    }

    #[test]
    fn source_typing_can_reduce_apparent_occurs_cycles_without_assigning_reflexive_holes() {
        let env = conversion_environment();
        for reversed in [false, true] {
            let mut ctx = Context::new(&env, Budget::DEFAULT);
            let hole = ctx.hole(Expr::sort(Level::one())).unwrap();
            let rhs = alias("Identity", hole.clone());
            let pair = if reversed {
                (rhs, hole.clone())
            } else {
                (hole.clone(), rhs)
            };
            ctx.unify_source_batch(&[pair], true).unwrap();
            assert!(ctx.txn.mvars.assignments().is_empty());
            assert_eq!(ctx.instantiate(&hole).unwrap(), hole);

            // Erasing the recursive occurrence must instead infer Nat, and the
            // ordinary assignment barrier must validate that concrete type.
            let rhs = alias("Forget", alias("Identity", hole.clone()));
            ctx.unify_source_batch(&[(hole.clone(), rhs)], true)
                .unwrap();
            assert_eq!(ctx.instantiate(&hole).unwrap(), nat_const());
            assert_eq!(ctx.txn.env, env);
        }
    }

    #[test]
    fn a_true_occurs_cycle_still_refuses_the_whole_source_typing_batch() {
        let env = conversion_environment();
        let mut ctx = Context::new(&env, Budget::DEFAULT);
        let first = ctx.hole(Expr::sort(Level::one())).unwrap();
        let cyclic = ctx.hole(Expr::sort(Level::one())).unwrap();
        let before = ctx.txn.clone();
        let error = ctx
            .unify_source_batch(
                &[
                    (first, nat_const()),
                    (cyclic.clone(), alias("Grow", alias("Identity", cyclic))),
                ],
                true,
            )
            .unwrap_err();
        assert!(matches!(
            error,
            UnificationError::Metavariable(MetavarError::OccursCheckFailed { .. })
        ));
        assert_eq!(ctx.txn.mvars, before.mvars);
        assert_eq!(ctx.txn.universes, before.universes);
        assert_eq!(ctx.txn.env, before.env);
        assert!(ctx.txn.budget.heartbeats_consumed > before.budget.heartbeats_consumed);
    }

    #[test]
    fn source_occurs_retry_never_widens_selection_or_turns_exhaustion_into_success() {
        let env = conversion_environment();
        let mut selection = Context::new(&env, Budget::DEFAULT);
        let hole = selection.hole(Expr::sort(Level::one())).unwrap();
        selection.equations.push(SourceEquation::selection(
            hole.clone(),
            alias("Identity", hole),
        ));
        let before = selection.txn.clone();
        assert!(matches!(
            selection.flush(true),
            Err(NatDefinitionElabError::Inference(
                SourceInferenceError::Unification(_)
            ))
        ));
        assert_eq!(selection.txn.mvars, before.mvars);
        assert_eq!(selection.equations.len(), 1);

        let mut limited = Context::new(&env, Budget::DEFAULT);
        let hole = limited.hole(Expr::sort(Level::one())).unwrap();
        let before = limited.txn.mvars.clone();
        limited.txn.budget.max_heartbeats = limited.txn.budget.heartbeats_consumed;
        assert!(matches!(
            limited.unify_source_batch(&[(hole.clone(), alias("Forget", hole))], true),
            Err(UnificationError::HeartbeatLimit)
        ));
        assert_eq!(limited.txn.mvars, before);
        assert_eq!(limited.txn.env, env);
    }
}

#[cfg(test)]
mod source_k_tests {
    use super::*;
    use fln_core::expr::NatLit;
    use fln_core::outcome::Outcome;
    use fln_env::environment::DeclarationBudget;
    use fln_env::pmap::CollisionBudget;
    use fln_kernel::capability::{Published, admit};
    use fln_kernel::council::{Council, CouncilOutcome, convene};

    pub(super) fn environment() -> Environment {
        let budget = Budget::for_stack_bytes(1024 * 1024);
        let env = crate::seed::bootstrap_nat_environment(budget).unwrap();
        let declaration = crate::seed::equality::eq_seed_declaration();
        let Outcome::Complete(admitted) = admit(&env, declaration, budget) else {
            panic!("Eq admission");
        };
        let CouncilOutcome::Agreed(checked) = convene(&Council::nobody_was_asked(), admitted)
        else {
            panic!("Eq checking");
        };
        let Outcome::Complete(Published::BlockCommitted(publication)) = checked.publish(
            DeclarationBudget::default(),
            CollisionBudget::default(),
            None,
        ) else {
            panic!("Eq publication");
        };
        publication.environment
    }
    pub(super) fn nat() -> Expr {
        Expr::const_(Name::from_components(["Nat"]), vec![])
    }
    pub(super) fn number(value: u64) -> Expr {
        Expr::lit(Literal::Nat(NatLit::from_u64(value)))
    }
    pub(super) fn cast(left: Expr, right: Expr, value: Expr) -> Expr {
        let equality = [nat(), left.clone(), Expr::bvar(0).unwrap()]
            .into_iter()
            .fold(
                Expr::const_(Name::from_components(["Eq"]), vec![Level::one()]),
                Expr::app,
            );
        let motive = Expr::lam(
            Name::anonymous(),
            nat(),
            Expr::lam(Name::anonymous(), equality, nat(), BinderInfo::Default),
            BinderInfo::Default,
        );
        [
            nat(),
            left,
            motive,
            value,
            right,
            Expr::fvar(FVarId(Name::from_components(["unknown_evidence"]))),
        ]
        .into_iter()
        .fold(
            Expr::const_(
                Name::from_components(["Eq", "rec"]),
                vec![Level::one(), Level::one()],
            ),
            Expr::app,
        )
    }
    #[test]
    fn source_k_reduction_requires_the_actual_endpoint_equation() {
        let env = environment();
        let mut context = Context::new(&env, Budget::DEFAULT);
        assert_eq!(
            context
                .whnf(&cast(number(7), number(7), number(9)))
                .unwrap(),
            number(9)
        );
        let different = cast(number(7), number(8), number(9));
        assert_eq!(context.whnf(&different).unwrap(), different);
    }
    #[test]
    fn source_k_telescope_substitution_preserves_all_external_binders() {
        let env = environment();
        for left in 0..5 {
            for right in 0..5 {
                let mut context = Context::new(&env, Budget::DEFAULT);
                let input = cast(
                    Expr::bvar(left).unwrap(),
                    Expr::bvar(right).unwrap(),
                    number(9),
                );
                let result = context.whnf(&input).unwrap();
                assert_eq!(result == number(9), left == right);
            }
        }
    }
    #[test]
    fn source_k_budget_failure_restores_no_semantic_state_and_can_recover() {
        let env = environment();
        let mut context = Context::new(&env, Budget::DEFAULT);
        let input = cast(number(7), number(7), number(9));
        context.txn.budget.max_heartbeats = 1;
        let before = context.txn.env.clone();
        assert!(matches!(
            context.whnf(&input),
            Err(NatDefinitionElabError::Inference(
                SourceInferenceError::ResourceLimit
            ))
        ));
        assert_eq!(context.txn.env, before);
        context.txn.budget.max_heartbeats = 200_000;
        assert_eq!(context.whnf(&input).unwrap(), number(9));
    }
    #[test]
    fn source_k_chains_use_the_heap_reduction_worklist() {
        // Only the reduction is the subject of the 64 KiB stack. The environment (the
        // seed's kernel admission) is built on this test's own thread: built inside, the
        // test overflowed whenever it ran before anything else in the binary, aborting
        // every other lib test of that run.
        let env = environment();
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(move || {
                let mut context = Context::new(&env, Budget::for_stack_bytes(64 * 1024));
                context.txn.budget.max_heartbeats = 5_000_000;
                let mut input = number(9);
                for _ in 0..512 {
                    input = cast(number(7), number(7), input);
                }
                assert_eq!(context.whnf(&input).unwrap(), number(9));
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
