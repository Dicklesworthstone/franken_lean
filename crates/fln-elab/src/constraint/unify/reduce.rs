//! Metered beta/delta/zeta/iota reduction for native unification.
//!
//! Eliminator majors use heap continuations rather than recursive calls. Only
//! registered, safe single/mutual/nested-family recursors and initialized quotient
//! primitives reduce. A blocked major is rebuilt once; it is never re-entered in a loop.
//! This module has no declaration-publication authority. Assignment validation
//! and all-or-nothing publication remain in the parent solver.
mod k;
mod memo;
mod nat;
mod quotient;
mod string;

use super::*;
use fln_env::constants::RecursorVal;
pub(super) use nat::ClassOffset;

type CasesOnCall<'b> = (Name, &'b Expr, Vec<&'b Expr>);

struct DeltaCandidate {
    name: Name,
    parameters: Vec<Name>,
    levels: Vec<Level>,
    value: Expr,
    arguments: Vec<Expr>,
    hints: ReducibilityHints,
    reducible: bool,
    smart_step: Option<Expr>,
}

enum Continuation {
    KLeft {
        comparison: Box<k::Comparison>,
        right: Expr,
    },
    KRight {
        comparison: Box<k::Comparison>,
        left: Expr,
    },
    Remember {
        subject: Expr,
    },
    Nat {
        head: Expr,
        arguments: Vec<Expr>,
        operation: nat::NatOperation,
        values: Vec<fln_core::expr::NatLit>,
    },
    Quotient {
        head: Expr,
        arguments: Vec<Expr>,
        major: usize,
    },
    Projection {
        structure: Name,
        index: u64,
        arguments: Vec<Expr>,
        expanded_literal: bool,
        transparency: UnificationTransparency,
    },
    ClassProjection {
        head: Expr,
        arguments: Vec<Expr>,
        projection: crate::records::projection::ClassProjection,
        transparency: UnificationTransparency,
        fallback_unfold: bool,
    },
    Recursor {
        head: Expr,
        recursor: Box<RecursorVal>,
        arguments: Vec<Expr>,
        prefix: usize,
        major: usize,
        expanded_literal: bool,
    },
}

fn count(value: u32) -> Result<usize, UnificationError> {
    usize::try_from(value).map_err(|_| UnificationError::ExpressionScope)
}

pub(super) fn recursor_positions(
    recursor: &RecursorVal,
) -> Result<(usize, usize), UnificationError> {
    let parameters = count(recursor.num_params)?;
    let motives = count(recursor.num_motives)?;
    let minors = count(recursor.num_minors)?;
    let prefix = parameters
        .checked_add(motives)
        .and_then(|n| n.checked_add(minors))
        .ok_or(UnificationError::ExpressionScope)?;
    let major = prefix
        .checked_add(count(recursor.num_indices)?)
        .ok_or(UnificationError::ExpressionScope)?;
    Ok((prefix, major))
}

impl Engine<'_> {
    pub(super) fn whnf(
        &mut self,
        expr: &Expr,
        locals: &LocalContext,
    ) -> Result<Expr, UnificationError> {
        self.whnf_with_lazy_outer_delta(expr, locals, false)
    }

    pub(super) fn whnf_for_comparison(
        &mut self,
        expr: &Expr,
        locals: &LocalContext,
    ) -> Result<Expr, UnificationError> {
        let lazy_delta = self.budget.transparency == UnificationTransparency::Default;
        self.whnf_with_delta_policies(expr, locals, lazy_delta, lazy_delta)
    }

    pub(super) fn whnf_with_lazy_outer_delta(
        &mut self,
        expr: &Expr,
        locals: &LocalContext,
        lazy_outer_delta: bool,
    ) -> Result<Expr, UnificationError> {
        self.whnf_with_delta_policies(expr, locals, lazy_outer_delta, false)
    }

    fn whnf_with_delta_policies(
        &mut self,
        expr: &Expr,
        locals: &LocalContext,
        lazy_outer_delta: bool,
        lazy_projection_delta: bool,
    ) -> Result<Expr, UnificationError> {
        // Fast zero-allocation exit for terms already in WHNF: preserves exact
        // `allocation_identity()` and avoids allocating spines/memos or
        // rebuilding identical `Expr::app` chains.
        {
            let mut cur = expr;
            let mut arity = 0usize;
            while let ExprNode::App { f, .. } = cur.node() {
                self.meter.tick()?;
                arity += 1;
                cur = f;
            }
            let already_whnf = match cur.node() {
                ExprNode::Sort { .. }
                | ExprNode::Lit { .. }
                | ExprNode::ForallE { .. }
                | ExprNode::BVar { .. } => true,
                ExprNode::Lam { .. } => arity == 0 || !self.budget.beta,
                ExprNode::MVar { id } => !self.work.mvars.is_assigned(id),
                ExprNode::FVar { id } => {
                    !self.budget.zeta_delta
                        || locals.find(id).is_none_or(|local| local.value.is_none())
                }
                ExprNode::Const { name, .. } => {
                    // Never bypass `nat_operation` (`Nat.succ`, `Nat.add`, `Nat.sub`, ...),
                    // which reduces even when a `Nat.*` primitive is declared as an axiom.
                    let maybe_nat_op = arity > 0
                        && (self.matcher_unfold
                            || self.budget.transparency >= UnificationTransparency::Implicit)
                        && matches!(
                            name.parent().leaf_view(),
                            fln_core::name::LeafView::Str("Nat")
                        )
                        && name.parent().parent().is_anonymous();
                    if maybe_nat_op {
                        false
                    } else {
                        match self.work.env.find(name) {
                            Some(
                                ConstantInfo::Induct(_)
                                | ConstantInfo::Axiom(_)
                                | ConstantInfo::Opaque(_)
                                | ConstantInfo::Thm(_)
                                | ConstantInfo::Ctor(_),
                            )
                            | None => true,
                            Some(ConstantInfo::Defn(definition)) => {
                                let matcher_candidate = arity > 0
                                    && self.budget.iota
                                    && self.budget.beta
                                    && self.budget.transparency < UnificationTransparency::Default
                                    && definition.safety == DefinitionSafety::Safe
                                    && crate::source::matcher::journal::matcher_shaped(name);
                                let aux_rec_candidate = arity > 0
                                    && self.budget.iota
                                    && self.budget.beta
                                    && self.budget.transparency < UnificationTransparency::Default
                                    && definition.safety == DefinitionSafety::Safe
                                    && matches!(
                                        name.leaf_view(),
                                        fln_core::name::LeafView::Str("casesOn" | "recOn")
                                    )
                                    && matches!(
                                        self.work.env.find(&name.parent()),
                                        Some(ConstantInfo::Induct(family))
                                            if !family.is_unsafe
                                                && family.all.len() == 1
                                                && family.num_nested == 0
                                    );
                                let unfold_at_matcher = self.matcher_unfold
                                    && definition.safety == DefinitionSafety::Safe
                                    && crate::source::can_unfold_at_matcher(name);
                                !matcher_candidate
                                    && !aux_rec_candidate
                                    && !unfold_at_matcher
                                    && (lazy_outer_delta
                                        || (!self.budget.transparency.projects_instances()
                                            && (definition.safety != DefinitionSafety::Safe
                                                || !self
                                                    .budget
                                                    .transparency
                                                    .can_unfold(
                                                        &self.work.env,
                                                        name,
                                                        definition.hints,
                                                    )
                                                    .map_err(UnificationError::Reducibility)?)))
                            }
                            _ => false,
                        }
                    }
                }
                _ => false,
            };
            if already_whnf {
                self.meter.tick()?;
                return Ok(expr.clone());
            }
        }
        if let Some(cached) = self.lookup_ground_whnf_top(
            expr,
            locals,
            self.budget.transparency,
            lazy_outer_delta,
            lazy_projection_delta,
        )? {
            self.meter.tick()?;
            return Ok(cached);
        }
        let mut head = expr.clone();
        let mut args = Vec::new();
        let mut continuations = Vec::new();
        // Locals, environment and assignments stay fixed. Projection receivers
        // can use instances transparency, so isolate demands at that policy.
        let mut transparency = self.budget.transparency;
        let mut memo = memo::DemandMemo::default();
        let mut instance_memo = memo::DemandMemo::default();
        let mut complete = false;
        'reduce: loop {
            while !complete {
                self.meter.tick()?;
                match head.node() {
                    ExprNode::Proj {
                        struct_name,
                        idx,
                        expr,
                    } if self.budget.proj => {
                        let at_outer_proj = continuations.is_empty();
                        continuations.push(Continuation::Projection {
                            structure: struct_name.clone(),
                            index: *idx,
                            arguments: std::mem::take(&mut args),
                            expanded_literal: false,
                            transparency,
                        });
                        // `whnfCoreAtDefEq` uses `yesWithDeltaI`: preserve
                        // ordinary outer receiver definitions until projection
                        // comparison can infer an unknown record from the whole
                        // receiver. Nested demands (`Nat` operands, recursor or
                        // quotient majors) already require full projection
                        // reduction (e.g. `Nat.brecOn`'s `(Nat.brecOn.go ...).1`)
                        // and cannot be handled by `compare_projection_delta`'s
                        // `Proj`/`Proj` receiver alignment anyway.
                        if lazy_projection_delta
                            && at_outer_proj
                            && transparency > UnificationTransparency::Instances
                        {
                            transparency = UnificationTransparency::Instances;
                            std::mem::swap(&mut memo, &mut instance_memo);
                        }
                        (head, args, complete) = self.demand(
                            expr.clone(),
                            locals,
                            transparency,
                            lazy_outer_delta,
                            lazy_projection_delta,
                            &mut memo,
                            &mut continuations,
                        )?;
                    }
                    ExprNode::MData { expr, .. } => {
                        head = expr.clone();
                        head = self.apply_exposed_function(head, &mut args)?;
                    }
                    ExprNode::LetE {
                        value,
                        body,
                        non_dep,
                        ..
                    } if self.budget.zeta && (!non_dep || self.budget.zeta_have)
                        || self.budget.zeta_unused && !body.has_loose_bvars() =>
                    {
                        head = if body.has_loose_bvars() {
                            self.substitute(body, value)?
                        } else {
                            body.clone()
                        };
                        head = self.apply_exposed_function(head, &mut args)?;
                    }
                    ExprNode::App { f, a } => {
                        args.push(a.clone());
                        head = f.clone();
                    }
                    ExprNode::MVar { id } => {
                        if let Some(value) = self.work.mvars.get_assigned_expr(id) {
                            head = value.clone();
                            head = self.apply_exposed_function(head, &mut args)?;
                        } else {
                            break;
                        }
                    }
                    ExprNode::FVar { id } if self.budget.zeta_delta => {
                        if let Some(value) = locals.find(id).and_then(|local| local.value.as_ref())
                        {
                            head = value.clone();
                            head = self.apply_exposed_function(head, &mut args)?;
                        } else {
                            break;
                        }
                    }
                    ExprNode::Lam { body, .. } if self.budget.beta && !args.is_empty() => {
                        // Every binder the closed arguments reach, in one substitution.
                        let mut values = vec![args.pop().expect("nonempty application spine")];
                        let mut body = body;
                        while let ExprNode::Lam { body: inner, .. } = body.node()
                            && args
                                .last()
                                .is_some_and(|argument| !argument.has_loose_bvars())
                            && !values[0].has_loose_bvars()
                        {
                            self.meter.tick()?;
                            values.push(args.pop().expect("checked nonempty"));
                            body = inner;
                        }
                        head = match values.as_slice() {
                            [value] => self.substitute(body, value)?,
                            values => self.substitute_many(body, values)?,
                        };
                    }
                    ExprNode::Const { name, levels } => {
                        if let Some(operation) = self.nat_operation(&head, &mut args)? {
                            let operand = args.last().expect("validated Nat arity").clone();
                            continuations.push(Continuation::Nat {
                                head,
                                arguments: std::mem::take(&mut args),
                                operation,
                                values: Vec::new(),
                            });
                            (head, args, complete) = self.demand(
                                operand,
                                locals,
                                transparency,
                                lazy_outer_delta,
                                lazy_projection_delta,
                                &mut memo,
                                &mut continuations,
                            )?;
                            continue;
                        }
                        match self.work.env.find(name) {
                            Some(ConstantInfo::Defn(definition))
                                if transparency < UnificationTransparency::Default
                                    && self.budget.iota
                                    && self.budget.beta
                                    && definition.safety == DefinitionSafety::Safe
                                    && definition.base.level_params.len() == levels.len()
                                    && !args.is_empty()
                                    && crate::source::matcher::journal::matcher_shaped(name) =>
                            {
                                // `whnfCore` (`Lean/Meta/WHNF.lean:660`): reduce saturated
                                // matchers below default transparency (even when a matcher has
                                // `instanceReducible` status, such as `BitVec.sdiv.match_1`,
                                // at `.reducible` transparency in `rw`/`simp`), and keep
                                // stuck matchers folded without unfolding their case trees.
                                let def_owned = definition.clone();
                                let levels_owned = levels.clone();
                                if self.matcher_obviously_stuck_below_default(
                                    &def_owned,
                                    &args,
                                    locals,
                                    transparency,
                                )? {
                                    break;
                                }
                                if let Some(row) = self.lookup_matcher_row(&def_owned.base.name)?
                                    && args.len() >= row.arity()
                                    && let Some(reduced) = self.try_reduce_matcher(
                                        &def_owned,
                                        &levels_owned,
                                        &args,
                                        &row,
                                        locals,
                                        transparency,
                                    )?
                                {
                                    head = reduced;
                                    args.clear();
                                    continue;
                                }
                                break;
                            }
                            Some(ConstantInfo::Defn(definition))
                                if transparency < UnificationTransparency::Default
                                    && self.budget.iota
                                    && self.budget.beta
                                    && definition.safety == DefinitionSafety::Safe
                                    && definition.base.level_params.len() == levels.len()
                                    && matches!(
                                        name.leaf_view(),
                                        fln_core::name::LeafView::Str("casesOn" | "recOn")
                                    )
                                    && matches!(
                                        self.work.env.find(&name.parent()),
                                        Some(ConstantInfo::Induct(family))
                                            if !family.is_unsafe
                                                && family.all.len() == 1
                                                && family.num_nested == 0
                                    ) =>
                            {
                                // Mirror Lean 4's `WHNF.reduceRecMatcher?` (`WHNF.lean:970-973`,
                                // `isAuxDef`): reduce `I.casesOn` / `I.recOn` below default
                                // transparency (such as `Abbreviations` during `simp` matching)
                                // only when saturated and the major premise reduces to a
                                // constructor of `I` (or Nat literal); keep stuck applications
                                // folded as `I.casesOn`/`I.recOn` rather than exposing `I.rec`.
                                let parameters = definition.base.level_params.clone();
                                let value = definition.value.clone();
                                let ind_name = name.parent();
                                let Some(ConstantInfo::Induct(family)) =
                                    self.work.env.find(&ind_name).cloned()
                                else {
                                    break;
                                };
                                let major_idx = (family.num_params as usize)
                                    + 1
                                    + (family.num_indices as usize);
                                let minor_end = major_idx + 1 + family.ctors.len();
                                if args.len() < minor_end {
                                    break;
                                }
                                let major_rev_idx = args.len() - 1 - major_idx;
                                let major_arg = args[major_rev_idx].clone();
                                let saved_transparency = self.budget.transparency;
                                self.budget.transparency = transparency;
                                let major_whnf =
                                    self.whnf_with_delta_policies(&major_arg, locals, false, false);
                                self.budget.transparency = saved_transparency;
                                let mut major_whnf = major_whnf?;
                                if ind_name == Name::from_components(["Nat"]) {
                                    let mut mhead = &major_whnf;
                                    let mut margs = Vec::new();
                                    while let ExprNode::App { f, a } = mhead.node() {
                                        margs.push(a.clone());
                                        mhead = f;
                                    }
                                    if let Some((clean_head, clean_args)) =
                                        crate::source::cleanup_nat_offset_major_in_env(
                                            &self.work.env,
                                            mhead,
                                            &margs,
                                            || self.meter.tick(),
                                        )?
                                    {
                                        major_whnf =
                                            self.rebuild_application(clean_head, clean_args)?;
                                    }
                                }
                                let major_is_ctor = match major_whnf.node() {
                                    ExprNode::Lit {
                                        literal: fln_core::expr::Literal::Nat(_),
                                    } => ind_name == Name::from_components(["Nat"]),
                                    _ => {
                                        let mut mhead = &major_whnf;
                                        while let ExprNode::App { f, .. } = mhead.node() {
                                            mhead = f;
                                        }
                                        matches!(
                                            mhead.node(),
                                            ExprNode::Const {
                                                name: ctor_name,
                                                ..
                                            } if family.ctors.contains(ctor_name)
                                        )
                                    }
                                };
                                // Mirror Lean 4's `toCtorWhenStructure` (`WHNF.lean:179,245`):
                                // a 1-constructor, non-recursive, 0-index, non-Prop structure
                                // (such as `Fin`, `Prod`, `Subtype`) reduces via `singleton_candidate`
                                // even on a neutral major (e.g. `Fin.succ i` unfolding
                                // `Fin.casesOn ... i` at `Implicit` transparency). Require a
                                // synthesizable neutral major type so unassigned metavariables
                                // stay folded as `I.casesOn`.
                                let can_structure_eta = !major_is_ctor
                                    && family.ctors.len() == 1
                                    && !family.is_rec
                                    && !family.is_reflexive
                                    && family.num_indices == 0
                                    && {
                                        let mut sort = &family.base.type_;
                                        while let ExprNode::ForallE { body, .. } = sort.node() {
                                            sort = body;
                                        }
                                        let family_levels =
                                            if parameters == family.base.level_params {
                                                Some(levels.as_slice())
                                            } else if parameters.len()
                                                == family.base.level_params.len() + 1
                                                && parameters[1..] == family.base.level_params
                                            {
                                                Some(&levels[1..])
                                            } else {
                                                None
                                            };
                                        family_levels.is_some_and(|fl| {
                                            crate::universe::parameters::instantiate(
                                                || Ok::<(), UnificationError>(()),
                                                || UnificationError::ExpressionScope,
                                                sort,
                                                &family.base.level_params,
                                                fl,
                                            )
                                            .ok()
                                            .is_some_and(|inst| {
                                                matches!(
                                                    inst.node(),
                                                    ExprNode::Sort { level }
                                                        if level.is_never_zero()
                                                            || (!level.has_mvar()
                                                                && !level.is_always_zero())
                                                )
                                            })
                                        })
                                    }
                                    && self.neutral_major_type(&major_whnf, locals)?.is_some();
                                if !major_is_ctor && !can_structure_eta {
                                    break;
                                }
                                args[major_rev_idx] = major_whnf;
                                head = crate::universe::parameters::instantiate(
                                    || self.meter.node(),
                                    || UnificationError::ExpressionScope,
                                    &value,
                                    &parameters,
                                    levels,
                                )?;
                                head = self.apply_exposed_function(head, &mut args)?;
                            }
                            Some(ConstantInfo::Defn(definition))
                                if definition.safety == DefinitionSafety::Safe
                                    && definition.base.level_params.len() == levels.len()
                                    && (!lazy_outer_delta || !continuations.is_empty())
                                    && ((self.matcher_unfold
                                        && crate::source::can_unfold_at_matcher(name))
                                        || transparency
                                            .can_unfold(&self.work.env, name, definition.hints)
                                            .map_err(UnificationError::Reducibility)?) =>
                            {
                                // `backward.whnf.reducibleClassField` (`Lean/Meta/WHNF.lean:822-835`):
                                // unfolding a `@[reducible]` class field at `.reducible`
                                // (`Abbreviations`) transparency also reduces the exposed
                                // instance projection at `.instances` transparency (e.g.
                                // `stM m (StateT σ m) α ~> Prod α σ`), falling back to the
                                // unfolded `Expr::Proj` when the receiver is stuck.
                                if transparency == UnificationTransparency::Abbreviations
                                    && self.budget.proj
                                    && let Some(projection) =
                                        crate::records::projection::class_projection(
                                            &self.work.env,
                                            definition,
                                            || self.meter.node(),
                                        )?
                                    && args.len() > projection.parameters
                                    && self
                                        .projection_registry
                                        .read(&self.work.env)
                                        .map_err(UnificationError::InstanceRegistry)?
                                        .is_class(&projection.structure)
                                {
                                    let receiver =
                                        args[args.len() - projection.parameters - 1].clone();
                                    continuations.push(Continuation::ClassProjection {
                                        head,
                                        arguments: std::mem::take(&mut args),
                                        projection,
                                        transparency,
                                        fallback_unfold: true,
                                    });
                                    transparency = UnificationTransparency::Instances;
                                    std::mem::swap(&mut memo, &mut instance_memo);
                                    (head, args, complete) = self.demand(
                                        receiver,
                                        locals,
                                        transparency,
                                        lazy_outer_delta,
                                        lazy_projection_delta,
                                        &mut memo,
                                        &mut continuations,
                                    )?;
                                    continue;
                                }
                                let value = definition.value.clone();
                                let parameters = definition.base.level_params.clone();
                                if self.nat_op_has_pending_mvar(&head, &args)? {
                                    break;
                                }
                                // Unfolding `Nat.add` or `Nat.sub` takes its smart-unfolding step instead.
                                match self.nat_smart_step(&head, &args, locals)? {
                                    nat::NatSmartStep::Reduced(step) => {
                                        head = step;
                                        args.clear();
                                        continue;
                                    }
                                    nat::NatSmartStep::Folded => break,
                                    nat::NatSmartStep::Plain => {}
                                }
                                if transparency == self.budget.transparency
                                    && (self.is_stuck_matcher_application(
                                        name,
                                        &value,
                                        &args,
                                        locals,
                                        lazy_outer_delta,
                                        Some(&mut memo),
                                    )? || self.is_stuck_sunfold_application(
                                        name,
                                        &args,
                                        locals,
                                        lazy_outer_delta,
                                        Some(&mut memo),
                                    )?)
                                {
                                    break;
                                }
                                if value.has_fvar()
                                    || value.has_expr_mvar()
                                    || value.has_level_mvar()
                                {
                                    self.scan(&value)?;
                                } else if parameters.is_empty() {
                                    self.meter.node()?;
                                }
                                head = crate::universe::parameters::instantiate(
                                    || self.meter.node(),
                                    || UnificationError::ExpressionScope,
                                    &value,
                                    &parameters,
                                    levels,
                                )?;
                                head = self.apply_exposed_function(head, &mut args)?;
                            }
                            Some(ConstantInfo::Defn(definition))
                                if self.budget.proj
                                    && transparency.projects_instances()
                                    && definition.base.level_params.len() == levels.len()
                                    && (!lazy_outer_delta || !continuations.is_empty()) =>
                            {
                                // `WHNF.unfoldProjInst?`: the class field may be
                                // semireducible, but its receiver must project at
                                // instances transparency. A stuck receiver keeps
                                // the original named call, not a bare Expr::Proj.
                                let Some(projection) =
                                    crate::records::projection::class_projection(
                                        &self.work.env,
                                        definition,
                                        || self.meter.node(),
                                    )?
                                else {
                                    break;
                                };
                                if args.len() <= projection.parameters
                                    || crate::reducibility::table(&self.work.env)
                                        .map_err(UnificationError::Reducibility)?
                                        .status(name)
                                        == crate::reducibility::Reducibility::Irreducible
                                    || !self
                                        .projection_registry
                                        .read(&self.work.env)
                                        .map_err(UnificationError::InstanceRegistry)?
                                        .is_class(&projection.structure)
                                {
                                    break;
                                }
                                let receiver = args[args.len() - projection.parameters - 1].clone();
                                continuations.push(Continuation::ClassProjection {
                                    head,
                                    arguments: std::mem::take(&mut args),
                                    projection,
                                    transparency,
                                    fallback_unfold: false,
                                });
                                if transparency == UnificationTransparency::Implicit {
                                    transparency = UnificationTransparency::Instances;
                                    std::mem::swap(&mut memo, &mut instance_memo);
                                }
                                (head, args, complete) = self.demand(
                                    receiver,
                                    locals,
                                    transparency,
                                    lazy_outer_delta,
                                    lazy_projection_delta,
                                    &mut memo,
                                    &mut continuations,
                                )?;
                            }
                            Some(ConstantInfo::Quot(_)) if self.budget.iota => {
                                let Some(major) = self.quotient_major_index(&head, args.len())?
                                else {
                                    break;
                                };
                                let value = args[args.len() - major - 1].clone();
                                continuations.push(Continuation::Quotient {
                                    head,
                                    arguments: std::mem::take(&mut args),
                                    major,
                                });
                                (head, args, complete) = self.demand(
                                    value,
                                    locals,
                                    transparency,
                                    lazy_outer_delta,
                                    lazy_projection_delta,
                                    &mut memo,
                                    &mut continuations,
                                )?;
                            }
                            Some(ConstantInfo::Rec(recursor)) if self.budget.iota => {
                                // Iota is independent of delta transparency. Do not
                                // guess the layout of unsupported recursor families. A
                                // nested block's recursor has a motive per auxiliary
                                // family too, in the same layout; `iota` checks the family.
                                let Some(ConstantInfo::Induct(owner)) = recursor
                                    .all
                                    .first()
                                    .and_then(|name| self.work.env.find(name))
                                else {
                                    break;
                                };
                                if recursor.is_unsafe
                                    || recursor.all.is_empty()
                                    || Some(count(recursor.num_motives)?)
                                        != recursor.all.len().checked_add(count(owner.num_nested)?)
                                    || recursor.base.level_params.len() != levels.len()
                                {
                                    break;
                                }
                                let (prefix, major) = recursor_positions(recursor)?;
                                if major >= args.len() {
                                    break;
                                }
                                // Charge metadata before cloning its proportional
                                // arrays; rule bodies themselves remain shared.
                                for _ in &recursor.rules {
                                    self.meter.node()?;
                                }
                                for _ in &recursor.base.level_params {
                                    self.meter.node()?;
                                }
                                for _ in &recursor.all {
                                    self.meter.node()?;
                                }
                                let recursor = Box::new(recursor.clone());
                                let value = args[args.len() - major - 1].clone();
                                continuations.push(Continuation::Recursor {
                                    head,
                                    recursor,
                                    arguments: std::mem::take(&mut args),
                                    prefix,
                                    major,
                                    expanded_literal: false,
                                });
                                (head, args, complete) = self.demand(
                                    value,
                                    locals,
                                    transparency,
                                    lazy_outer_delta,
                                    lazy_projection_delta,
                                    &mut memo,
                                    &mut continuations,
                                )?;
                            }
                            _ => break,
                        }
                    }
                    _ => break,
                }
            }
            // Cache hits are already weak-head results, even when they are
            // stuck eliminators. Resume their consumer without re-entering them.
            complete = false;
            while let Some(continuation) = continuations.pop() {
                self.meter.tick()?;
                match continuation {
                    Continuation::KLeft { comparison, right } => {
                        let left = self.rebuild_application(head, args)?;
                        continuations.push(Continuation::KRight { comparison, left });
                        (head, args, complete) = self.demand(
                            right,
                            locals,
                            transparency,
                            lazy_outer_delta,
                            lazy_projection_delta,
                            &mut memo,
                            &mut continuations,
                        )?;
                        continue 'reduce;
                    }
                    Continuation::KRight {
                        mut comparison,
                        left,
                    } => {
                        let right = self.rebuild_application(head, args)?;
                        if !same_terms(&left, &right, &mut self.meter)? {
                            if let Some((left_type, right_type)) =
                                self.k_proof_irrelevance_types(&left, &right, locals)?
                            {
                                comparison.candidate.pending.push((left_type, right_type));
                            } else if let Some(literal) = self
                                .literal_constructor_equation(&left, &right)?
                                .or(self.literal_constructor_equation(&right, &left)?)
                            {
                                if let LiteralStep::Compare(left, right) = literal {
                                    comparison.candidate.pending.push((left, right));
                                }
                            } else {
                                match (left.node(), right.node()) {
                                    (
                                        ExprNode::App { f: lf, a: la },
                                        ExprNode::App { f: rf, a: ra },
                                    ) => {
                                        comparison.candidate.pending.push((la.clone(), ra.clone()));
                                        comparison.candidate.pending.push((lf.clone(), rf.clone()));
                                    }
                                    (
                                        ExprNode::Proj {
                                            struct_name: ls,
                                            idx: li,
                                            expr: le,
                                        },
                                        ExprNode::Proj {
                                            struct_name: rs,
                                            idx: ri,
                                            expr: re,
                                        },
                                    ) if ls == rs && li == ri => {
                                        comparison.candidate.pending.push((le.clone(), re.clone()));
                                    }
                                    _ => {
                                        // No index assignment, proof synthesis or
                                        // retry of this blocked eliminator. Resume
                                        // its outer consumer with the original
                                        // arguments and already reduced major.
                                        head = comparison.blocked_head;
                                        args = comparison.arguments;
                                        continue;
                                    }
                                }
                            }
                        }
                        (head, args, complete) = self.resume_k_comparison(
                            comparison,
                            locals,
                            transparency,
                            lazy_outer_delta,
                            lazy_projection_delta,
                            &mut memo,
                            &mut continuations,
                        )?;
                        continue 'reduce;
                    }
                    Continuation::Remember { subject } => {
                        memo.remember(subject.clone(), &head, &args, &mut self.meter)?;
                        if let Some(key) = self.ground_whnf_key(
                            &subject,
                            locals,
                            transparency,
                            lazy_outer_delta,
                            false,
                        )? {
                            self.remember_ground_whnf_demand(key, &head, &args);
                        }
                        if self.is_ctor_or_lit_head(&head)
                            && let Some(key) = self.ground_whnf_key(
                                &subject,
                                locals,
                                transparency,
                                !lazy_outer_delta,
                                false,
                            )?
                        {
                            self.remember_ground_whnf_demand(key, &head, &args);
                        }
                    }
                    Continuation::Nat {
                        head: operation_head,
                        arguments: mut outer,
                        operation,
                        mut values,
                    } => {
                        let operand = self.rebuild_application(head, args)?;
                        let position = outer.len() - values.len() - 1;
                        outer[position] = operand.clone();
                        if let Some(value) = self.nat_operand(&operand)? {
                            values.push(value);
                            if values.len() < operation.arity() {
                                head = outer[outer.len() - values.len() - 1].clone();
                                continuations.push(Continuation::Nat {
                                    head: operation_head,
                                    arguments: outer,
                                    operation,
                                    values,
                                });
                                (head, args, complete) = self.demand(
                                    head,
                                    locals,
                                    transparency,
                                    lazy_outer_delta,
                                    lazy_projection_delta,
                                    &mut memo,
                                    &mut continuations,
                                )?;
                                continue 'reduce;
                            }
                            if let Some(value) = self.evaluate_nat(operation, &values)? {
                                head = value;
                                outer.clear();
                                args = outer;
                                continue 'reduce;
                            }
                        }
                        // A nonliteral operand (or the pin's exponent guard)
                        // blocks this fold. Unwind once, just like blocked iota.
                        head = operation_head;
                        args = outer;
                    }
                    Continuation::Quotient {
                        head: eliminator,
                        arguments: mut outer,
                        major,
                    } => {
                        if let Some(result) =
                            self.quotient_step(&eliminator, &outer, &head, &args)?
                        {
                            // Preserve applications of a function-valued result.
                            outer.truncate(outer.len() - major - 1);
                            head = result;
                            args = outer;
                            continue 'reduce;
                        }
                        let position = outer.len() - major - 1;
                        outer[position] = self.rebuild_application(head, args)?;
                        head = eliminator;
                        args = outer;
                    }
                    Continuation::Projection {
                        structure,
                        index,
                        arguments: outer,
                        expanded_literal,
                        transparency: caller,
                    } => {
                        if !expanded_literal
                            && args.is_empty()
                            && let Some(expanded) = self.string_literal_constructor(&head)?
                        {
                            continuations.push(Continuation::Projection {
                                structure,
                                index,
                                arguments: outer,
                                expanded_literal: true,
                                transparency: caller,
                            });
                            head = expanded;
                            continue 'reduce;
                        }
                        if caller != transparency {
                            transparency = caller;
                            std::mem::swap(&mut memo, &mut instance_memo);
                        }
                        if let Some(field) = crate::records::constructor_field(
                            &self.work.env,
                            &structure,
                            index,
                            &head,
                            &args,
                        ) {
                            head = field;
                            args = outer;
                            head = self.apply_exposed_function(head, &mut args)?;
                            continue 'reduce;
                        }
                        head = self.rebuild_application(head, args)?;
                        head = Expr::proj(structure, index, head);
                        args = outer;
                    }
                    Continuation::ClassProjection {
                        head: projection_head,
                        arguments: mut outer,
                        projection,
                        transparency: caller,
                        fallback_unfold,
                    } => {
                        if caller != transparency {
                            transparency = caller;
                            std::mem::swap(&mut memo, &mut instance_memo);
                        }
                        if let Some(field) = crate::records::constructor_field(
                            &self.work.env,
                            &projection.structure,
                            projection.index,
                            &head,
                            &args,
                        ) {
                            outer.truncate(outer.len() - projection.parameters - 1);
                            head = field;
                            args = outer;
                            head = self.apply_exposed_function(head, &mut args)?;
                            continue 'reduce;
                        }
                        if fallback_unfold {
                            let receiver = outer[outer.len() - projection.parameters - 1].clone();
                            outer.truncate(outer.len() - projection.parameters - 1);
                            head = Expr::proj(projection.structure, projection.index, receiver);
                            args = outer;
                        } else {
                            head = projection_head;
                            args = outer;
                        }
                    }
                    Continuation::Recursor {
                        head: rec_head,
                        recursor,
                        arguments: mut outer,
                        prefix,
                        major,
                        expanded_literal,
                    } => {
                        if !expanded_literal
                            && args.is_empty()
                            && let Some(expanded) = self.string_literal_constructor(&head)?
                        {
                            continuations.push(Continuation::Recursor {
                                head: rec_head,
                                recursor,
                                arguments: outer,
                                prefix,
                                major,
                                expanded_literal: true,
                            });
                            head = expanded;
                            continue 'reduce;
                        }
                        let mut reduced =
                            self.iota(&rec_head, &recursor, &outer, prefix, &head, &args)?;
                        if reduced.is_none()
                            && recursor.all == [Name::from_components(["Nat"])]
                            && let Some((clean_head, clean_args)) =
                                crate::source::cleanup_nat_offset_major_in_env(
                                    &self.work.env,
                                    &head,
                                    &args,
                                    || self.meter.tick(),
                                )?
                        {
                            reduced = self.iota(
                                &rec_head,
                                &recursor,
                                &outer,
                                prefix,
                                &clean_head,
                                &clean_args,
                            )?;
                        }
                        if let Some(candidate) = &reduced
                            && candidate.pending.is_empty()
                        {
                            // The reversed spine starts with arguments after
                            // the major. Keep these for a function-valued result.
                            outer.truncate(outer.len() - major - 1);
                            head = candidate.result.clone();
                            args = outer;
                            continue 'reduce;
                        }
                        // Mirror Lean 4's `reduceRec` (`Lean/Meta/WHNF.lean:262`):
                        // when iota fails on a multi-rule recursor (such as `Int.rec`
                        // or `Nat.rec`) during lazy comparison WHNF, keep the original
                        // un-expanded major premise intact so subsequent structural
                        // equality and `ground_refused` hits see the compact term
                        // rather than a deeply unfolded nested recursor tree.
                        if !(lazy_outer_delta && reduced.is_none() && recursor.rules.len() > 1) {
                            let position = outer.len() - major - 1;
                            outer[position] = self.rebuild_application(head, args)?;
                        }
                        let candidate = match reduced {
                            Some(candidate) => Some(candidate),
                            None => {
                                self.singleton_candidate(&rec_head, &recursor, &outer, locals)?
                            }
                        };
                        if let Some(candidate) = candidate {
                            let comparison = Box::new(k::Comparison {
                                candidate,
                                blocked_head: rec_head,
                                arguments: outer,
                                major,
                            });
                            (head, args, complete) = self.resume_k_comparison(
                                comparison,
                                locals,
                                transparency,
                                lazy_outer_delta,
                                lazy_projection_delta,
                                &mut memo,
                                &mut continuations,
                            )?;
                            continue 'reduce;
                        }
                        head = rec_head;
                        args = outer;
                    }
                }
                // Unwind blocked majors without resubmitting the same
                // expression to the reduction loop.
            }
            if !lazy_outer_delta
                && !lazy_projection_delta
                && let Some(key) =
                    self.ground_whnf_key(expr, locals, self.budget.transparency, false, false)?
            {
                self.remember_ground_whnf_demand(key, &head, &args);
            }
            if !lazy_outer_delta
                && !lazy_projection_delta
                && self.is_ctor_or_lit_head(&head)
                && let Some(key) =
                    self.ground_whnf_key(expr, locals, self.budget.transparency, true, false)?
            {
                self.remember_ground_whnf_demand(key, &head, &args);
            }
            let result = self.rebuild_application(head, args)?;
            if let Some(key) = self.ground_whnf_key(
                expr,
                locals,
                self.budget.transparency,
                lazy_outer_delta,
                lazy_projection_delta,
            )? {
                self.remember_ground_whnf_top(key, result.clone());
            }
            return Ok(result);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn resume_k_comparison(
        &mut self,
        mut comparison: Box<k::Comparison>,
        locals: &LocalContext,
        transparency: UnificationTransparency,
        lazy_outer_delta: bool,
        lazy_projection_delta: bool,
        memo: &mut memo::DemandMemo,
        continuations: &mut Vec<Continuation>,
    ) -> Result<(Expr, Vec<Expr>, bool), UnificationError> {
        while let Some((left, right)) = comparison.candidate.pending.pop() {
            self.meter.node()?;
            if same_terms(&left, &right, &mut self.meter)? {
                continue;
            }
            continuations.push(Continuation::KLeft { comparison, right });
            return self.demand(
                left,
                locals,
                transparency,
                lazy_outer_delta,
                lazy_projection_delta,
                memo,
                continuations,
            );
        }
        // A conversion match licenses exactly the admitted rule.
        // Arguments after the major still apply to its result.
        comparison
            .arguments
            .truncate(comparison.arguments.len() - comparison.major - 1);
        Ok((comparison.candidate.result, comparison.arguments, false))
    }

    /// `whnfCore` applies the arguments of a function exposed by another
    /// reduction even when raw beta reduction is disabled (pinned
    /// `Lean/Meta/WHNF.lean`, `whnfCore` and `deltaBetaDefinition`). Only the
    /// exposed lambda telescope is consumed: a beta redex in its result is
    /// still governed by the caller's policy.
    fn apply_exposed_function(
        &mut self,
        mut head: Expr,
        arguments: &mut Vec<Expr>,
    ) -> Result<Expr, UnificationError> {
        if self.budget.beta {
            return Ok(head);
        }
        while !arguments.is_empty() {
            let ExprNode::Lam { body, .. } = head.node() else {
                break;
            };
            self.meter.tick()?;
            let argument = arguments.pop().expect("nonempty application spine");
            head = self.substitute(body, &argument)?;
        }
        Ok(head)
    }

    fn rebuild_application(
        &mut self,
        mut head: Expr,
        args: Vec<Expr>,
    ) -> Result<Expr, UnificationError> {
        for argument in args.into_iter().rev() {
            self.meter.tick()?;
            head = Expr::app(head, argument);
        }
        Ok(head)
    }

    pub(super) fn has_delta_candidate(&mut self, expr: &Expr) -> Result<bool, UnificationError> {
        Ok(self.delta_candidate(expr)?.is_some())
    }

    fn delta_candidate(&mut self, expr: &Expr) -> Result<Option<DeltaCandidate>, UnificationError> {
        let mut head = expr;
        let mut arguments = Vec::new();
        while let ExprNode::App { f, a } = head.node() {
            self.meter.node()?;
            arguments.push(a.clone());
            head = f;
        }
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Defn(definition)) = self.work.env.find(name) else {
            return Ok(None);
        };
        if definition.safety != DefinitionSafety::Safe
            || definition.base.level_params.len() != levels.len()
        {
            return Ok(None);
        }
        let parameters = definition.base.level_params.clone();
        let value = definition.value.clone();
        let hints = definition.hints;
        let status = crate::reducibility::table(&self.work.env)
            .map_err(UnificationError::Reducibility)?
            .status(name);
        if status == crate::reducibility::Reducibility::Irreducible {
            return Ok(None);
        }
        if self.nat_op_has_pending_mvar(head, &arguments)? {
            return Ok(None);
        }
        for _ in levels {
            self.meter.node()?;
        }
        Ok(Some(DeltaCandidate {
            name: name.clone(),
            parameters,
            levels: levels.clone(),
            value,
            arguments,
            hints,
            reducible: status == crate::reducibility::Reducibility::Reducible,
            smart_step: None,
        }))
    }

    fn delta_candidate_with_locals(
        &mut self,
        expr: &Expr,
        locals: &LocalContext,
    ) -> Result<Option<DeltaCandidate>, UnificationError> {
        let Some(mut candidate) = self.delta_candidate(expr)? else {
            return Ok(None);
        };
        let head = Expr::const_(candidate.name.clone(), candidate.levels.clone());
        match self.nat_smart_step(&head, &candidate.arguments, locals)? {
            nat::NatSmartStep::Reduced(step) => {
                candidate.smart_step = Some(step);
                return Ok(Some(candidate));
            }
            nat::NatSmartStep::Folded => return Ok(None),
            nat::NatSmartStep::Plain => {}
        }
        let lazy = self.budget.transparency == UnificationTransparency::Default;
        if self.is_stuck_matcher_application(
            &candidate.name,
            &candidate.value,
            &candidate.arguments,
            locals,
            lazy,
            None,
        )? || self.is_stuck_sunfold_application(
            &candidate.name,
            &candidate.arguments,
            locals,
            lazy,
            None,
        )? {
            return Ok(None);
        }
        Ok(Some(candidate))
    }

    /// Whether [`Self::unfold_definition_step`] would unfold `expr`'s head at
    /// this batch's transparency, without cloning its argument spine.
    pub(super) fn can_unfold_definition_step(
        &mut self,
        expr: &Expr,
    ) -> Result<bool, UnificationError> {
        let mut head = expr;
        while let ExprNode::App { f, .. } = head.node() {
            head = f;
        }
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(false);
        };
        let Some(ConstantInfo::Defn(definition)) = self.work.env.find(name) else {
            return Ok(false);
        };
        if definition.safety != DefinitionSafety::Safe
            || definition.base.level_params.len() != levels.len()
        {
            return Ok(false);
        }
        let status = crate::reducibility::table(&self.work.env)
            .map_err(UnificationError::Reducibility)?
            .status(name);
        if status == crate::reducibility::Reducibility::Irreducible {
            return Ok(false);
        }
        self.budget
            .transparency
            .can_unfold(&self.work.env, name, definition.hints)
            .map_err(UnificationError::Reducibility)
    }

    /// The pin's `unfoldDefinition?` (vendored `Lean/Meta/WHNF.lean`) at this batch's
    /// transparency: `expr` with its head definition unfolded once and its arguments kept,
    /// or `None` when that head is no definition this transparency opens.
    pub(super) fn unfold_definition_step(
        &mut self,
        expr: &Expr,
        locals: &LocalContext,
    ) -> Result<Option<Expr>, UnificationError> {
        let Some(candidate) = self.delta_candidate_with_locals(expr, locals)? else {
            return Ok(None);
        };
        let permitted = self
            .budget
            .transparency
            .can_unfold(&self.work.env, &candidate.name, candidate.hints)
            .map_err(UnificationError::Reducibility)?;
        if !permitted {
            return Ok(None);
        }
        self.unfold_delta(candidate).map(Some)
    }

    /// Mirror Lean 4's `deltaBetaDefinition` (`Lean/Meta/WHNF.lean:424-431`):
    /// immediately beta-reduce the leading lambdas exposed by unfolding a
    /// definition against its applied arguments, avoiding an extra unreduced
    /// `Lam` application round-trip through `compare`.
    fn beta_apply_exposed(
        &mut self,
        mut head: Expr,
        arguments: &mut Vec<Expr>,
    ) -> Result<Expr, UnificationError> {
        while !arguments.is_empty() {
            let ExprNode::Lam { body, .. } = head.node() else {
                break;
            };
            self.meter.tick()?;
            let mut values = vec![arguments.pop().expect("nonempty application spine")];
            let mut body = body;
            while let ExprNode::Lam { body: inner, .. } = body.node()
                && arguments
                    .last()
                    .is_some_and(|argument| !argument.has_loose_bvars())
                && !values[0].has_loose_bvars()
            {
                self.meter.tick()?;
                values.push(arguments.pop().expect("checked nonempty"));
                body = inner;
            }
            head = match values.as_slice() {
                [value] => self.substitute(body, value)?,
                values => self.substitute_many(body, values)?,
            };
        }
        Ok(head)
    }

    fn unfold_delta(&mut self, candidate: DeltaCandidate) -> Result<Expr, UnificationError> {
        let barrier_depth =
            u32::try_from(self.meter.steps.min(u64::from(u32::MAX))).unwrap_or(u32::MAX);
        let barrier_weight =
            u32::try_from(candidate.arguments.len().saturating_add(1)).unwrap_or(u32::MAX);
        if let fln_core::divergence_barrier::BarrierVerdict::Diverged(_) = self
            .barrier
            .observe_unfold(candidate.name.hash(), barrier_depth, barrier_weight)
        {
            return Err(UnificationError::StepLimit {
                limit: self.barrier.config().potential_ceiling,
            });
        }
        if let Some(step) = candidate.smart_step {
            return Ok(step);
        }
        if candidate.value.has_fvar()
            || candidate.value.has_expr_mvar()
            || candidate.value.has_level_mvar()
        {
            self.scan(&candidate.value)?;
        } else if candidate.parameters.is_empty() {
            self.meter.node()?;
        }
        let value = crate::universe::parameters::instantiate(
            || self.meter.node(),
            || UnificationError::ExpressionScope,
            &candidate.value,
            &candidate.parameters,
            &candidate.levels,
        )?;
        let mut arguments = candidate.arguments;
        let value = self.beta_apply_exposed(value, &mut arguments)?;
        self.rebuild_application(value, arguments)
    }

    fn is_generated_projection(&mut self, name: &Name) -> Result<bool, UnificationError> {
        let Some(ConstantInfo::Defn(definition)) = self.work.env.find(name) else {
            return Ok(false);
        };
        let projection =
            crate::records::projection::generated_projection(&self.work.env, definition, || {
                self.meter.node()
            })?;
        Ok(projection.is_some())
    }

    /// The pin's `unfoldNonProjFnDefEq`: expose the non-projection first,
    /// so a subsequent same-head comparison can infer the record receiver.
    /// Intermediate transparency modes must do this before their eager WHNF,
    /// just as the Default-mode delta ordering does below.
    pub(super) fn unfold_non_projection_step(
        &mut self,
        left: &Expr,
        right: &Expr,
        locals: &LocalContext,
    ) -> Result<Option<(Expr, Expr)>, UnificationError> {
        if !self.budget.proj || !(left.has_expr_mvar() || right.has_expr_mvar()) {
            return Ok(None);
        }
        let (Some(left_candidate), Some(right_candidate)) = (
            self.delta_candidate_with_locals(left, locals)?,
            self.delta_candidate_with_locals(right, locals)?,
        ) else {
            return Ok(None);
        };
        let left_projection = self.is_generated_projection(&left_candidate.name)?;
        let right_projection = self.is_generated_projection(&right_candidate.name)?;
        if left_projection == right_projection {
            return Ok(None);
        }
        let (candidate, unfold_left) = if left_projection {
            (right_candidate, false)
        } else {
            (left_candidate, true)
        };
        if !self
            .budget
            .transparency
            .can_unfold(&self.work.env, &candidate.name, candidate.hints)
            .map_err(UnificationError::Reducibility)?
        {
            return Ok(None);
        }
        let unfolded = self.unfold_delta(candidate)?;
        Ok(Some(if unfold_left {
            (unfolded, right.clone())
        } else {
            (left.clone(), unfolded)
        }))
    }

    fn caseson_major_and_minors<'b>(
        &self,
        expr: &'b Expr,
    ) -> Result<Option<CasesOnCall<'b>>, UnificationError> {
        let mut head = expr;
        let mut args = Vec::new();
        loop {
            match head.node() {
                ExprNode::App { f, a } => {
                    args.push(a);
                    head = f;
                }
                ExprNode::MData { expr: inner, .. } => head = inner,
                _ => break,
            }
        }
        args.reverse();
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(None);
        };
        match self.work.env.find(name) {
            Some(ConstantInfo::Rec(recursor))
                if !recursor.is_unsafe && recursor.all.len() == 1 && recursor.rules.len() > 1 =>
            {
                let Some(ind_name) = recursor.all.first() else {
                    return Ok(None);
                };
                let Some(ConstantInfo::Induct(family)) = self.work.env.find(ind_name) else {
                    return Ok(None);
                };
                if family.is_unsafe || family.num_nested != 0 || family.ctors.len() <= 1 {
                    return Ok(None);
                }
                let (_, major_idx) = recursor_positions(recursor)?;
                if major_idx >= args.len() {
                    return Ok(None);
                }
                let minor_start = (recursor.num_params as usize) + (recursor.num_motives as usize);
                let minor_end = minor_start + (recursor.num_minors as usize);
                if minor_end > args.len() {
                    return Ok(None);
                }
                Ok(Some((
                    ind_name.clone(),
                    args[major_idx],
                    args[minor_start..minor_end].to_vec(),
                )))
            }
            Some(ConstantInfo::Defn(def))
                if def.safety == DefinitionSafety::Safe
                    && matches!(name.leaf_view(), fln_core::name::LeafView::Str("casesOn")) =>
            {
                let ind_name = name.parent();
                let Some(ConstantInfo::Induct(family)) = self.work.env.find(&ind_name) else {
                    return Ok(None);
                };
                if family.is_unsafe || family.num_nested != 0 || family.ctors.len() <= 1 {
                    return Ok(None);
                }
                let major_idx = (family.num_params as usize) + 1 + (family.num_indices as usize);
                let minor_start = major_idx + 1;
                let minor_end = minor_start + family.ctors.len();
                if args.len() < minor_end {
                    return Ok(None);
                }
                Ok(Some((
                    ind_name,
                    args[major_idx],
                    args[minor_start..minor_end].to_vec(),
                )))
            }
            _ => Ok(None),
        }
    }

    fn caseson_major_and_first_minor<'b>(
        &self,
        expr: &'b Expr,
    ) -> Result<Option<(&'b Expr, Option<&'b Expr>)>, UnificationError> {
        if let Some((_, major, minors)) = self.caseson_major_and_minors(expr)? {
            return Ok(Some((major, minors.first().copied())));
        }
        // Also recognize 1-hop wrapper definitions whose body directly calls a
        // `*.match_<digits>` auxiliary (e.g. `Nat.pred` -> `Nat.pow.match_1`,
        // `Int.neg` -> `Int.neg.match_1`, `Int.add` -> `Int.add.match_1`), so
        // `same_head_stuck_caseson_refused` rejects stuck ground mismatches
        // before unfolding into the matcher.
        let mut head = expr;
        let mut args = Vec::new();
        loop {
            match head.node() {
                ExprNode::App { f, a } => {
                    args.push(a);
                    head = f;
                }
                ExprNode::MData { expr: inner, .. } => head = inner,
                _ => break,
            }
        }
        args.reverse();
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(None);
        };
        if !crate::source::matcher::journal::matcher_shaped(name) {
            return Ok(None);
        }
        let Some(ConstantInfo::Defn(def)) = self.work.env.find(name) else {
            return Ok(None);
        };
        if def.safety != DefinitionSafety::Safe {
            return Ok(None);
        }
        let mut mbody = &def.value;
        let mut mk = 0usize;
        while let ExprNode::Lam { body: inner, .. } = mbody.node() {
            mbody = inner;
            mk += 1;
        }
        if mk == 0 || args.len() < mk {
            return Ok(None);
        }
        let Some((_, major_expr, _)) = self.caseson_major_and_minors(mbody)? else {
            return Ok(None);
        };
        let ExprNode::BVar { idx } = major_expr.node() else {
            return Ok(None);
        };
        let idx = *idx as usize;
        if idx >= mk {
            return Ok(None);
        }
        Ok(Some((args[mk - 1 - idx], None)))
    }

    /// Classify the constructor index of a reduced discriminant for `ind_name`
    /// (`Some(cidx)` if it is a constructor/literal of `ind_name`, `None` if it is
    /// stuck on a non-constructor).
    fn ctor_index_for_inductive(&self, ind_name: &Name, reduced: &Expr) -> Option<usize> {
        let mut head = reduced;
        loop {
            match head.node() {
                ExprNode::App { f, .. } => head = f,
                ExprNode::MData { expr: inner, .. } => head = inner,
                _ => break,
            }
        }
        match head.node() {
            ExprNode::Lit {
                literal: Literal::Nat(n),
            } if *ind_name == Name::from_components(["Nat"]) => {
                Some(usize::from(!n.limbs_le().is_empty()))
            }
            ExprNode::Lit {
                literal: Literal::Str(_),
            } if *ind_name == Name::from_components(["String"]) => Some(0),
            ExprNode::Const { name, .. } => match self.work.env.find(name) {
                Some(ConstantInfo::Ctor(ctor)) if &ctor.induct == ind_name => {
                    usize::try_from(ctor.cidx).ok()
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn is_ctor_or_lit_head(&self, head: &Expr) -> bool {
        match head.node() {
            ExprNode::Lit { .. } => true,
            ExprNode::Const { name, .. } => {
                matches!(self.work.env.find(name), Some(ConstantInfo::Ctor(_)))
            }
            _ => false,
        }
    }

    fn reduce_matcher_discriminant(
        &mut self,
        ind_name: &Name,
        disc: &Expr,
        locals: &LocalContext,
        lazy_outer_delta: bool,
        memo: Option<&mut memo::DemandMemo>,
    ) -> Result<Option<usize>, UnificationError> {
        if let Some(cidx) = self.ctor_index_for_inductive(ind_name, disc) {
            return Ok(Some(cidx));
        }
        let transparency = self.budget.transparency;
        if let Some(memo) = memo.as_deref()
            && let Some((dhead, _)) = memo.find(disc, &mut self.meter)?
        {
            return Ok(self.ctor_index_for_inductive(ind_name, &dhead));
        }
        if let Some((dhead, _)) =
            self.lookup_ground_whnf_demand(disc, locals, transparency, lazy_outer_delta, false)?
        {
            self.meter.tick()?;
            return Ok(self.ctor_index_for_inductive(ind_name, &dhead));
        }
        let reduced = self.whnf(disc, locals)?;
        let cidx = self.ctor_index_for_inductive(ind_name, &reduced);
        if cidx.is_some() {
            // A constructor/literal WHNF has no stuck multi-rule recursor and
            // is definitionally equal to `disc` at `transparency`; seed the
            // caller's memo and ground demand cache so the immediate recursor
            // demand after unfolding hits in O(1) instead of re-reducing `disc`
            // (eliminating 2^d blowup on nested matchers).
            let mut dhead = reduced;
            let mut dargs = Vec::new();
            while let ExprNode::App { f, a } = dhead.node() {
                self.meter.node()?;
                dargs.push(a.clone());
                dhead = f.clone();
            }
            if let Some(memo) = memo {
                memo.remember(disc.clone(), &dhead, &dargs, &mut self.meter)?;
            }
            if let Some(key) =
                self.ground_whnf_key(disc, locals, transparency, lazy_outer_delta, false)?
            {
                self.remember_ground_whnf_demand(key, &dhead, &dargs);
            }
        }
        Ok(cidx)
    }

    /// Cheap O(1) syntactic stuck check for `casesOn`-headed matchers below
    /// `Default` transparency before consulting the matcher journal or cloning
    /// `locals`. Returns `true` only when the matcher's first `casesOn`
    /// discriminant cannot reduce to a constructor at `transparency` even with
    /// `can_unfold_at_matcher` and `reduceNat?` enabled.
    fn matcher_obviously_stuck_below_default(
        &mut self,
        definition: &DefinitionVal,
        reversed_args: &[Expr],
        locals: &LocalContext,
        transparency: UnificationTransparency,
    ) -> Result<bool, UnificationError> {
        let mut body = &definition.value;
        let mut k = 0usize;
        while let ExprNode::Lam { body: inner, .. } = body.node() {
            body = inner;
            k += 1;
        }
        let n = reversed_args.len();
        if k == 0 || n < k {
            return Ok(false);
        }
        let Some((_, major_expr, _)) = self.caseson_major_and_minors(body)? else {
            return Ok(false);
        };
        let ExprNode::BVar { idx } = major_expr.node() else {
            return Ok(false);
        };
        let idx = *idx as usize;
        if idx >= k {
            return Ok(false);
        }
        let disc = &reversed_args[n - k + idx];
        let mut head = disc;
        let mut has_args = false;
        loop {
            match head.node() {
                ExprNode::App { f, .. } => {
                    has_args = true;
                    head = f;
                }
                ExprNode::MData { expr, .. } => head = expr,
                _ => break,
            }
        }
        Ok(match head.node() {
            ExprNode::FVar { id } => {
                !self.budget.zeta_delta || locals.find(id).is_none_or(|local| local.value.is_none())
            }
            ExprNode::MVar { id } => !self.work.mvars.is_assigned(id),
            ExprNode::Const { name, .. } => {
                let maybe_nat = has_args
                    && matches!(
                        name.parent().leaf_view(),
                        fln_core::name::LeafView::Str("Nat")
                    )
                    && name.parent().parent().is_anonymous();
                if maybe_nat {
                    false
                } else {
                    match self.work.env.find(name) {
                        Some(
                            ConstantInfo::Induct(_)
                            | ConstantInfo::Axiom(_)
                            | ConstantInfo::Opaque(_)
                            | ConstantInfo::Thm(_),
                        ) => true,
                        Some(ConstantInfo::Defn(def)) => {
                            let inner_t = if transparency == UnificationTransparency::None {
                                UnificationTransparency::Abbreviations
                            } else {
                                transparency
                            };
                            def.safety != DefinitionSafety::Safe
                                || (!crate::source::can_unfold_at_matcher(name)
                                    && !(has_args
                                        && crate::source::matcher::journal::matcher_shaped(name))
                                    && !inner_t.projects_instances()
                                    && !inner_t
                                        .can_unfold(&self.work.env, name, def.hints)
                                        .map_err(UnificationError::Reducibility)?)
                        }
                        _ => false,
                    }
                }
            }
            _ => false,
        })
    }

    fn lookup_matcher_row(
        &self,
        name: &Name,
    ) -> Result<Option<crate::source::matcher::journal::Row>, UnificationError> {
        match crate::source::matcher::journal::find(&self.work.env, name) {
            Ok(row) => Ok(row),
            Err(crate::NatDefinitionElabError::Inference(
                crate::source::SourceInferenceError::ResourceLimit,
            )) => Err(UnificationError::NodeLimit {
                limit: self.meter.max_nodes,
            }),
            Err(_) => Err(UnificationError::ExpressionScope),
        }
    }

    /// Mirrors `Lean/Meta/WHNF.lean:483-493` (`unfoldNestedDIte`): eagerly unfold
    /// `dite` constants in a matcher body when reducing below default transparency.
    fn unfold_nested_dite(&mut self, expr: &Expr) -> Result<Expr, UnificationError> {
        let dite_name = Name::from_components(["dite"]);
        let Some(ConstantInfo::Defn(dite_defn)) = self.work.env.find(&dite_name).cloned() else {
            return Ok(expr.clone());
        };
        let mut has_dite = false;
        let mut scan = vec![expr];
        while let Some(node) = scan.pop() {
            self.meter.node()?;
            match node.node() {
                ExprNode::Const { name, .. } if name == &dite_name => {
                    has_dite = true;
                    break;
                }
                ExprNode::App { f, a } => scan.extend([f, a]),
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => scan.extend([binder_type, body]),
                ExprNode::LetE {
                    type_, value, body, ..
                } => scan.extend([type_, value, body]),
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => scan.push(expr),
                _ => {}
            }
        }
        if !has_dite {
            return Ok(expr.clone());
        }
        let mut memo = HashMap::new();
        self.replace_dite_consts(expr, &dite_defn, &mut memo)
    }

    fn replace_dite_consts(
        &mut self,
        expr: &Expr,
        dite_defn: &DefinitionVal,
        memo: &mut HashMap<usize, Expr>,
    ) -> Result<Expr, UnificationError> {
        if let Some(cached) = memo.get(&expr.allocation_identity()) {
            return Ok(cached.clone());
        }
        self.meter.node()?;
        let rebuilt = match expr.node() {
            ExprNode::Const { name, levels }
                if name == &dite_defn.base.name
                    && levels.len() == dite_defn.base.level_params.len() =>
            {
                crate::universe::parameters::instantiate(
                    || self.meter.node(),
                    || UnificationError::ExpressionScope,
                    &dite_defn.value,
                    &dite_defn.base.level_params,
                    levels,
                )?
            }
            ExprNode::App { f, a } => {
                let f2 = self.replace_dite_consts(f, dite_defn, memo)?;
                let a2 = self.replace_dite_consts(a, dite_defn, memo)?;
                if f2.allocation_identity() == f.allocation_identity()
                    && a2.allocation_identity() == a.allocation_identity()
                {
                    expr.clone()
                } else {
                    Expr::app(f2, a2)
                }
            }
            ExprNode::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let t2 = self.replace_dite_consts(binder_type, dite_defn, memo)?;
                let b2 = self.replace_dite_consts(body, dite_defn, memo)?;
                if t2.allocation_identity() == binder_type.allocation_identity()
                    && b2.allocation_identity() == body.allocation_identity()
                {
                    expr.clone()
                } else {
                    Expr::lam(binder_name.clone(), t2, b2, *binder_info)
                }
            }
            ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let t2 = self.replace_dite_consts(binder_type, dite_defn, memo)?;
                let b2 = self.replace_dite_consts(body, dite_defn, memo)?;
                if t2.allocation_identity() == binder_type.allocation_identity()
                    && b2.allocation_identity() == body.allocation_identity()
                {
                    expr.clone()
                } else {
                    Expr::forall_e(binder_name.clone(), t2, b2, *binder_info)
                }
            }
            ExprNode::LetE {
                decl_name,
                type_,
                value,
                body,
                non_dep,
            } => {
                let t2 = self.replace_dite_consts(type_, dite_defn, memo)?;
                let v2 = self.replace_dite_consts(value, dite_defn, memo)?;
                let b2 = self.replace_dite_consts(body, dite_defn, memo)?;
                if t2.allocation_identity() == type_.allocation_identity()
                    && v2.allocation_identity() == value.allocation_identity()
                    && b2.allocation_identity() == body.allocation_identity()
                {
                    expr.clone()
                } else {
                    Expr::let_e(decl_name.clone(), t2, v2, b2, *non_dep)
                }
            }
            ExprNode::MData { data, expr: inner } => {
                let inner2 = self.replace_dite_consts(inner, dite_defn, memo)?;
                if inner2.allocation_identity() == inner.allocation_identity() {
                    expr.clone()
                } else {
                    Expr::mdata(data.clone(), inner2)
                }
            }
            ExprNode::Proj {
                struct_name,
                idx,
                expr: inner,
            } => {
                let inner2 = self.replace_dite_consts(inner, dite_defn, memo)?;
                if inner2.allocation_identity() == inner.allocation_identity() {
                    expr.clone()
                } else {
                    Expr::proj(struct_name.clone(), *idx, inner2)
                }
            }
            _ => expr.clone(),
        };
        memo.insert(expr.allocation_identity(), rebuilt.clone());
        Ok(rebuilt)
    }

    /// Mirrors `Lean/Meta/WHNF.lean:510-536` (`reduceMatcher?`) inside the
    /// unifier's WHNF engine: reduce a saturated matcher to its selected
    /// alternative at any transparency, or return `Ok(None)` when stuck.
    fn try_reduce_matcher(
        &mut self,
        matcher: &DefinitionVal,
        levels: &[Level],
        reversed_args: &[Expr],
        row: &crate::source::matcher::journal::Row,
        locals: &LocalContext,
        transparency: UnificationTransparency,
    ) -> Result<Option<Expr>, UnificationError> {
        const MAX_MATCHER_REDUCE_DEPTH: u8 = 16;
        let prefix = row.prefix();
        let arity = row.arity();
        if self.matcher_guard_depth >= MAX_MATCHER_REDUCE_DEPTH
            || reversed_args.len() < arity
            || matcher.base.level_params.len() != levels.len()
        {
            return Ok(None);
        }
        let ordered: Vec<Expr> = reversed_args.iter().rev().cloned().collect();
        let mut application = crate::universe::parameters::instantiate(
            || self.meter.node(),
            || UnificationError::ExpressionScope,
            &matcher.value,
            &matcher.base.level_params,
            levels,
        )?;
        let below_default = matches!(
            transparency,
            UnificationTransparency::None
                | UnificationTransparency::Abbreviations
                | UnificationTransparency::Instances
                | UnificationTransparency::Implicit
        );
        if below_default {
            application = self.unfold_nested_dite(&application)?;
        }
        let mut type_ = crate::universe::parameters::instantiate(
            || self.meter.node(),
            || UnificationError::ExpressionScope,
            &matcher.base.type_,
            &matcher.base.level_params,
            levels,
        )?;
        for arg in &ordered[..prefix] {
            self.meter.tick()?;
            let ExprNode::ForallE { body, .. } = type_.node() else {
                return Ok(None);
            };
            type_ = self.substitute(body, arg)?;
            application = match application.node() {
                ExprNode::Lam { body, .. } => self.substitute(body, arg)?,
                _ => Expr::app(application, arg.clone()),
            };
        }
        let mut alt_locals = locals.clone();
        let mut alternatives = Vec::with_capacity(arity - prefix);
        for _ in prefix..arity {
            self.meter.tick()?;
            let ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                ..
            } = type_.node()
            else {
                return Ok(None);
            };
            let (binder_name, binder_type, body) =
                (binder_name.clone(), binder_type.clone(), body.clone());
            let id = self.fresh()?;
            alt_locals.add_param(
                id.clone(),
                binder_name,
                binder_type,
                fln_core::expr::BinderInfo::Default,
            );
            let local = Expr::fvar(id.clone());
            type_ = self.substitute(&body, &local)?;
            application = match application.node() {
                ExprNode::Lam { body, .. } => self.substitute(body, &local)?,
                _ => Expr::app(application, local),
            };
            alternatives.push(id);
        }
        let saved_transparency = self.budget.transparency;
        let saved_unfold = self.matcher_unfold;
        let inner_transparency = if transparency == UnificationTransparency::None {
            UnificationTransparency::Abbreviations
        } else {
            transparency
        };
        self.budget.transparency = inner_transparency;
        self.matcher_unfold = saved_unfold || below_default;
        self.matcher_guard_depth += 1;
        let reduced = self.whnf_with_delta_policies(&application, &alt_locals, false, false);
        self.matcher_guard_depth -= 1;
        self.matcher_unfold = saved_unfold;
        self.budget.transparency = saved_transparency;
        let reduced = reduced?;
        let mut fields = Vec::new();
        let mut rhead = &reduced;
        loop {
            match rhead.node() {
                ExprNode::App { f, a } => {
                    fields.push(a.clone());
                    rhead = f;
                }
                ExprNode::MData { expr: inner, .. } => rhead = inner,
                _ => break,
            }
        }
        fields.reverse();
        let ExprNode::FVar { id } = rhead.node() else {
            return Ok(None);
        };
        let Some(selected) = alternatives.iter().position(|alt| alt == id) else {
            return Ok(None);
        };
        for field in &fields {
            if field.has_fvar() {
                let fvars = &self.scan(field)?.fvars;
                if alternatives.iter().any(|alt| fvars.contains(alt)) {
                    return Ok(None);
                }
            }
        }
        let mut result = ordered[prefix + selected].clone();
        for field in fields {
            self.meter.tick()?;
            result = match result.node() {
                ExprNode::Lam { body, .. } => self.substitute(body, &field)?,
                _ => Expr::app(result, field),
            };
        }
        for extra in &ordered[arity..] {
            result = Expr::app(result, extra.clone());
        }
        Ok(Some(result))
    }

    /// Mirrors Lean 4's `unfoldDefinition?` (`Lean/Meta/WHNF.lean:908-910`):
    /// when `smartUnfolding` is enabled, a `*.match_<digits>` matcher whose ground
    /// discriminant (or active nested discriminant) reduces to a non-constructor
    /// stays folded rather than unfolding into `casesOn`/`rec` trees.
    fn is_stuck_matcher_application(
        &mut self,
        name: &Name,
        value: &Expr,
        arguments: &[Expr],
        locals: &LocalContext,
        lazy_outer_delta: bool,
        mut memo: Option<&mut memo::DemandMemo>,
    ) -> Result<bool, UnificationError> {
        const MAX_MATCHER_GUARD_DEPTH: u8 = 16;
        if self.matcher_guard_depth >= MAX_MATCHER_GUARD_DEPTH
            || !self.budget.beta
            || !self.budget.iota
            || !crate::source::matcher::journal::matcher_shaped(name)
            || !self
                .work
                .options
                .get_bool(&Name::from_components(["smartUnfolding"]), true)
        {
            return Ok(false);
        }
        let mut body = value;
        let mut k = 0usize;
        while let ExprNode::Lam { body: inner, .. } = body.node() {
            body = inner;
            k += 1;
        }
        let n = arguments.len();
        if k == 0 || n < k {
            return Ok(false);
        }
        let Some((ind_name, major_expr, minors)) = self.caseson_major_and_minors(body)? else {
            return Ok(false);
        };
        let ExprNode::BVar { idx } = major_expr.node() else {
            return Ok(false);
        };
        let idx = *idx as usize;
        if idx >= k {
            return Ok(false);
        }
        let disc = &arguments[n - k + idx];
        self.matcher_guard_depth += 1;
        let result = (|| -> Result<bool, UnificationError> {
            let Some(cidx) = self.reduce_matcher_discriminant(
                &ind_name,
                disc,
                locals,
                lazy_outer_delta,
                memo.as_deref_mut(),
            )?
            else {
                return Ok(true);
            };
            // Multi-discriminant matchers (e.g. `Int.add.match_1`): check whether
            // the selected constructor's minor immediately branches on a second
            // outer discriminant that is itself stuck on a non-constructor.
            let Some(&minor_expr) = minors.get(cidx) else {
                return Ok(false);
            };
            let mut minor = minor_expr;
            let mut p = 0usize;
            while let ExprNode::Lam { body: inner, .. } = minor.node() {
                minor = inner;
                p += 1;
            }
            let Some((ind2, major2, _)) = self.caseson_major_and_minors(minor)? else {
                return Ok(false);
            };
            let ExprNode::BVar { idx: idx2 } = major2.node() else {
                return Ok(false);
            };
            let idx2 = *idx2 as usize;
            if idx2 < p || idx2 - p >= k {
                return Ok(false);
            }
            let disc2 = &arguments[n - k + (idx2 - p)];
            Ok(self
                .reduce_matcher_discriminant(&ind2, disc2, locals, lazy_outer_delta, memo)?
                .is_none())
        })();
        self.matcher_guard_depth -= 1;
        result
    }

    /// Mirrors Lean 4's `unfoldDefinition?` (`Lean/Meta/WHNF.lean:854-906`):
    /// when `smartUnfolding` is enabled (and transparency is not `All`), a
    /// structurally recursive definition with `<name>._sunfold` whose outer
    /// `sunfoldMatch` dispatches on a parameter of a multi-constructor
    /// inductive that does not reduce to a constructor stays folded rather than
    /// unfolding into `brecOn`/`rec` trees.
    fn is_stuck_sunfold_application(
        &mut self,
        name: &Name,
        arguments: &[Expr],
        locals: &LocalContext,
        lazy_outer_delta: bool,
        memo: Option<&mut memo::DemandMemo>,
    ) -> Result<bool, UnificationError> {
        const MAX_MATCHER_GUARD_DEPTH: u8 = 16;
        if self.matcher_guard_depth >= MAX_MATCHER_GUARD_DEPTH
            || self.budget.transparency == UnificationTransparency::SafeDefinitions
            || !self.budget.beta
            || !self.budget.iota
            || arguments.is_empty()
            || !self
                .work
                .options
                .get_bool(&Name::from_components(["smartUnfolding"]), true)
        {
            return Ok(false);
        }
        let sunfold_name = Name::str(name.clone(), "_sunfold");
        let n = arguments.len();
        let (k, disc_info) = if let Some(ConstantInfo::Defn(sunfold)) =
            self.work.env.find(&sunfold_name).cloned()
        {
            if sunfold.safety != DefinitionSafety::Safe {
                return Ok(false);
            }
            let mut body = &sunfold.value;
            let mut k = 0usize;
            while let ExprNode::Lam { body: inner, .. } = body.node() {
                body = inner;
                k += 1;
            }
            if k == 0 || n < k {
                return Ok(false);
            }
            let ExprNode::MData { data, expr: inner } = body.node() else {
                return Ok(false);
            };
            if data.len() != 1 || !data.get_bool(&Name::from_components(["sunfoldMatch"]), false) {
                return Ok(false);
            }
            let disc_info =
                if let Some((ind_name, major_expr, _)) = self.caseson_major_and_minors(inner)? {
                    match major_expr.node() {
                        ExprNode::BVar { idx } if (*idx as usize) < k => {
                            Some((ind_name, *idx as usize))
                        }
                        _ => None,
                    }
                } else {
                    let mut mhead = inner;
                    let mut margs_rev = Vec::new();
                    while let ExprNode::App { f, a } = mhead.node() {
                        margs_rev.push(a);
                        mhead = f;
                    }
                    if let ExprNode::Const {
                        name: matcher_name, ..
                    } = mhead.node()
                        && let Some(ConstantInfo::Defn(mdef)) =
                            self.work.env.find(matcher_name).cloned()
                        && mdef.safety == DefinitionSafety::Safe
                    {
                        let mut mbody = &mdef.value;
                        let mut mk = 0usize;
                        while let ExprNode::Lam { body: next, .. } = mbody.node() {
                            mbody = next;
                            mk += 1;
                        }
                        let mn = margs_rev.len();
                        if mk > 0
                            && mn >= mk
                            && let Some((ind_name, major_expr, _)) =
                                self.caseson_major_and_minors(mbody)?
                            && let ExprNode::BVar { idx: midx } = major_expr.node()
                            && (*midx as usize) < mk
                        {
                            let outer_arg = margs_rev[mn - mk + (*midx as usize)];
                            match outer_arg.node() {
                                ExprNode::BVar { idx } if (*idx as usize) < k => {
                                    Some((ind_name, *idx as usize))
                                }
                                _ => None,
                            }
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                };
            (k, disc_info)
        } else if let Some(ConstantInfo::Defn(def)) = self.work.env.find(name).cloned() {
            // Source-elaborated standalone structurally recursive definitions
            // compile to a leading `structural_obligation_parameters` `let`
            // wrapping a multi-constructor `I.rec` without generating `<name>._sunfold`.
            // Guard them with the same smart-unfolding rule so symbolic recursive
            // calls stay folded until the structural argument reduces to a constructor.
            if def.safety != DefinitionSafety::Safe {
                return Ok(false);
            }
            let mut body = &def.value;
            let mut k = 0usize;
            while let ExprNode::Lam { body: inner, .. } = body.node() {
                body = inner;
                k += 1;
            }
            if k == 0 || n < k {
                return Ok(false);
            }
            let mut let_depth = 0usize;
            while let ExprNode::LetE {
                decl_name,
                body: inner,
                ..
            } = body.node()
            {
                if crate::source::structural_obligation_parameters(decl_name).is_none() {
                    break;
                }
                body = inner;
                let_depth += 1;
            }
            if let_depth == 0 {
                return Ok(false);
            }
            let disc_info =
                if let Some((ind_name, major_expr, _)) = self.caseson_major_and_minors(body)? {
                    match major_expr.node() {
                        ExprNode::BVar { idx } => {
                            let idx = *idx as usize;
                            if idx >= let_depth && idx - let_depth < k {
                                Some((ind_name, idx - let_depth))
                            } else {
                                None
                            }
                        }
                        _ => None,
                    }
                } else {
                    None
                };
            (k, disc_info)
        } else {
            return Ok(false);
        };
        let Some((ind_name, outer_idx)) = disc_info else {
            return Ok(false);
        };
        if !matches!(
            self.work.env.find(&ind_name),
            Some(ConstantInfo::Induct(ind)) if ind.ctors.len() >= 2
        ) {
            return Ok(false);
        }
        let disc = &arguments[n - k + outer_idx];
        self.matcher_guard_depth += 1;
        let result = self
            .reduce_matcher_discriminant(&ind_name, disc, locals, lazy_outer_delta, memo)
            .map(|cidx| cidx.is_none());
        self.matcher_guard_depth -= 1;
        result
    }

    fn is_non_ctor_whnf(
        &mut self,
        expr: &Expr,
        locals: &LocalContext,
    ) -> Result<bool, UnificationError> {
        if let ExprNode::FVar { id } = expr.node()
            && locals.find(id).is_none_or(|local| local.value.is_none())
        {
            return Ok(true);
        }
        let reduced = self.whnf(expr, locals)?;
        let mut head = &reduced;
        loop {
            match head.node() {
                ExprNode::App { f, .. } => head = f,
                ExprNode::MData { expr: inner, .. } => head = inner,
                _ => break,
            }
        }
        Ok(match head.node() {
            ExprNode::Lit { .. } => false,
            ExprNode::Const { name, .. } => {
                !matches!(self.work.env.find(name), Some(ConstantInfo::Ctor(_)))
            }
            _ => true,
        })
    }

    /// Detect when two ground applications of the same `casesOn`/`rec`-headed
    /// definition (such as `Int.add.match_1`, `Int.neg.match_1`, `Int.casesOn`)
    /// are guaranteed stuck on a multi-constructor inductive whose major premise
    /// (or nested first-minor major premise when the outer major matches) is
    /// already in `ground_refused`. Mirrors Lean 4's non-unfolding of stuck
    /// matchers (`Lean/Meta/WHNF.lean:908-910`).
    fn same_head_stuck_caseson_refused(
        &mut self,
        left_candidate: &DeltaCandidate,
        right_candidate: &DeltaCandidate,
        locals: &LocalContext,
    ) -> Result<bool, UnificationError> {
        if self.ground_refused.is_empty()
            || left_candidate.arguments.len() != right_candidate.arguments.len()
        {
            return Ok(false);
        }
        let mut body = &left_candidate.value;
        let mut k = 0usize;
        while let ExprNode::Lam { body: inner, .. } = body.node() {
            body = inner;
            k += 1;
        }
        let n = left_candidate.arguments.len();
        if k == 0 || n < k {
            return Ok(false);
        }
        let Some((major_expr, first_minor)) = self.caseson_major_and_first_minor(body)? else {
            return Ok(false);
        };
        let ExprNode::BVar { idx } = major_expr.node() else {
            return Ok(false);
        };
        let idx = *idx as usize;
        if idx >= k {
            return Ok(false);
        }
        let rev_pos = n - k + idx;
        let l_maj = &left_candidate.arguments[rev_pos];
        let r_maj = &right_candidate.arguments[rev_pos];
        if self.is_ground_refused(l_maj, r_maj, locals)?
            && self.is_non_ctor_whnf(l_maj, locals)?
            && self.is_non_ctor_whnf(r_maj, locals)?
        {
            return Ok(true);
        }
        if n == k
            && let Some(mut minor) = first_minor
            && self.same_up_to_assignment(l_maj, r_maj)?
            && self.is_non_ctor_whnf(l_maj, locals)?
        {
            let mut p = 0usize;
            while let ExprNode::Lam { body: inner, .. } = minor.node() {
                minor = inner;
                p += 1;
            }
            if let Some((minor_major, _)) = self.caseson_major_and_first_minor(minor)?
                && let ExprNode::BVar { idx: idx2 } = minor_major.node()
                && (*idx2 as usize) >= p
                && (*idx2 as usize) - p < k
            {
                let rev_pos2 = n - k + ((*idx2 as usize) - p);
                let l_maj2 = &left_candidate.arguments[rev_pos2];
                let r_maj2 = &right_candidate.arguments[rev_pos2];
                if self.is_ground_refused(l_maj2, r_maj2, locals)?
                    && self.is_non_ctor_whnf(l_maj2, locals)?
                    && self.is_non_ctor_whnf(r_maj2, locals)?
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Iota can expose the recursive call on a constructor's tail as either
    /// a direct recursor or a projection from a below dictionary (possibly
    /// nested for course-of-values recursion, and applied to extra trailing
    /// arguments when the motive is a function type such as `Nat.mul`). Smart
    /// unfolding keeps the corresponding call folded on a variable tail.
    /// Open the checked body only against its own recursor shape. The
    /// worklist still compares all arguments, including the two tails.
    fn faces_recursive_result(
        &mut self,
        candidate: &DeltaCandidate,
        other: &Expr,
    ) -> Result<bool, UnificationError> {
        let mut receiver = other;
        let mut saw_app_or_proj = false;
        let mut projected = false;
        loop {
            match receiver.node() {
                ExprNode::MData { expr, .. } => {
                    self.meter.node()?;
                    receiver = expr;
                }
                ExprNode::App { f, .. } => {
                    self.meter.node()?;
                    saw_app_or_proj = true;
                    receiver = f;
                }
                ExprNode::Proj { expr, .. } => {
                    self.meter.node()?;
                    saw_app_or_proj = true;
                    projected = true;
                    receiver = expr;
                }
                _ => break,
            }
        }
        if !saw_app_or_proj {
            return Ok(false);
        }
        let ExprNode::Const { name: rec_name, .. } = receiver.node() else {
            return Ok(false);
        };
        let Some(ConstantInfo::Rec(rec)) = self.work.env.find(rec_name) else {
            return Ok(false);
        };
        let mut head = &candidate.value;
        loop {
            match head.node() {
                ExprNode::Lam { body, .. } => {
                    self.meter.node()?;
                    head = body;
                }
                ExprNode::MData { expr, .. } => {
                    self.meter.node()?;
                    head = expr;
                }
                ExprNode::LetE {
                    decl_name, body, ..
                } if crate::source::structural_obligation_parameters(decl_name).is_some() => {
                    self.meter.node()?;
                    head = body;
                }
                _ => break,
            }
        }
        while let ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } = head.node() {
            self.meter.node()?;
            head = f;
        }
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(false);
        };
        if !projected {
            return Ok(name == rec_name);
        }
        for family in &rec.all {
            self.meter.node()?;
            if *name == Name::str(family.clone(), "brecOn")
                || matches!(
                    name.leaf_view(),
                    fln_core::name::LeafView::Str(leaf)
                        if leaf.starts_with("brecOn_") && name.parent() == *family
                )
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The ordinary conversion rung from the pin's `isDefEqDelta` and
    /// `unfoldDefEq` (Meta/ExprDefEq.lean). Quick metavariable assignments have
    /// already run. Prefer keeping a projection folded, then unfolding reducible
    /// definitions and then greater definitional height for ground terms. Each resulting
    /// equation returns to the metered worklist; we never force both complete
    /// normal forms before comparing them. Metavariable argument congruence
    /// has already had its reversible trial before this rung.
    pub(super) fn lazy_delta(
        &mut self,
        left: &Expr,
        right: &Expr,
        locals: &LocalContext,
    ) -> Result<Option<(Expr, Expr)>, UnificationError> {
        if self.budget.transparency != UnificationTransparency::Default {
            return Ok(None);
        }
        let mut left_candidate = self.delta_candidate_with_locals(left, locals)?;
        let mut right_candidate = self.delta_candidate_with_locals(right, locals)?;
        if left_candidate.is_none() && right_candidate.is_none() {
            // Distinct stuck matchers (e.g. `Option.get!.match_1` vs `Option.getD.match_1`,
            // or a stuck matcher against `casesOn`/`rec`) cannot unify by head congruence;
            // unfold them here (matching Lean's `isDefEqApp` unfolding bare matcher heads
            // in `ExprDefEq.lean:2339`). Same-head stuck matchers remain folded.
            let raw_left = self.delta_candidate(left)?;
            let raw_right = self.delta_candidate(right)?;
            let head_is_eliminator = |expr: &Expr| {
                let mut cursor = expr;
                while let ExprNode::App { f, .. } = cursor.node() {
                    cursor = f;
                }
                matches!(cursor.node(), ExprNode::Const { name, .. }
                if matches!(
                    name.leaf_view(),
                    fln_core::name::LeafView::Str("casesOn" | "rec" | "recOn")
                ))
            };
            match (raw_left, raw_right) {
                (Some(l), Some(r))
                    if l.name != r.name
                        && (crate::source::matcher::journal::matcher_shaped(&l.name)
                            || crate::source::matcher::journal::matcher_shaped(&r.name)) =>
                {
                    left_candidate = Some(l);
                    right_candidate = Some(r);
                }
                (Some(l), None)
                    if (crate::source::matcher::journal::matcher_shaped(&l.name)
                        && head_is_eliminator(right))
                        || self.faces_recursive_result(&l, right)? =>
                {
                    left_candidate = Some(l);
                }
                (None, Some(r))
                    if (crate::source::matcher::journal::matcher_shaped(&r.name)
                        && head_is_eliminator(left))
                        || self.faces_recursive_result(&r, left)? =>
                {
                    right_candidate = Some(r);
                }
                _ => {}
            }
        }
        let (left_candidate, right_candidate) = match (left_candidate, right_candidate) {
            (None, None) => return Ok(None),
            (Some(candidate), None) => {
                return Ok(Some((self.unfold_delta(candidate)?, right.clone())));
            }
            (None, Some(candidate)) => {
                return Ok(Some((left.clone(), self.unfold_delta(candidate)?)));
            }
            (Some(left), Some(right)) => (left, right),
        };
        let same_name = left_candidate.name == right_candidate.name;
        if same_name
            && !left.has_expr_mvar()
            && !right.has_expr_mvar()
            && !left.has_level_mvar()
            && !right.has_level_mvar()
            && self.same_head_stuck_caseson_refused(&left_candidate, &right_candidate, locals)?
        {
            return Err(UnificationError::Deferred(
                UnificationDeferred::UnsupportedEquation,
            ));
        }
        if !same_name {
            if let Some(unpacked_left) =
                self.packed_instance_of(left, &right_candidate.name, locals)?
            {
                return Ok(Some((unpacked_left, right.clone())));
            }
            if let Some(unpacked_right) =
                self.packed_instance_of(right, &left_candidate.name, locals)?
            {
                return Ok(Some((left.clone(), unpacked_right)));
            }
        }
        // unfoldNonProjFnDefEq: in p.x =?= wrap (Foo.mk a h).x, opening
        // both heads can erase the receiver before congruence can infer p.
        // The non-projection sorts first and is unfolded alone.
        let projection_order = if !same_name && self.budget.proj {
            self.is_generated_projection(&left_candidate.name)?
                .cmp(&self.is_generated_projection(&right_candidate.name)?)
        } else {
            std::cmp::Ordering::Equal
        };
        let preference = if !projection_order.is_eq() {
            projection_order
        } else if !same_name && left_candidate.reducible != right_candidate.reducible {
            if left_candidate.reducible {
                std::cmp::Ordering::Less
            } else {
                std::cmp::Ordering::Greater
            }
        } else if !same_name && !left.has_expr_mvar() && !right.has_expr_mvar() {
            // Declaration.lean: ReducibilityHints.compare orders abbreviations
            // first, regular heights in descending order, and opaque hints last.
            match (left_candidate.hints, right_candidate.hints) {
                (ReducibilityHints::Abbrev, ReducibilityHints::Abbrev)
                | (ReducibilityHints::Opaque, ReducibilityHints::Opaque) => {
                    std::cmp::Ordering::Equal
                }
                (ReducibilityHints::Abbrev, _) | (_, ReducibilityHints::Opaque) => {
                    std::cmp::Ordering::Less
                }
                (_, ReducibilityHints::Abbrev) | (ReducibilityHints::Opaque, _) => {
                    std::cmp::Ordering::Greater
                }
                (ReducibilityHints::Regular(left), ReducibilityHints::Regular(right)) => {
                    right.cmp(&left)
                }
            }
        } else {
            std::cmp::Ordering::Equal
        };
        match preference {
            std::cmp::Ordering::Less => {
                Ok(Some((self.unfold_delta(left_candidate)?, right.clone())))
            }
            std::cmp::Ordering::Greater => {
                Ok(Some((left.clone(), self.unfold_delta(right_candidate)?)))
            }
            std::cmp::Ordering::Equal => {
                // `unfoldComparingHeadsDefEq` (`Lean/Meta/ExprDefEq.lean:1727-1760`):
                // when distinct definitions tie (or contain metavariables), prefer
                // unfolding whichever side exposes the other side's head constant
                // (e.g. `Nat.ble ?n ?m =?= Nat.blt x y` unfolds only `Nat.blt`).
                let left_unfolded = self.unfold_delta(left_candidate)?;
                if !same_name && same_head_const(&left_unfolded, right) {
                    return Ok(Some((left_unfolded, right.clone())));
                }
                let right_unfolded = self.unfold_delta(right_candidate)?;
                if !same_name && same_head_const(left, &right_unfolded) {
                    return Ok(Some((left.clone(), right_unfolded)));
                }
                Ok(Some((left_unfolded, right_unfolded)))
            }
        }
    }

    /// The pin's `isDefEqDeltaStep` for matching primitive projections.
    /// Unlike ordinary delta ordering, this uses definitional height even when
    /// receivers contain holes, and never gives generated projections priority.
    pub(super) fn projection_delta_step(
        &mut self,
        left: &Expr,
        right: &Expr,
        locals: &LocalContext,
    ) -> Result<Option<(Expr, Expr)>, UnificationError> {
        let (left_candidate, right_candidate) = match (
            self.delta_candidate_with_locals(left, locals)?,
            self.delta_candidate_with_locals(right, locals)?,
        ) {
            (None, None) => return Ok(None),
            (Some(candidate), None) => {
                return Ok(Some((self.unfold_delta(candidate)?, right.clone())));
            }
            (None, Some(candidate)) => {
                return Ok(Some((left.clone(), self.unfold_delta(candidate)?)));
            }
            (Some(left), Some(right)) => (left, right),
        };
        let preference = match (left_candidate.hints, right_candidate.hints) {
            (ReducibilityHints::Abbrev, ReducibilityHints::Abbrev)
            | (ReducibilityHints::Opaque, ReducibilityHints::Opaque) => std::cmp::Ordering::Equal,
            (ReducibilityHints::Abbrev, _) | (_, ReducibilityHints::Opaque) => {
                std::cmp::Ordering::Less
            }
            (_, ReducibilityHints::Abbrev) | (ReducibilityHints::Opaque, _) => {
                std::cmp::Ordering::Greater
            }
            (ReducibilityHints::Regular(left), ReducibilityHints::Regular(right)) => {
                right.cmp(&left)
            }
        };
        match preference {
            std::cmp::Ordering::Less => {
                Ok(Some((self.unfold_delta(left_candidate)?, right.clone())))
            }
            std::cmp::Ordering::Greater => {
                Ok(Some((left.clone(), self.unfold_delta(right_candidate)?)))
            }
            std::cmp::Ordering::Equal => Ok(Some((
                self.unfold_delta(left_candidate)?,
                self.unfold_delta(right_candidate)?,
            ))),
        }
    }

    /// Mirrors Lean's `packedInstanceOf?` (`Lean/Meta/ExprDefEq.lean:1820-1827`):
    /// unpack a class projection one step at a time while the resulting head is
    /// still a class projection, returning the first intermediate whose head
    /// matches `target_head` (e.g. `@Alternative.toApplicative Option instAlternativeOption`
    /// -> `@Monad.toApplicative Option instMonadOption` to align with
    /// `@Monad.toApplicative Option ?inst` before eager WHNF destroys it).
    pub(super) fn packed_instance_of(
        &mut self,
        expr: &Expr,
        target_head: &Name,
        locals: &LocalContext,
    ) -> Result<Option<Expr>, UnificationError> {
        if !self.budget.proj || !self.budget.beta {
            return Ok(None);
        }
        let mut current = expr.clone();
        for _ in 0..16 {
            self.meter.tick()?;
            let mut head = current.clone();
            let mut arguments = Vec::new();
            loop {
                self.meter.node()?;
                match head.node() {
                    ExprNode::App { f, a } => {
                        arguments.push(a.clone());
                        head = f.clone();
                    }
                    ExprNode::MData { expr, .. } => head = expr.clone(),
                    _ => break,
                }
            }
            let ExprNode::Const { name, levels } = head.node() else {
                return Ok(None);
            };
            let Some(ConstantInfo::Defn(definition)) = self.work.env.find(name) else {
                return Ok(None);
            };
            if definition.safety != DefinitionSafety::Safe
                || definition.base.level_params.len() != levels.len()
            {
                return Ok(None);
            }
            let Some(projection) =
                crate::records::projection::class_projection(&self.work.env, definition, || {
                    self.meter.node()
                })?
            else {
                return Ok(None);
            };
            if arguments.len() <= projection.parameters
                || crate::reducibility::table(&self.work.env)
                    .map_err(UnificationError::Reducibility)?
                    .status(name)
                    == crate::reducibility::Reducibility::Irreducible
                || !self
                    .projection_registry
                    .read(&self.work.env)
                    .map_err(UnificationError::InstanceRegistry)?
                    .is_class(&projection.structure)
            {
                return Ok(None);
            }
            let receiver = arguments[arguments.len() - projection.parameters - 1].clone();
            let saved_transparency = self.budget.transparency;
            if saved_transparency == UnificationTransparency::Implicit {
                self.budget.transparency = UnificationTransparency::Instances;
            }
            let reduced_receiver = self.whnf(&receiver, locals);
            self.budget.transparency = saved_transparency;
            let reduced_receiver = reduced_receiver?;
            let mut recv_head = reduced_receiver;
            let mut recv_args = Vec::new();
            loop {
                self.meter.node()?;
                match recv_head.node() {
                    ExprNode::App { f, a } => {
                        recv_args.push(a.clone());
                        recv_head = f.clone();
                    }
                    ExprNode::MData { expr, .. } => recv_head = expr.clone(),
                    _ => break,
                }
            }
            let Some(field) = crate::records::constructor_field(
                &self.work.env,
                &projection.structure,
                projection.index,
                &recv_head,
                &recv_args,
            ) else {
                return Ok(None);
            };
            arguments.truncate(arguments.len() - projection.parameters - 1);
            let applied = self.apply_exposed_function(field, &mut arguments)?;
            let rebuilt = self.rebuild_application(applied, arguments)?;
            let next = self.whnf_with_lazy_outer_delta(&rebuilt, locals, true)?;
            let mut next_head = &next;
            while let ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } = next_head.node() {
                next_head = f;
            }
            if matches!(next_head.node(), ExprNode::Const { name, .. } if name == target_head) {
                return Ok(Some(next));
            }
            current = next;
        }
        Ok(None)
    }

    /// At `Instances` transparency, a stuck class field call `Mul.mul α inst a b`
    /// stays named while an identical field projected from a structure instance
    /// (`inst.1 a b`) is an `Expr::Proj`. When one side is already a kernel
    /// projection `(S, i)` and the other side is that exact generated class
    /// projection function (not `@[irreducible]`), lower the named call to the
    /// same `Expr::Proj` so the two spellings align without arity peeling.
    pub(super) fn align_class_projection_with_proj(
        &mut self,
        left: &Expr,
        right: &Expr,
    ) -> Result<Option<(Expr, Expr)>, UnificationError> {
        if !self.budget.proj || !self.budget.beta || !self.budget.transparency.projects_instances()
        {
            return Ok(None);
        }
        if let Some((structure, idx)) = self.proj_application_head(left)?
            && let Some(rewritten) = self.lower_matching_class_proj(right, &structure, idx)?
            && !self.preserve_eta_receiver(left)
        {
            return Ok(Some((left.clone(), rewritten)));
        }
        if let Some((structure, idx)) = self.proj_application_head(right)?
            && let Some(rewritten) = self.lower_matching_class_proj(left, &structure, idx)?
            && !self.preserve_eta_receiver(right)
        {
            return Ok(Some((rewritten, right.clone())));
        }
        Ok(None)
    }

    fn proj_application_head(
        &mut self,
        mut expr: &Expr,
    ) -> Result<Option<(Name, u64)>, UnificationError> {
        loop {
            self.meter.node()?;
            match expr.node() {
                ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } => expr = f,
                ExprNode::Proj {
                    struct_name, idx, ..
                } => return Ok(Some((struct_name.clone(), *idx))),
                _ => return Ok(None),
            }
        }
    }

    fn lower_matching_class_proj(
        &mut self,
        mut expr: &Expr,
        structure: &Name,
        idx: u64,
    ) -> Result<Option<Expr>, UnificationError> {
        let mut args = Vec::new();
        let (name, levels) = loop {
            self.meter.node()?;
            match expr.node() {
                ExprNode::App { f, a } => {
                    args.push(a.clone());
                    expr = f;
                }
                ExprNode::MData { expr: inner, .. } => expr = inner,
                ExprNode::Const { name, levels } => break (name, levels),
                _ => return Ok(None),
            }
        };
        let Some(ConstantInfo::Defn(definition)) = self.work.env.find(name) else {
            return Ok(None);
        };
        if definition.base.level_params.len() != levels.len() {
            return Ok(None);
        }
        let Some(projection) =
            crate::records::projection::class_projection(&self.work.env, definition, || {
                self.meter.node()
            })?
        else {
            return Ok(None);
        };
        if projection.structure != *structure
            || projection.index != idx
            || args.len() <= projection.parameters
            || crate::reducibility::table(&self.work.env)
                .map_err(UnificationError::Reducibility)?
                .status(name)
                == crate::reducibility::Reducibility::Irreducible
            || !self
                .projection_registry
                .read(&self.work.env)
                .map_err(UnificationError::InstanceRegistry)?
                .is_class(&projection.structure)
        {
            return Ok(None);
        }
        args.reverse();
        let mut projected = Expr::proj(
            projection.structure,
            projection.index,
            args[projection.parameters].clone(),
        );
        for extra in &args[projection.parameters + 1..] {
            self.meter.node()?;
            projected = Expr::app(projected, extra.clone());
        }
        Ok(Some(projected))
    }

    fn iota(
        &mut self,
        rec_head: &Expr,
        recursor: &RecursorVal,
        arguments: &[Expr],
        prefix: usize,
        major_head: &Expr,
        major_arguments: &[Expr],
    ) -> Result<Option<k::Candidate>, UnificationError> {
        // Earlier equations may have assigned universe metavariables. Resolve
        // them before checking compatibility, without assigning holes merely
        // to enable a reduction.
        let rec_head = self.instantiate(rec_head)?;
        let major_head = self.instantiate(major_head)?;
        let compact = self.nat_literal_major(recursor, &major_head, major_arguments)?;
        let (major_head, major_arguments) = match &compact {
            Some((head, arguments)) => (head, arguments.as_slice()),
            None => (&major_head, major_arguments),
        };
        let ExprNode::Const { levels, .. } = rec_head.node() else {
            return Ok(None);
        };
        let ExprNode::Const {
            name: constructor_name,
            levels: constructor_levels,
        } = major_head.node()
        else {
            return Ok(None);
        };
        let Some(ConstantInfo::Ctor(ctor)) = self.work.env.find(constructor_name) else {
            return Ok(None);
        };
        // `all` names the main block. A restored nested auxiliary instead
        // eliminates its original container, with its own parameters and
        // universes. Its actual major-domain equation is checked below.
        let family_name = &ctor.induct;
        let Some(ConstantInfo::Induct(family)) = self.work.env.find(family_name) else {
            return Ok(None);
        };
        let Some(ConstantInfo::Induct(owner)) = recursor
            .all
            .first()
            .and_then(|name| self.work.env.find(name))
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
        let nested = count(owner.num_nested)?;
        for (rule, constructor) in recursor.rules.iter().zip(&family.ctors) {
            self.meter.node()?;
            if &rule.ctor != constructor {
                return Ok(None);
            }
        }
        for _ in &family.base.level_params {
            self.meter.node()?;
        }
        let mut members = HashSet::new();
        let mut minors = 0usize;
        for member in &recursor.all {
            self.meter.node()?;
            let Some(ConstantInfo::Induct(info)) = self.work.env.find(member) else {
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
                .ok_or(UnificationError::ExpressionScope)?;
        }
        let all_minors = count(recursor.num_minors)?;
        let auxiliary = !members.contains(family_name);
        if (auxiliary && nested == 0)
            || Some(count(recursor.num_motives)?) != members.len().checked_add(nested)
            || (nested == 0 && all_minors != minors)
            || (nested != 0 && all_minors <= minors)
            || (recursor.base.level_params != owner.base.level_params
                && (recursor.base.level_params.len() != owner.base.level_params.len() + 1
                    || recursor.base.level_params[1..] != owner.base.level_params))
        {
            return Ok(None);
        }
        let params = count(ctor.num_params)?;
        let fields = count(ctor.num_fields)?;
        if ctor.is_unsafe
            || &ctor.induct != family_name
            || ctor.num_params != family.num_params
            || !family.ctors.contains(constructor_name)
            || ctor.base.level_params != family.base.level_params
            || ctor.base.level_params.len() != constructor_levels.len()
            || params.checked_add(fields) != Some(major_arguments.len())
        {
            return Ok(None);
        }
        if !auxiliary {
            let expected_levels = if recursor.base.level_params == family.base.level_params {
                Some(levels.as_slice())
            } else if recursor.base.level_params.len() == family.base.level_params.len() + 1
                && recursor.base.level_params[1..] == family.base.level_params
                && levels.len() == constructor_levels.len() + 1
            {
                Some(&levels[1..])
            } else {
                None
            };
            let Some(expected_levels) = expected_levels else {
                return Ok(None);
            };
            if expected_levels.len() != constructor_levels.len() {
                return Ok(None);
            }
            for (expected, actual) in expected_levels.iter().zip(constructor_levels) {
                let expected = simplify_level(expected, &mut self.meter)?;
                let actual = simplify_level(actual, &mut self.meter)?;
                if !same_levels(&expected, &actual, &mut self.meter)? {
                    return Ok(None);
                }
            }
        }
        let pending = if auxiliary {
            let constructor = ctor.clone();
            let Some(equation) = self.nested_major_equation(
                recursor,
                levels,
                arguments,
                &constructor,
                constructor_levels,
                major_arguments,
            )?
            else {
                return Ok(None);
            };
            vec![equation]
        } else {
            Vec::new()
        };
        let mut selected = None;
        for rule in &recursor.rules {
            self.meter.node()?;
            if &rule.ctor == constructor_name {
                if count(rule.nfields)? != fields {
                    return Ok(None);
                }
                selected = Some(rule.rhs.clone());
                break;
            }
        }
        let Some(rhs) = selected else {
            return Ok(None);
        };
        if rhs.has_fvar() || rhs.has_expr_mvar() || rhs.has_level_mvar() {
            self.scan(&rhs)?;
        }
        let mut result = crate::universe::parameters::instantiate(
            || self.meter.node(),
            || UnificationError::ExpressionScope,
            &rhs,
            &recursor.base.level_params,
            levels,
        )?;
        for argument in arguments
            .iter()
            .rev()
            .take(prefix)
            .chain(major_arguments.iter().rev().skip(params))
        {
            self.meter.node()?;
            result = Expr::app(result, argument.clone());
        }
        Ok(Some(k::Candidate { pending, result }))
    }

    /// Compare a specialized container's actual type without assigning holes.
    /// The enclosing reduction machine evaluates this equation on its heap
    /// continuations, using the caller's transparency just like the K guard.
    fn nested_major_equation(
        &mut self,
        recursor: &RecursorVal,
        levels: &[Level],
        arguments: &[Expr],
        constructor: &fln_env::constants::ConstructorVal,
        constructor_levels: &[Level],
        constructor_arguments: &[Expr],
    ) -> Result<Option<(Expr, Expr)>, UnificationError> {
        let (_, major) = recursor_positions(recursor)?;
        if major >= arguments.len() {
            return Ok(None);
        }
        if recursor.base.type_.has_fvar()
            || recursor.base.type_.has_expr_mvar()
            || recursor.base.type_.has_level_mvar()
        {
            self.scan(&recursor.base.type_)?;
        }
        let mut telescope = crate::universe::parameters::instantiate(
            || self.meter.node(),
            || UnificationError::ExpressionScope,
            &recursor.base.type_,
            &recursor.base.level_params,
            levels,
        )?;
        for argument in arguments.iter().rev().take(major) {
            self.meter.node()?;
            let ExprNode::ForallE { body, .. } = telescope.node() else {
                return Ok(None);
            };
            telescope = self.substitute(body, argument)?;
        }
        let ExprNode::ForallE { binder_type, .. } = telescope.node() else {
            return Ok(None);
        };
        let domain = self.instantiate(binder_type)?;
        if constructor.base.type_.has_fvar()
            || constructor.base.type_.has_expr_mvar()
            || constructor.base.type_.has_level_mvar()
        {
            self.scan(&constructor.base.type_)?;
        }
        let mut result = crate::universe::parameters::instantiate(
            || self.meter.node(),
            || UnificationError::ExpressionScope,
            &constructor.base.type_,
            &constructor.base.level_params,
            constructor_levels,
        )?;
        for argument in constructor_arguments.iter().rev() {
            self.meter.node()?;
            let ExprNode::ForallE { body, .. } = result.node() else {
                return Ok(None);
            };
            result = self.substitute(body, argument)?;
        }
        let result = self.instantiate(&result)?;
        Ok(Some((domain, result)))
    }

    /// Expose one constructor layer of a compact numeral, never a unary tree.
    /// The ordinary iota path still validates the recursor and selected rule.
    fn nat_literal_major(
        &mut self,
        recursor: &RecursorVal,
        head: &Expr,
        arguments: &[Expr],
    ) -> Result<Option<(Expr, Vec<Expr>)>, UnificationError> {
        let ExprNode::Lit {
            literal: Literal::Nat(value),
        } = head.node()
        else {
            return Ok(None);
        };
        if !arguments.is_empty() || recursor.all != [Name::from_components(["Nat"])] {
            return Ok(None);
        }
        self.meter.tick()?;
        let Declaration::Inductive(seed) = crate::seed::nat_inductive_seed_declaration() else {
            unreachable!("the canonical Nat seed is inductive");
        };
        let index = usize::from(!value.limbs_le().is_empty());
        // A familiar-looking name is not evidence of Nat's constructor laws.
        if self.work.env.find(&seed.types[0].base.name)
            != Some(&ConstantInfo::Induct(seed.types[0].clone()))
            || self.work.env.find(&seed.ctors[index].base.name)
                != Some(&ConstantInfo::Ctor(seed.ctors[index].clone()))
        {
            return Ok(None);
        }
        let fields = if index == 0 {
            Vec::new()
        } else {
            for _ in value.limbs_le() {
                self.meter.node()?;
            }
            let previous = fln_bignum::nat::BigNatView::from_limbs_le(value.limbs_le())
                .sub(fln_bignum::nat::BigNatView::from_limbs_le(&[1]));
            vec![Expr::lit(Literal::Nat(
                fln_bignum::interop::literal_from_bignat(&previous),
            ))]
        };
        Ok(Some((
            Expr::const_(seed.ctors[index].base.name.clone(), Vec::new()),
            fields,
        )))
    }

    /// True when `head` applied to `arguments` is a native-evaluable `Nat`
    /// arithmetic operation whose operands still mention an unassigned,
    /// not-yet-declined pending opaque instance hole (for example
    /// `Nat.pow 2 (OfNat.ofNat Nat 32 ?inst)` before `synthPending` solves
    /// `?inst := instOfNatNat 32`). Keeping the operation folded until
    /// `synthesize_pending` resolves `?inst` prevents premature delta unfolding
    /// into exponential `Nat.brecOn` / Peano recursor bodies.
    fn nat_op_has_pending_mvar(
        &mut self,
        head: &Expr,
        arguments: &[Expr],
    ) -> Result<bool, UnificationError> {
        if !self.pending.has_owner()
            || self.budget.transparency < UnificationTransparency::Implicit
            || !arguments.iter().any(|arg| arg.has_expr_mvar())
        {
            return Ok(false);
        }
        let Some(op) = self.nat_operation_signature(head, arguments.len())? else {
            return Ok(false);
        };
        if matches!(op, nat::NatOperation::Succ) {
            return Ok(false);
        }
        let generation = self.generation();
        let mut stack = Vec::new();
        for arg in arguments {
            if arg.has_expr_mvar() {
                stack.push(self.instantiate(arg)?);
            }
        }
        let mut seen = HashSet::new();
        let mut kept = Vec::new();
        while let Some(current) = stack.pop() {
            if !current.has_expr_mvar() || !seen.insert(current.allocation_identity()) {
                continue;
            }
            self.meter.node()?;
            if let ExprNode::MVar { id } = current.node() {
                if !self.work.mvars.is_assigned(id)
                    && self.pending.owns_pending(id)
                    && !self.pending.is_declined(id, generation)
                    && self.work.mvars.get_decl(id).is_some_and(|decl| {
                        decl.kind == MetavarKind::SyntheticOpaque
                            && decl.depth <= self.budget.max_metavar_depth
                    })
                {
                    return Ok(true);
                }
                continue;
            }
            stack.extend(children(&current).into_iter().flatten().cloned());
            kept.push(current);
        }
        Ok(false)
    }
}

/// The pin's `sameHeadSymbol` (`Lean/Meta/ExprDefEq.lean:1716-1719`): whether both
/// expressions have the same head constant (ignoring outer `MData` wrappers and
/// head beta redexes left by `unfold_delta` when `budget.beta` is enabled).
fn same_head_const(left: &Expr, right: &Expr) -> bool {
    fn head_const(mut expr: &Expr) -> Option<&Name> {
        let mut pending_args = 0usize;
        loop {
            match expr.node() {
                ExprNode::App { f, .. } => {
                    pending_args += 1;
                    expr = f;
                }
                ExprNode::MData { expr: inner, .. } => expr = inner,
                ExprNode::Lam { body, .. } if pending_args > 0 => {
                    pending_args -= 1;
                    expr = body;
                }
                ExprNode::Const { name, .. } => return Some(name),
                _ => return None,
            }
        }
    }
    matches!((head_const(left), head_const(right)), (Some(a), Some(b)) if a == b)
}
