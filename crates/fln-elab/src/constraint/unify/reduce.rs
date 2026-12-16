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

struct DeltaCandidate {
    name: Name,
    parameters: Vec<Name>,
    levels: Vec<Level>,
    value: Expr,
    arguments: Vec<Expr>,
    hints: ReducibilityHints,
    reducible: bool,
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

fn recursor_positions(recursor: &RecursorVal) -> Result<(usize, usize), UnificationError> {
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
                        && matches!(
                            name.parent().leaf_view(),
                            fln_core::name::LeafView::Str("Nat")
                        )
                        && name.parent().parent().is_anonymous();
                    if maybe_nat_op {
                        false
                    } else {
                        matches!(
                            self.work.env.find(name),
                            Some(
                                ConstantInfo::Induct(_)
                                    | ConstantInfo::Axiom(_)
                                    | ConstantInfo::Opaque(_)
                                    | ConstantInfo::Thm(_)
                                    | ConstantInfo::Ctor(_),
                            ) | None
                        )
                    }
                }
                _ => false,
            };
            if already_whnf {
                self.meter.tick()?;
                return Ok(expr.clone());
            }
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
                        continuations.push(Continuation::Projection {
                            structure: struct_name.clone(),
                            index: *idx,
                            arguments: std::mem::take(&mut args),
                            expanded_literal: false,
                            transparency,
                        });
                        // `whnfCoreAtDefEq` uses `yesWithDeltaI`: preserve
                        // ordinary receiver definitions until projection comparison
                        // can infer an unknown record from the whole receiver.
                        if lazy_projection_delta
                            && transparency > UnificationTransparency::Instances
                        {
                            transparency = UnificationTransparency::Instances;
                            std::mem::swap(&mut memo, &mut instance_memo);
                        }
                        (head, args, complete) =
                            self.demand(expr.clone(), &mut memo, &mut continuations)?;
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
                            (head, args, complete) =
                                self.demand(operand, &mut memo, &mut continuations)?;
                            continue;
                        }
                        match self.work.env.find(name) {
                            Some(ConstantInfo::Defn(definition))
                                if definition.safety == DefinitionSafety::Safe
                                    && definition.base.level_params.len() == levels.len()
                                    && (!lazy_outer_delta || !continuations.is_empty())
                                    && transparency
                                        .can_unfold(&self.work.env, name, definition.hints)
                                        .map_err(UnificationError::Reducibility)? =>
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
                                    (head, args, complete) =
                                        self.demand(receiver, &mut memo, &mut continuations)?;
                                    continue;
                                }
                                let value = definition.value.clone();
                                let parameters = definition.base.level_params.clone();
                                if self.nat_op_has_pending_mvar(&head, &args)? {
                                    break;
                                }
                                // Unfolding `Nat.add` or `Nat.sub` takes its smart-unfolding step instead.
                                if let Some(step) = self.nat_literal_step(&head, &args, locals)? {
                                    head = step;
                                    args.clear();
                                    continue;
                                }
                                self.scan(&value)?;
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
                                (head, args, complete) =
                                    self.demand(receiver, &mut memo, &mut continuations)?;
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
                                (head, args, complete) =
                                    self.demand(value, &mut memo, &mut continuations)?;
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
                                (head, args, complete) =
                                    self.demand(value, &mut memo, &mut continuations)?;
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
                        (head, args, complete) =
                            self.demand(right, &mut memo, &mut continuations)?;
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
                        (head, args, complete) =
                            self.resume_k_comparison(comparison, &mut memo, &mut continuations)?;
                        continue 'reduce;
                    }
                    Continuation::Remember { subject } => {
                        memo.remember(subject, &head, &args, &mut self.meter)?;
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
                                (head, args, complete) =
                                    self.demand(head, &mut memo, &mut continuations)?;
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
                        let reduced =
                            self.iota(&rec_head, &recursor, &outer, prefix, &head, &args)?;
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
                        let position = outer.len() - major - 1;
                        outer[position] = self.rebuild_application(head, args)?;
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
            return self.rebuild_application(head, args);
        }
    }

    fn resume_k_comparison(
        &mut self,
        mut comparison: Box<k::Comparison>,
        memo: &mut memo::DemandMemo,
        continuations: &mut Vec<Continuation>,
    ) -> Result<(Expr, Vec<Expr>, bool), UnificationError> {
        while let Some((left, right)) = comparison.candidate.pending.pop() {
            self.meter.node()?;
            if same_terms(&left, &right, &mut self.meter)? {
                continue;
            }
            continuations.push(Continuation::KLeft { comparison, right });
            return self.demand(left, memo, continuations);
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
        }))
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
        let Some(candidate) = self.delta_candidate(expr)? else {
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
        self.unfold_delta(candidate, locals).map(Some)
    }

    fn unfold_delta(
        &mut self,
        candidate: DeltaCandidate,
        locals: &LocalContext,
    ) -> Result<Expr, UnificationError> {
        // Default comparison delays outer delta until this rung. Use the same
        // smart step as eager WHNF: unfolding the compiled recursor instead can
        // expand a symbolic `n - k` before comparison ever sees its blocked head.
        let head = Expr::const_(candidate.name.clone(), candidate.levels.clone());
        if let Some(step) = self.nat_literal_step(&head, &candidate.arguments, locals)? {
            return Ok(step);
        }
        self.scan(&candidate.value)?;
        let value = crate::universe::parameters::instantiate(
            || self.meter.node(),
            || UnificationError::ExpressionScope,
            &candidate.value,
            &candidate.parameters,
            &candidate.levels,
        )?;
        let mut arguments = candidate.arguments;
        let value = self.apply_exposed_function(value, &mut arguments)?;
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
        let (Some(left_candidate), Some(right_candidate)) =
            (self.delta_candidate(left)?, self.delta_candidate(right)?)
        else {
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
        let unfolded = self.unfold_delta(candidate, locals)?;
        Ok(Some(if unfold_left {
            (unfolded, right.clone())
        } else {
            (left.clone(), unfolded)
        }))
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
        let left_candidate = self.delta_candidate(left)?;
        let right_candidate = self.delta_candidate(right)?;
        let (left_candidate, right_candidate) = match (left_candidate, right_candidate) {
            (None, None) => return Ok(None),
            (Some(candidate), None) => {
                return Ok(Some((self.unfold_delta(candidate, locals)?, right.clone())));
            }
            (None, Some(candidate)) => {
                return Ok(Some((left.clone(), self.unfold_delta(candidate, locals)?)));
            }
            (Some(left), Some(right)) => (left, right),
        };
        let same_name = left_candidate.name == right_candidate.name;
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
            std::cmp::Ordering::Less => Ok(Some((
                self.unfold_delta(left_candidate, locals)?,
                right.clone(),
            ))),
            std::cmp::Ordering::Greater => Ok(Some((
                left.clone(),
                self.unfold_delta(right_candidate, locals)?,
            ))),
            std::cmp::Ordering::Equal => {
                // `unfoldComparingHeadsDefEq` (`Lean/Meta/ExprDefEq.lean:1727-1760`):
                // when distinct definitions tie (or contain metavariables), prefer
                // unfolding whichever side exposes the other side's head constant
                // (e.g. `Nat.ble ?n ?m =?= Nat.blt x y` unfolds only `Nat.blt`).
                let left_unfolded = self.unfold_delta(left_candidate, locals)?;
                if !same_name && same_head_const(&left_unfolded, right) {
                    return Ok(Some((left_unfolded, right.clone())));
                }
                let right_unfolded = self.unfold_delta(right_candidate, locals)?;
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
        let (left_candidate, right_candidate) =
            match (self.delta_candidate(left)?, self.delta_candidate(right)?) {
                (None, None) => return Ok(None),
                (Some(candidate), None) => {
                    return Ok(Some((self.unfold_delta(candidate, locals)?, right.clone())));
                }
                (None, Some(candidate)) => {
                    return Ok(Some((left.clone(), self.unfold_delta(candidate, locals)?)));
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
            std::cmp::Ordering::Less => Ok(Some((
                self.unfold_delta(left_candidate, locals)?,
                right.clone(),
            ))),
            std::cmp::Ordering::Greater => Ok(Some((
                left.clone(),
                self.unfold_delta(right_candidate, locals)?,
            ))),
            std::cmp::Ordering::Equal => Ok(Some((
                self.unfold_delta(left_candidate, locals)?,
                self.unfold_delta(right_candidate, locals)?,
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
        self.scan(&rhs)?;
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
        self.scan(&recursor.base.type_)?;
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
        self.scan(&constructor.base.type_)?;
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
