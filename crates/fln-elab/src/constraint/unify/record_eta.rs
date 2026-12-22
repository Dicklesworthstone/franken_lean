//! Bounded structure eta for the native equation worklist (plan §10.2).
//!
//! Only saturated, safe, nonrecursive, nonindexed, Type-valued records take
//! this rung. A neutral's type selects the record; it is not inferred from the
//! constructor on the other side. Type/parameter/universe equations precede
//! field equations, including for empty records. Singleton projection inversion
//! uses the ordinary pattern solver to reconstruct an unknown non-class record.
//! Every child uses the ordinary solver, every assignment crosses the parent's
//! K1 barrier, and neither path has environment-publication authority.
mod projection;
mod unit_like;

use super::*;

struct RecordShape {
    name: Name,
    constructor: Name,
    level_params: Vec<Name>,
    family_type: Expr,
    constructor_type: Expr,
    parameters: usize,
    fields: usize,
}

struct RecordApplication {
    shape: RecordShape,
    type_: Expr,
    fields: Vec<Expr>,
}

/// Read-only eta decomposition. Keeping candidate construction separate from
/// solving lets head recovery compare these equations without assigning fields
/// or inverting singleton projections in its argument suffix.
pub(super) struct RecordEtaEquations {
    pub(super) constructor: Expr,
    pub(super) neutral: Expr,
    pub(super) children: Vec<Equation>,
}

const MAX_ETA_TYPE_CACHE_KEYS: usize = 4096;
const MAX_ETA_TYPE_CACHE_BUCKET: usize = 8;

fn lctx_prefix_matches(prefix: &[LocalDecl], locals: &LocalContext) -> bool {
    let decls = locals.decls();
    decls.len() >= prefix.len()
        && prefix.iter().zip(decls.iter()).all(|(x, y)| {
            x.id == y.id
                && x.type_.allocation_identity() == y.type_.allocation_identity()
                && x.value.as_ref().map(Expr::allocation_identity)
                    == y.value.as_ref().map(Expr::allocation_identity)
        })
}

/// Neutral type synthesis uses heap continuations even for nested projections
/// and applications of projected, function-valued fields.
enum NeutralTypeFrame {
    Application(Expr),
    Projection {
        node: Expr,
        structure: Name,
        index: u64,
        receiver: Expr,
    },
}

impl Engine<'_> {
    pub(super) fn record_eta(
        &mut self,
        left: &Expr,
        right: &Expr,
        locals: &LocalContext,
        pending: &mut VecDeque<Equation>,
    ) -> Result<bool, UnificationError> {
        if self.invert_singleton_projection(left, right, locals, pending)?
            || self.invert_singleton_projection(right, left, locals, pending)?
        {
            return Ok(true);
        }
        let Some(eta) = self.record_eta_equations(left, right, locals)? else {
            return self.unit_like_eta(left, right, locals, pending);
        };
        if self.preserve_pending_record_eta(
            &eta.constructor,
            &eta.neutral,
            locals,
            &eta.children,
        )? {
            return Ok(true);
        }
        // Full type first, then fields in declaration order. This order matters
        // when a later field's type depends on a parameter or an earlier field.
        for child in eta.children.into_iter().rev() {
            pending.push_front(child);
        }
        Ok(true)
    }

    /// Select only the existing safe, saturated Type-valued record fragment.
    /// This method meters work but never solves an equation or changes a store.
    pub(super) fn record_eta_equations(
        &mut self,
        left: &Expr,
        right: &Expr,
        locals: &LocalContext,
    ) -> Result<Option<RecordEtaEquations>, UnificationError> {
        let (left_head, left_args) = self.eta_spine(left)?;
        let (right_head, right_args) = self.eta_spine(right)?;
        // Constructor/constructor congruence is already handled by the caller.
        // Expanding both would only recreate the same field equations.
        let left_constructor = matches!(left_head.node(), ExprNode::Const { name, .. }
            if matches!(self.work.env.find(name), Some(ConstantInfo::Ctor(_))));
        let right_constructor = matches!(right_head.node(), ExprNode::Const { name, .. }
            if matches!(self.work.env.find(name), Some(ConstantInfo::Ctor(_))));
        if left_constructor == right_constructor {
            return Ok(None);
        }
        let (head, arguments, neutral, reversed) = if left_constructor {
            (left_head, left_args, right, false)
        } else {
            (right_head, right_args, left, true)
        };
        if self.budget.defer_delta_record_eta && self.has_delta_candidate(neutral)? {
            return Ok(None);
        }
        let Some(record) = self.eta_constructor(&head, arguments, locals)? else {
            return Ok(None);
        };
        let Some(neutral_type) = self.eta_neutral_type(neutral, locals)? else {
            return Ok(None);
        };
        let (type_head, parameters) = self.eta_spine(&neutral_type)?;
        let ExprNode::Const { name, levels } = type_head.node() else {
            // A later equation can reveal this type. Do not guess it now.
            return Ok(None);
        };
        if name != &record.shape.name
            || levels.len() != record.shape.level_params.len()
            || parameters.len() != record.shape.parameters
        {
            return Ok(None);
        }

        // Stage every child before changing the queue. In particular, a stop
        // while allocating projections cannot drop the original obligation.
        let mut children = Vec::new();
        let pair = if reversed {
            (neutral_type, record.type_)
        } else {
            (record.type_, neutral_type)
        };
        self.meter.node()?;
        children.push((pair.0, pair.1, locals.clone()));
        for (index, field) in record.fields.into_iter().enumerate() {
            self.meter.node()?;
            let index = u64::try_from(index).map_err(|_| UnificationError::ExpressionScope)?;
            let projection = Expr::proj(record.shape.name.clone(), index, neutral.clone());
            let pair = if reversed {
                (projection, field)
            } else {
                (field, projection)
            };
            children.push((pair.0, pair.1, locals.clone()));
        }
        let constructor = if reversed { right } else { left };
        Ok(Some(RecordEtaEquations {
            constructor: constructor.clone(),
            neutral: neutral.clone(),
            children,
        }))
    }

    /// Arguments are returned in application order. Traversal is iterative;
    /// metadata does not change the selected constant or its arity.
    fn eta_spine(&mut self, expr: &Expr) -> Result<(Expr, Vec<Expr>), UnificationError> {
        let mut head = expr.clone();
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
        arguments.reverse();
        Ok((head, arguments))
    }

    fn eta_shape(&mut self, name: &Name) -> Result<Option<RecordShape>, UnificationError> {
        self.meter.node()?;
        let Some(ConstantInfo::Induct(family)) = self.work.env.find(name) else {
            return Ok(None);
        };
        if family.is_unsafe
            || family.is_rec
            || family.is_reflexive
            || family.num_indices != 0
            || family.num_nested != 0
            || family.all.len() != 1
            || family.all.first() != Some(name)
            || family.ctors.len() != 1
            || &family.base.name != name
        {
            return Ok(None);
        }
        let Some(ConstantInfo::Ctor(constructor)) = self.work.env.find(&family.ctors[0]) else {
            return Ok(None);
        };
        if constructor.is_unsafe
            || constructor.cidx != 0
            || &constructor.induct != name
            || constructor.base.name != family.ctors[0]
            || constructor.num_params != family.num_params
            || constructor.base.level_params.len() != family.base.level_params.len()
        {
            return Ok(None);
        }
        // Charge proportional metadata before cloning it.
        for (constructor_level, family_level) in constructor
            .base
            .level_params
            .iter()
            .zip(&family.base.level_params)
        {
            self.meter.node()?;
            if constructor_level != family_level {
                return Ok(None);
            }
        }
        Ok(Some(RecordShape {
            name: name.clone(),
            constructor: constructor.base.name.clone(),
            level_params: family.base.level_params.clone(),
            family_type: family.base.type_.clone(),
            constructor_type: constructor.base.type_.clone(),
            parameters: usize::try_from(family.num_params)
                .map_err(|_| UnificationError::ExpressionScope)?,
            fields: usize::try_from(constructor.num_fields)
                .map_err(|_| UnificationError::ExpressionScope)?,
        }))
    }

    fn eta_specialize(
        &mut self,
        type_: &Expr,
        parameters: &[Name],
        levels: &[Level],
    ) -> Result<Expr, UnificationError> {
        self.scan(type_)?;
        crate::universe::parameters::instantiate(
            || self.meter.node(),
            || UnificationError::ExpressionScope,
            type_,
            parameters,
            levels,
        )
    }

    fn is_whnf_type_head(&self, expr: &Expr) -> bool {
        match expr.node() {
            ExprNode::Sort { .. }
            | ExprNode::ForallE { .. }
            | ExprNode::Lam { .. }
            | ExprNode::Lit { .. } => true,
            ExprNode::Const { .. } | ExprNode::App { .. } => {
                let mut cursor = expr;
                while let ExprNode::App { f, .. } = cursor.node() {
                    cursor = f;
                }
                matches!(
                    cursor.node(),
                    ExprNode::Const { name, .. }
                        if matches!(
                            self.work.env.find(name),
                            Some(ConstantInfo::Induct(_) | ConstantInfo::Ctor(_))
                        )
                )
            }
            _ => false,
        }
    }

    /// Shortest prefix of `locals` needed to determine `eta_neutral_type(expr, locals)`.
    /// In a well-typed local context, any local at index `k` only depends on locals `< k`,
    /// so later lambda/forall binders pushed after `prefix_len` cannot change the type of
    /// an outer neutral projection like `i.0.2.0`.
    fn eta_type_lctx_prefix_len(&self, expr: &Expr, locals: &LocalContext) -> usize {
        if expr.has_expr_mvar() {
            return locals.len();
        }
        if !expr.has_fvar() {
            return 0;
        }
        let decls = locals.decls();
        if decls.is_empty() {
            return 0;
        }
        let mut max_end = 0usize;
        if let Some((_, cached_facts)) = self.fact_cache.get(&expr.allocation_identity()) {
            for fvar in &cached_facts.fvars {
                match decls.iter().position(|d| &d.id == fvar) {
                    Some(idx) => max_end = max_end.max(idx + 1),
                    None => return decls.len(),
                }
            }
            return max_end;
        }
        // Quick stack walk for FVars without mutating fact_cache.
        let mut seen = HashSet::new();
        let mut stack = vec![expr];
        while let Some(cur) = stack.pop() {
            if !cur.has_fvar() || !seen.insert(cur.allocation_identity()) {
                continue;
            }
            match cur.node() {
                ExprNode::FVar { id } => match decls.iter().position(|d| &d.id == id) {
                    Some(idx) => max_end = max_end.max(idx + 1),
                    None => return decls.len(),
                },
                _ => stack.extend(children(cur).into_iter().flatten()),
            }
        }
        max_end
    }

    fn eta_type_cache_get(
        &mut self,
        expr: &Expr,
        locals: &LocalContext,
    ) -> Result<Option<Option<Expr>>, UnificationError> {
        let policy = self.eta_type_policy();
        if self.eta_type_cache_policy != Some(policy) {
            self.eta_type_cache.clear();
            self.eta_type_cache_policy = Some(policy);
            return Ok(None);
        }
        let key = expr.allocation_identity();
        let Some(bucket) = self.eta_type_cache.get(&key) else {
            return Ok(None);
        };
        for (_, cached_prefix, value) in bucket {
            if lctx_prefix_matches(cached_prefix, locals) {
                let out = value.clone();
                self.meter.tick()?;
                return Ok(Some(out));
            }
        }
        Ok(None)
    }

    fn eta_type_cache_put(&mut self, expr: &Expr, locals: &LocalContext, value: Option<Expr>) {
        let policy = self.eta_type_policy();
        if self.eta_type_cache_policy != Some(policy) {
            self.eta_type_cache.clear();
            self.eta_type_cache_policy = Some(policy);
        }
        let key = expr.allocation_identity();
        if !self.eta_type_cache.contains_key(&key)
            && self.eta_type_cache.len() >= MAX_ETA_TYPE_CACHE_KEYS
        {
            return;
        }
        let prefix_len = self.eta_type_lctx_prefix_len(expr, locals);
        let prefix = locals.decls()[..prefix_len].to_vec();
        let bucket = self.eta_type_cache.entry(key).or_default();
        if bucket.iter().any(|(_, existing, _)| {
            existing.len() == prefix.len() && lctx_prefix_matches(existing, locals)
        }) {
            return;
        }
        if bucket.len() >= MAX_ETA_TYPE_CACHE_BUCKET {
            return;
        }
        bucket.push((expr.clone(), prefix, value));
    }

    fn eta_apply_type(
        &mut self,
        mut type_: Expr,
        arguments: &[Expr],
        locals: &LocalContext,
    ) -> Result<Option<Expr>, UnificationError> {
        let mut remaining = arguments;
        while let Some((argument, rest)) = remaining.split_first() {
            self.meter.node()?;
            if type_.has_expr_mvar() || type_.has_level_mvar() {
                type_ = self.instantiate(&type_)?;
            }
            if !matches!(type_.node(), ExprNode::ForallE { .. }) {
                type_ = self.whnf(&type_, locals)?;
            }
            let ExprNode::ForallE { body, .. } = type_.node() else {
                return Ok(None);
            };
            // Every binder exposed syntactically, for the closed arguments, at once.
            let mut values = vec![argument.clone()];
            let mut body = body;
            remaining = rest;
            while let ExprNode::ForallE { body: inner, .. } = body.node()
                && let Some((next, rest)) = remaining.split_first()
                && !next.has_loose_bvars()
                && !values[0].has_loose_bvars()
            {
                self.meter.node()?;
                values.push(next.clone());
                body = inner;
                remaining = rest;
            }
            type_ = match values.as_slice() {
                [value] => self.substitute(body, value)?,
                values => self.substitute_many(body, values)?,
            };
        }
        if type_.has_expr_mvar() || type_.has_level_mvar() {
            type_ = self.instantiate(&type_)?;
        }
        Ok(Some(if self.is_whnf_type_head(&type_) {
            type_
        } else {
            self.whnf(&type_, locals)?
        }))
    }

    fn eta_constructor(
        &mut self,
        head: &Expr,
        mut arguments: Vec<Expr>,
        locals: &LocalContext,
    ) -> Result<Option<RecordApplication>, UnificationError> {
        let head = self.instantiate(head)?;
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Ctor(constructor)) = self.work.env.find(name) else {
            return Ok(None);
        };
        let family = constructor.induct.clone();
        let Some(shape) = self.eta_shape(&family)? else {
            return Ok(None);
        };
        let arity = shape
            .parameters
            .checked_add(shape.fields)
            .ok_or(UnificationError::ExpressionScope)?;
        if name != &shape.constructor
            || levels.len() != shape.level_params.len()
            || arguments.len() != arity
        {
            return Ok(None);
        }
        let family_type = self.eta_specialize(&shape.family_type, &shape.level_params, levels)?;
        let Some(sort) =
            self.eta_apply_type(family_type, &arguments[..shape.parameters], locals)?
        else {
            return Ok(None);
        };
        if !matches!(sort.node(), ExprNode::Sort { level } if level.is_never_zero()) {
            // Prop and unresolved Prop/Type choices are not this eta rule.
            return Ok(None);
        }
        let constructor_type =
            self.eta_specialize(&shape.constructor_type, &shape.level_params, levels)?;
        let Some(type_) = self.eta_apply_type(constructor_type, &arguments, locals)? else {
            return Ok(None);
        };
        let mut expected = Expr::const_(shape.name.clone(), levels.clone());
        for argument in &arguments[..shape.parameters] {
            self.meter.node()?;
            expected = Expr::app(expected, argument.clone());
        }
        expected = self.instantiate(&expected)?;
        if !same_terms(&type_, &expected, &mut self.meter)? {
            return Ok(None);
        }
        let fields = arguments.split_off(shape.parameters);
        Ok(Some(RecordApplication {
            shape,
            type_,
            fields,
        }))
    }

    /// Read the declared type without reducing its result. Assignment and
    /// record eta share the lookup, but only eta needs a normalized head.
    pub(super) fn declared_head_type(
        &mut self,
        head: &Expr,
        locals: &LocalContext,
    ) -> Result<Option<Expr>, UnificationError> {
        let type_ = match head.node() {
            ExprNode::Lit { literal } => {
                let carrier = match literal {
                    Literal::Nat(_) => "Nat",
                    Literal::Str(_) => "String",
                };
                Expr::const_(Name::from_components([carrier]), vec![])
            }
            ExprNode::FVar { id } => return Ok(locals.find(id).map(|local| local.type_.clone())),
            ExprNode::MVar { id } => {
                return Ok(self.work.mvars.get_decl(id).map(|decl| decl.type_.clone()));
            }
            ExprNode::Const { name, levels } => {
                let Some(info) = self.work.env.find(name) else {
                    return Ok(None);
                };
                let safe = match info {
                    ConstantInfo::Axiom(v) => !v.is_unsafe,
                    ConstantInfo::Defn(v) => v.safety == DefinitionSafety::Safe,
                    ConstantInfo::Opaque(v) => !v.is_unsafe,
                    ConstantInfo::Induct(v) => !v.is_unsafe,
                    ConstantInfo::Ctor(v) => !v.is_unsafe,
                    ConstantInfo::Rec(v) => !v.is_unsafe,
                    ConstantInfo::Thm(_) | ConstantInfo::Quot(_) => true,
                };
                let base = info.constant_val();
                if !safe || base.level_params.len() != levels.len() {
                    return Ok(None);
                }
                for _ in &base.level_params {
                    self.meter.node()?;
                }
                let parameters = base.level_params.clone();
                let type_ = base.type_.clone();
                self.eta_specialize(&type_, &parameters, levels)?
            }
            _ => return Ok(None),
        };
        Ok(Some(type_))
    }

    /// Synthesize a literal or neutral spine's type. This is a candidate-selection
    /// aid, not a type checker or an alternative to K1 assignment validation.
    /// Unknown heads, malformed applications and blocked types defer.
    pub(super) fn eta_neutral_type(
        &mut self,
        expr: &Expr,
        locals: &LocalContext,
    ) -> Result<Option<Expr>, UnificationError> {
        if let Some(cached) = self.eta_type_cache_get(expr, locals)? {
            return Ok(cached);
        }
        let mut head = expr.clone();
        let mut frames = Vec::new();
        let mut cached_head: Option<Option<Expr>> = None;
        loop {
            self.meter.node()?;
            if !frames.is_empty()
                && let Some(cached) = self.eta_type_cache_get(&head, locals)?
            {
                cached_head = Some(cached);
                break;
            }
            match head.node() {
                ExprNode::App { f, a } => {
                    frames.push(NeutralTypeFrame::Application(a.clone()));
                    head = f.clone();
                }
                ExprNode::Proj {
                    struct_name,
                    idx,
                    expr: inner,
                } => {
                    frames.push(NeutralTypeFrame::Projection {
                        node: head.clone(),
                        structure: struct_name.clone(),
                        index: *idx,
                        receiver: inner.clone(),
                    });
                    head = inner.clone();
                }
                ExprNode::MData { expr: inner, .. } => head = inner.clone(),
                _ => break,
            }
        }
        let type_ = match cached_head {
            Some(cached) => cached,
            None => self.declared_head_type(&head, locals)?,
        };
        let Some(mut type_) = type_ else {
            self.eta_type_cache_put(expr, locals, None);
            return Ok(None);
        };
        while let Some(frame) = frames.pop() {
            self.meter.node()?;
            let next = match frame {
                NeutralTypeFrame::Application(argument) => {
                    let mut batch = vec![argument];
                    while matches!(frames.last(), Some(NeutralTypeFrame::Application(_))) {
                        if let Some(NeutralTypeFrame::Application(next_arg)) = frames.pop() {
                            batch.push(next_arg);
                        }
                    }
                    self.eta_apply_type(type_, &batch, locals)?
                }
                NeutralTypeFrame::Projection {
                    node,
                    structure,
                    index,
                    receiver,
                } => {
                    let projected = match self
                        .eta_projection_type(type_, &structure, index, &receiver, locals)?
                    {
                        Some(field) => self.eta_apply_type(field, &[], locals)?,
                        None => None,
                    };
                    self.eta_type_cache_put(&node, locals, projected.clone());
                    projected
                }
            };
            let Some(next) = next else {
                self.eta_type_cache_put(expr, locals, None);
                return Ok(None);
            };
            type_ = next;
        }
        let result = self.eta_apply_type(type_, &[], locals)?;
        self.eta_type_cache_put(expr, locals, result.clone());
        Ok(result)
    }

    /// A dependent field's domain refers to earlier projections of this exact
    /// receiver. Substituting fresh, unrelated field locals here would allow
    /// parameter inference to escape the record that was actually projected.
    pub(super) fn eta_projection_type(
        &mut self,
        receiver_type: Expr,
        structure: &Name,
        index: u64,
        receiver: &Expr,
        locals: &LocalContext,
    ) -> Result<Option<Expr>, UnificationError> {
        let Some(receiver_type) = self.eta_apply_type(receiver_type, &[], locals)? else {
            return Ok(None);
        };
        let (head, parameters) = self.eta_spine(&receiver_type)?;
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        if name != structure {
            return Ok(None);
        }
        let Some(shape) = self.eta_shape(structure)? else {
            return Ok(None);
        };
        if parameters.len() != shape.parameters
            || levels.len() != shape.level_params.len()
            || index
                >= u64::try_from(shape.fields).map_err(|_| UnificationError::ExpressionScope)?
        {
            return Ok(None);
        }
        let family_type = self.eta_specialize(&shape.family_type, &shape.level_params, levels)?;
        let Some(sort) = self.eta_apply_type(family_type, &parameters, locals)? else {
            return Ok(None);
        };
        if !matches!(sort.node(), ExprNode::Sort { level } if level.is_never_zero()) {
            return Ok(None);
        }
        let constructor_type =
            self.eta_specialize(&shape.constructor_type, &shape.level_params, levels)?;
        let Some(mut type_) = self.eta_apply_type(constructor_type, &parameters, locals)? else {
            return Ok(None);
        };
        let mut selected = None;
        for prior in 0..shape.fields {
            self.meter.node()?;
            if type_.has_expr_mvar() || type_.has_level_mvar() {
                type_ = self.instantiate(&type_)?;
            }
            if !matches!(type_.node(), ExprNode::ForallE { .. }) {
                type_ = self.whnf(&type_, locals)?;
            }
            let ExprNode::ForallE {
                binder_type, body, ..
            } = type_.node()
            else {
                return Ok(None);
            };
            let prior = u64::try_from(prior).map_err(|_| UnificationError::ExpressionScope)?;
            if prior == index {
                selected = Some(binder_type.clone());
            }
            if body.has_loose_bvars() {
                self.meter.node()?;
                let field = Expr::proj(structure.clone(), prior, receiver.clone());
                type_ = self.substitute(body, &field)?;
            } else {
                type_ = body.clone();
            }
        }
        let Some(result) = self.eta_apply_type(type_, &[], locals)? else {
            return Ok(None);
        };
        // Metadata is not a license to infer a field of a different family.
        if !same_terms(&result, &receiver_type, &mut self.meter)? {
            return Ok(None);
        }
        Ok(selected)
    }
}
