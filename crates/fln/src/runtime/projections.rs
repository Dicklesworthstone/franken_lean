//! Bind source projections to the receiver's ground runtime layout.
//!
//! Source `Expr::Proj` names a family, not a specialization. Recover its type
//! while the original lambda/let telescope is still present, before catalog
//! extraction peels binders. This is post-admission representation selection,
//! not another checker: no executable receiver is reduced, copied or discarded.
use super::*;
use fln_core::expr::Literal;
use fln_core::level::Level;
mod affected;
pub(super) mod query;

// Types here are relative to the context *before* their binder was introduced.
// Lifting by index + 1 reopens a selected domain in the current context.
enum TypeFrame {
    Apply(Expr),
    Projection(Name, u64, Expr),
    Lambda(Name, Expr, BinderInfo),
    Let(Expr),
}

/// The inference worklist owns only its newly introduced domains. The two
/// borrowed prefixes are the caller's context and any Pi domains a surrounding
/// proposition query already opened. Indices still count from the end of the
/// complete telescope, independently of where its slices are stored.
fn type_local(index: u32, scopes: [&[Expr]; 3]) -> Option<&Expr> {
    let mut index = usize::try_from(index).ok()?;
    for scope in scopes {
        if index < scope.len() {
            return scope.get(scope.len() - 1 - index);
        }
        index -= scope.len();
    }
    None
}

enum ProjectionFrame {
    Visit(Expr),
    Keep(Expr),
    Remember(Expr, usize),
    Apply(usize),
    Lambda(Name, Expr, BinderInfo),
    LetValue(Name, Expr, Expr, bool),
    LetBody(Name, Expr, Expr, bool),
    Projection(Name, u64),
    NativeField(Expr),
}

impl Preparation<'_> {
    pub(super) fn history_projection_refold(
        &mut self,
        index: u64,
        receiver: &Expr,
    ) -> Result<Option<Expr>, IngressError> {
        if let Some(refolded) = self.nat_history_refold(index, receiver)? {
            return Ok(Some(refolded));
        }
        self.list_history_refold(index, receiver)
    }

    /// Unfold an admitted record projection without creating a callable
    /// wrapper around its selected field. Type/index arguments occur only in
    /// metadata; the receiver occurs exactly once and retains its evaluation.
    pub(super) fn projection_call(
        &mut self,
        head: &Expr,
        arguments: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        if let Some(replacement) = self.implemented_by_call(head, arguments)? {
            return Ok(Some(replacement));
        }
        if let Some(value) = self.array_call(head, arguments)? {
            return Ok(Some(value));
        }
        if let Some(getter) = self.thunk_call(head, arguments)? {
            return Ok(Some(getter));
        }
        if let Some(getter) = self.task_call(head, arguments)? {
            return Ok(Some(getter));
        }
        if let Some(value) = self.word_call(head, arguments)? {
            return Ok(Some(value));
        }
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Defn(definition)) = self.environment.find(name) else {
            return Ok(None);
        };
        let definition = definition.clone();
        if definition.safety != DefinitionSafety::Safe
            || definition.base.level_params.len() != levels.len()
        {
            return Ok(None);
        }
        let mut body = &definition.value;
        let mut arity = 0usize;
        while let ExprNode::Lam { body: inner, .. } = body.node() {
            self.tick()?;
            arity += 1;
            body = inner;
        }
        if arity == 0 || arguments.len() < arity {
            return Ok(None);
        }
        if !matches!(body.node(), ExprNode::Proj { expr, .. }
            if matches!(expr.node(), ExprNode::BVar { idx: 0 }))
        {
            return Ok(None);
        }
        let mut value =
            self.universe_instance(&definition.value, &definition.base.level_params, levels)?;
        let mut receiver_type = None;
        for (index, argument) in arguments[..arity].iter().enumerate() {
            self.tick()?;
            let ExprNode::Lam {
                binder_type, body, ..
            } = value.node()
            else {
                return Ok(None);
            };
            if index + 1 == arity {
                receiver_type = Some(binder_type.clone());
            }
            // Earlier value parameters may themselves be checked dictionaries,
            // as ForIn' carries its Membership dictionary before the receiver.
            // Only inert factory values may disappear with projection metadata;
            // a computed parameter keeps the ordinary strict runtime path.
            if index + 1 != arity
                && !self.type_parameter(binder_type)?
                && self.instance_factory_value(argument)?.is_none()
            {
                return Ok(None);
            }
            value = self.substitution(body, argument)?;
        }
        let ExprNode::Proj {
            struct_name,
            idx,
            expr,
        } = value.node()
        else {
            return Ok(None);
        };
        // Only expose a field when this administrative projection is fully
        // resolved. A dynamic receiver still needs the existing lexical,
        // signature-aware projection layout pass after specialization.
        if let Some(field) = self.executable_projection(struct_name, *idx, expr)? {
            return Ok(Some(
                arguments[arity..].iter().cloned().fold(field, Expr::app),
            ));
        }
        // A hidden-type field's projection function may have a dependent
        // result type. Select its checked runtime field interface from the
        // receiver's closed layout; the receiver still occurs exactly once.
        let Some(receiver_type) = receiver_type.filter(|type_| !type_.has_loose_bvars()) else {
            return Ok(None);
        };
        let Some((shape, field)) = self.projection_slot(&receiver_type, struct_name, *idx)? else {
            return Ok(None);
        };
        if self.value_type(&shape.source)? != Some(ValueType::Constructor)
            || self.value_type(&field)?.is_none()
        {
            return Ok(None);
        }
        let projected = Expr::proj(shape.projection(&shape.constructors[0]), *idx, expr.clone());
        Ok(Some(
            arguments[arity..]
                .iter()
                .cloned()
                .fold(projected, Expr::app),
        ))
    }

    /// Select only an administratively reducible field, then prepare any
    /// newly exposed logical body for execution. Static dictionary discovery
    /// still uses `static_projection` and retains its original type plane.
    pub(super) fn executable_projection(
        &mut self,
        family: &Name,
        index: u64,
        receiver: &Expr,
    ) -> Result<Option<Expr>, IngressError> {
        self.tick()?;
        if self.array_record_forbidden(family)? {
            let Some(type_) = self.projection_receiver_type(receiver, &[])? else {
                return Ok(None);
            };
            return self
                .array_projection_factory(&type_, family, index)
                .map(|factory| factory.map(|factory| Expr::app(factory, receiver.clone())));
        }
        if self.thunk_record_forbidden(family)? {
            let Some(type_) = self.projection_receiver_type(receiver, &[])? else {
                return Ok(None);
            };
            return self
                .thunk_projection_factory(&type_, family, index)
                .map(|factory| factory.map(|factory| Expr::app(factory, receiver.clone())));
        }
        if self.task_record_forbidden(family)? {
            let Some(type_) = self.projection_receiver_type(receiver, &[])? else {
                return Ok(None);
            };
            return self
                .task_projection_factory(&type_, family, index)
                .map(|factory| factory.map(|factory| Expr::app(factory, receiver.clone())));
        }
        if let Some(factory) = self.word_projection_factory(family, index)? {
            return Ok(Some(Expr::app(factory, receiver.clone())));
        }
        let key = specialize::closed(receiver).then(|| (family.clone(), index, receiver.clone()));
        if let Some(value) = key
            .as_ref()
            .and_then(|key| self.specializations.executable_projections.get(key))
        {
            return Ok(Some(value.clone()));
        }
        let field = if let Some(field) = self.static_projection(family, index, receiver)? {
            field
        } else if let Some(refolded) = self.history_projection_refold(index, receiver)? {
            // Index refinement can expose an unfolded course-of-values
            // scaffold under an existing projection, including a receiver
            // kept verbatim as a static argument (an equality endpoint). Its
            // history component has no runtime layout at any major; refold
            // the observed component to the admitted brecOn it unfolds.
            refolded
        } else {
            return Ok(None);
        };
        // The selected field can come from an unfolded logical definition,
        // not from the already-erased input tree. Reapply the representation
        // barrier before scheduling it as executable code: a nested record or
        // callback may still contain original proof fields. The closed static
        // receiver supplies the complete lexical context; no runtime receiver
        // is evaluated, duplicated or discarded by this step.
        let field = self.erase_proofs(&field, None)?;
        let field = self.lower_projections(&field)?;
        if let Some(key) = key
            && specialize::closed(&field)
        {
            self.tick()?;
            let entries = &mut self.specializations.executable_projections;
            let additional = usize::from(!entries.contains_key(&key));
            let observed = entries.len().saturating_add(additional);
            if observed > self.limits.max_nodes {
                return Err(IngressError::ResourceLimit {
                    resource: IngressResource::Nodes,
                    limit: self.limits.max_nodes,
                    observed,
                });
            }
            entries
                .try_reserve(additional)
                .map_err(|_| IngressError::AllocationFailure {
                    resource: IngressResource::Nodes,
                    requested: observed,
                })?;
            // The key includes even the receiver fields that selection drops.
            // Only completed, closed preparation is reusable. Runtime field
            // computations stay in the result at each original occurrence;
            // later layout discovery cannot roll back this completed prefix.
            entries.insert(key, field.clone());
        }
        Ok(Some(field))
    }

    /// Reconstruct a source type using explicit continuations. In particular,
    /// applications and nested projections do not recurse on the host stack.
    /// Unknown or genuinely dependent representations are left unsupported.
    pub(super) fn projection_receiver_type(
        &mut self,
        source: &Expr,
        context: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        self.projection_receiver_type_in(source, context, &[], 0)
    }

    /// `omitted_depth` retains the lexical size of an unrelated outer context
    /// which a closed enclosing query did not copy. No expression in this
    /// query can refer to those omitted locals, but new binders still count.
    pub(super) fn projection_receiver_type_in(
        &mut self,
        source: &Expr,
        context: &[Expr],
        suffix: &[Expr],
        omitted_depth: usize,
    ) -> Result<Option<Expr>, IngressError> {
        query::receiver_type(self, source, context, suffix, omitted_depth)
    }

    fn infer_receiver_type(
        &mut self,
        source: &Expr,
        context: &[Expr],
        suffix: &[Expr],
        omitted_depth: usize,
        dependency: &mut Option<query::Local>,
    ) -> Result<Option<Expr>, IngressError> {
        let depth = omitted_depth
            .saturating_add(context.len())
            .saturating_add(suffix.len());
        self.proof_context_depth(depth)?;
        let (context, suffix) = if specialize::closed(source) {
            (&[][..], &[][..])
        } else {
            (context, suffix)
        };
        let mut locals = Vec::new();
        let mut frames = Vec::new();
        let mut head = source.clone();
        let mut type_ = loop {
            self.tick()?;
            let frame = match head.node() {
                ExprNode::Sort { level } => {
                    break Expr::sort(
                        Level::succ(level.clone()).map_err(|_| unsupported("proof sort depth"))?,
                    );
                }
                ExprNode::BVar { idx } => {
                    let Some(domain) = type_local(*idx, [&locals, suffix, context]) else {
                        return Ok(None);
                    };
                    // This walk follows one head path. Its only possible
                    // read of the caller's telescope is this terminal slot;
                    // domains introduced along the path are already part of
                    // the exact source expression. Subsequent unwinding uses
                    // context-free type reduction and substitution only.
                    if let Some(index) = usize::try_from(*idx)
                        .ok()
                        .and_then(|index| index.checked_sub(locals.len()))
                    {
                        *dependency = Some(query::Local {
                            index,
                            domain: domain.clone(),
                        });
                    }
                    let amount = idx
                        .checked_add(1)
                        .ok_or_else(|| unsupported("projection local depth"))?;
                    break self.lift(domain, amount)?;
                }
                ExprNode::Const { name, levels } => {
                    let base = if let Some(info) = self.environment.find(name) {
                        info.constant_val().clone()
                    } else if let Some(definition) = self.specialized_definition(name) {
                        definition.base
                    } else {
                        return Ok(None);
                    };
                    if base.level_params.len() != levels.len() {
                        return Ok(None);
                    }
                    break self.universe_instance(&base.type_, &base.level_params, levels)?;
                }
                ExprNode::Lit {
                    literal: Literal::Nat(_),
                } => break Expr::const_(name("Nat"), vec![]),
                ExprNode::Lit {
                    literal: Literal::Str(_),
                } => break Expr::const_(name("String"), vec![]),
                ExprNode::MData { expr, .. } => {
                    head = expr.clone();
                    continue;
                }
                ExprNode::App { f, a } => {
                    let frame = TypeFrame::Apply(a.clone());
                    head = f.clone();
                    frame
                }
                ExprNode::Proj {
                    struct_name,
                    idx,
                    expr,
                } => {
                    let frame = TypeFrame::Projection(struct_name.clone(), *idx, expr.clone());
                    head = expr.clone();
                    frame
                }
                ExprNode::Lam {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => {
                    self.proof_context_depth(depth.saturating_add(locals.len()).saturating_add(1))?;
                    reserve(&mut locals, self.limits.max_context_depth)?;
                    locals.push(binder_type.clone());
                    let frame =
                        TypeFrame::Lambda(binder_name.clone(), binder_type.clone(), *binder_info);
                    head = body.clone();
                    frame
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    self.proof_context_depth(depth.saturating_add(locals.len()).saturating_add(1))?;
                    reserve(&mut locals, self.limits.max_context_depth)?;
                    locals.push(type_.clone());
                    let frame = TypeFrame::Let(value.clone());
                    head = body.clone();
                    frame
                }
                _ => return Ok(None),
            };
            reserve(&mut frames, self.limits.max_nodes)?;
            frames.push(frame);
        };
        let mut pending = Vec::new();
        while let Some(frame) = frames.pop() {
            self.tick()?;
            match frame {
                TypeFrame::Apply(argument) => {
                    // Peel consecutive Pi binders and substitute simultaneously
                    // only when head reduction, another frame, or completion
                    // needs the instantiated type. This avoids quadratic
                    // re-traversal of large earlier arguments across long spines.
                    if !matches!(type_.node(), ExprNode::ForallE { .. }) {
                        if !pending.is_empty() {
                            type_ = self.substitutions(&type_, &pending)?;
                            pending.clear();
                        }
                        type_ = self.type_head(&type_)?;
                    }
                    let ExprNode::ForallE { body, .. } = type_.node() else {
                        return Ok(None);
                    };
                    reserve(&mut pending, self.limits.max_nodes)?;
                    pending.push(argument);
                    type_ = body.clone();
                }
                other => {
                    if !pending.is_empty() {
                        type_ = self.substitutions(&type_, &pending)?;
                        pending.clear();
                    }
                    type_ = match other {
                        TypeFrame::Apply(_) => unreachable!(),
                        TypeFrame::Projection(family, index, receiver) => {
                            let Some(field) =
                                self.original_projection_type(&type_, &family, index, &receiver)?
                            else {
                                return Ok(None);
                            };
                            field
                        }
                        TypeFrame::Lambda(name, domain, info) => {
                            locals.pop();
                            Expr::forall_e(name, domain, type_, info)
                        }
                        TypeFrame::Let(value) => {
                            locals.pop();
                            self.substitution(&type_, &value)?
                        }
                    };
                }
            }
        }
        if !pending.is_empty() {
            type_ = self.substitutions(&type_, &pending)?;
        }
        Ok(Some(type_))
    }

    pub(super) fn projection_slot(
        &mut self,
        receiver_type: &Expr,
        structure: &Name,
        index: u64,
    ) -> Result<Option<(records::Shape, Expr)>, IngressError> {
        // Only the family head is needed here. Layout discovery erases value
        // parameters before normalizing the represented type; traversing their
        // computations first would defeat that boundary.
        let source = self.type_head(receiver_type)?;
        let (head, _) = self.spine(&source)?;
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(None);
        };
        let Some(shape) = self.record_shape(&source)? else {
            return Ok(None);
        };
        // An already-specialized projection can be visited a second time by
        // expression preparation. Its private key must still select this type.
        if name != structure
            && &shape.name != structure
            && !shape
                .constructors
                .iter()
                .any(|ctor| &shape.projection(ctor) == structure)
        {
            return Err(unsupported("projection receiver family mismatch"));
        }
        if shape.recursive || shape.constructors.len() != 1 {
            return Ok(None);
        }
        let index = usize::try_from(index).map_err(|_| unsupported("projection field index"))?;
        let Some(field) = shape.constructors[0].fields.get(index) else {
            return Err(unsupported(
                "projection field outside constructor telescope",
            ));
        };
        let field = field.clone();
        Ok(Some((shape, field)))
    }

    pub(super) fn lower_projections(&mut self, input: &Expr) -> Result<Expr, IngressError> {
        // Most scalar programs have no projections. Inspect their DAG once,
        // without rebuilding every application or reopening every binder. The
        // scan key is syntax only; actual layout selection is never memoized
        // without its lexical context.
        let mut scan = vec![input.clone()];
        let mut seen = HashSet::new();
        let mut found = false;
        while let Some(expr) = scan.pop() {
            // Each charged parent inspects at most two executable children.
            // Leaf expressions cannot contain a projection and need no table
            // entry or continuation of their own.
            if !matches!(
                expr.node(),
                ExprNode::App { .. }
                    | ExprNode::Lam { .. }
                    | ExprNode::LetE { .. }
                    | ExprNode::MData { .. }
                    | ExprNode::Proj { .. }
            ) {
                continue;
            }
            if seen.contains(&expr.allocation_identity()) {
                continue;
            }
            self.tick()?;
            seen.try_reserve(1)
                .map_err(|_| IngressError::AllocationFailure {
                    resource: IngressResource::Nodes,
                    requested: seen.len().saturating_add(1),
                })?;
            seen.insert(expr.allocation_identity());
            let mut push = |child: &Expr| -> Result<(), IngressError> {
                if !matches!(
                    child.node(),
                    ExprNode::App { .. }
                        | ExprNode::Lam { .. }
                        | ExprNode::LetE { .. }
                        | ExprNode::MData { .. }
                        | ExprNode::Proj { .. }
                ) {
                    return Ok(());
                }
                reserve(&mut scan, self.limits.max_nodes)?;
                scan.push(child.clone());
                Ok(())
            };
            match expr.node() {
                ExprNode::Proj { .. } => {
                    found = true;
                    break;
                }
                ExprNode::App { f, a } => {
                    push(a)?;
                    push(f)?;
                }
                ExprNode::Lam { body, .. } => push(body)?,
                ExprNode::LetE { value, body, .. } => {
                    push(value)?;
                    push(body)?;
                }
                ExprNode::MData { expr, .. } => push(expr)?,
                _ => {}
            }
        }
        if !found {
            return Ok(input.clone());
        }
        // Syntax absence is context-independent; projection layout selection
        // is not. Keep one DAG summary while its borrowed input pins every
        // source allocation. Unaffected subtrees keep all strict operations
        // and occurrences without expanding sharing into a tree of copies.
        let affected = affected::Affected::read(self, input)?;
        let mut tasks = vec![ProjectionFrame::Visit(input.clone())];
        let mut values = Vec::new();
        let mut locals = Vec::new();
        // Completed closed transformations are independent of the lexical
        // telescope. This shares analysis, never evaluation: each occurrence
        // remains in the returned expression with its original strict work.
        // The table cannot outlive this pass or its registered layout state.
        let mut closed = std::collections::HashMap::<Expr, Expr>::new();
        while let Some(task) = tasks.pop() {
            self.tick()?;
            // A remembered application adds at most four continuations.
            if tasks.len().saturating_add(4) > self.limits.max_nodes {
                return Err(IngressError::ResourceLimit {
                    resource: IngressResource::PendingTasks,
                    limit: self.limits.max_nodes,
                    observed: tasks.len().saturating_add(4),
                });
            }
            tasks
                .try_reserve(4)
                .map_err(|_| IngressError::AllocationFailure {
                    resource: IngressResource::PendingTasks,
                    requested: tasks.len().saturating_add(4),
                })?;
            reserve(&mut values, self.limits.max_nodes)?;
            match task {
                ProjectionFrame::Keep(expr) => values.push(expr),
                ProjectionFrame::Visit(expr) if !affected.contains(&expr) => values.push(expr),
                ProjectionFrame::Visit(expr) => {
                    if specialize::closed(&expr) {
                        if let Some(result) = closed.get(&expr) {
                            values.push(result.clone());
                            continue;
                        }
                        tasks.push(ProjectionFrame::Remember(expr.clone(), values.len()));
                    }
                    match expr.node() {
                        ExprNode::App { .. } => {
                            // Proof erasure retains admitted propositions and predicates
                            // as exact static arguments. Their logical projections must
                            // not reenter executable layout discovery here. Peel the
                            // application spine once, infer the head's type once, and
                            // batch earlier arguments with `substitutions` so long spines
                            // stay linear instead of re-inferring every prefix.
                            let mut head = &expr;
                            let mut args = Vec::new();
                            while let ExprNode::App { f, a } = head.node() {
                                if !args.is_empty() && closed.contains_key(head) {
                                    break;
                                }
                                self.tick()?;
                                reserve(&mut args, self.limits.max_nodes)?;
                                args.push(a.clone());
                                head = f;
                            }
                            args.reverse();
                            let last_affected = args.iter().rposition(|arg| affected.contains(arg));
                            let mut predicates = Vec::new();
                            if let Some(last_affected) = last_affected {
                                let mut type_ = self.projection_receiver_type(head, &locals)?;
                                let mut pending_substs = Vec::new();
                                for (index, arg) in args[..=last_affected].iter().enumerate() {
                                    self.tick()?;
                                    let mut predicate = false;
                                    if let Some(current) = &mut type_ {
                                        if !matches!(current.node(), ExprNode::ForallE { .. }) {
                                            if !pending_substs.is_empty() {
                                                *current =
                                                    self.substitutions(current, &pending_substs)?;
                                                pending_substs.clear();
                                            }
                                            *current = self.type_head(current)?;
                                        }
                                        if let ExprNode::ForallE {
                                            binder_type, body, ..
                                        } = current.node()
                                        {
                                            let binder_type = binder_type.clone();
                                            *current = body.clone();
                                            if affected.contains(arg) {
                                                if let Some(level) =
                                                    self.syntactic_sort_terminal(&binder_type)?
                                                {
                                                    predicate = level.is_zero();
                                                } else if !self.rigid_non_sort_head(&binder_type)? {
                                                    let domain = self.substitutions(
                                                        &binder_type,
                                                        &pending_substs,
                                                    )?;
                                                    predicate = self
                                                        .type_parameter_sort(&domain)?
                                                        .is_some_and(|level| level.is_zero());
                                                }
                                            }
                                            if index < last_affected {
                                                reserve(
                                                    &mut pending_substs,
                                                    self.limits.max_nodes,
                                                )?;
                                                pending_substs.push(arg.clone());
                                            }
                                        } else {
                                            type_ = None;
                                            pending_substs.clear();
                                        }
                                    }
                                    reserve(&mut predicates, self.limits.max_nodes)?;
                                    predicates.push(predicate);
                                }
                            }
                            let needed = args.len().saturating_add(2);
                            if tasks.len().saturating_add(needed) > self.limits.max_nodes {
                                return Err(IngressError::ResourceLimit {
                                    resource: IngressResource::PendingTasks,
                                    limit: self.limits.max_nodes,
                                    observed: tasks.len().saturating_add(needed),
                                });
                            }
                            tasks.try_reserve(needed).map_err(|_| {
                                IngressError::AllocationFailure {
                                    resource: IngressResource::PendingTasks,
                                    requested: tasks.len().saturating_add(needed),
                                }
                            })?;
                            tasks.push(ProjectionFrame::Apply(args.len()));
                            for (index, arg) in args.into_iter().enumerate().rev() {
                                let predicate = predicates.get(index).copied().unwrap_or(false);
                                tasks.push(if predicate || !affected.contains(&arg) {
                                    ProjectionFrame::Keep(arg)
                                } else {
                                    ProjectionFrame::Visit(arg)
                                });
                            }
                            tasks.push(ProjectionFrame::Visit(head.clone()));
                        }
                        ExprNode::Lam {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => {
                            reserve(&mut locals, self.limits.max_context_depth)?;
                            locals.push(binder_type.clone());
                            tasks.push(ProjectionFrame::Lambda(
                                binder_name.clone(),
                                binder_type.clone(),
                                *binder_info,
                            ));
                            tasks.push(ProjectionFrame::Visit(body.clone()));
                        }
                        ExprNode::LetE {
                            decl_name,
                            type_,
                            value,
                            body,
                            non_dep,
                        } => {
                            tasks.push(ProjectionFrame::LetValue(
                                decl_name.clone(),
                                type_.clone(),
                                body.clone(),
                                *non_dep,
                            ));
                            tasks.push(ProjectionFrame::Visit(value.clone()));
                        }
                        ExprNode::Proj {
                            struct_name,
                            idx,
                            expr: receiver,
                        } => {
                            let mut selector = struct_name.clone();
                            if let Some(factory) =
                                self.word_projection_factory(struct_name, *idx)?
                            {
                                tasks.push(ProjectionFrame::NativeField(factory));
                                tasks.push(ProjectionFrame::Visit(receiver.clone()));
                                continue;
                            }
                            if let Some(type_) = self.projection_receiver_type(receiver, &locals)? {
                                // Inlining can introduce a projection whose receiver's
                                // parameters still refer to an existential type field.
                                // Select the uniform layout before discarding that context.
                                let runtime_type = self.erase_hidden_types(&type_, &locals)?;
                                if let Some(factory) =
                                    self.array_projection_factory(&runtime_type, struct_name, *idx)?
                                {
                                    tasks.push(ProjectionFrame::NativeField(factory));
                                    tasks.push(ProjectionFrame::Visit(receiver.clone()));
                                    continue;
                                }
                                if let Some(factory) = self.string_byte_projection_factory(
                                    &runtime_type,
                                    struct_name,
                                    *idx,
                                )? {
                                    tasks.push(ProjectionFrame::NativeField(factory));
                                    tasks.push(ProjectionFrame::Visit(receiver.clone()));
                                    continue;
                                }
                                if let Some(factory) =
                                    self.thunk_projection_factory(&runtime_type, struct_name, *idx)?
                                {
                                    tasks.push(ProjectionFrame::NativeField(factory));
                                    tasks.push(ProjectionFrame::Visit(receiver.clone()));
                                    continue;
                                }
                                if let Some(factory) =
                                    self.task_projection_factory(&runtime_type, struct_name, *idx)?
                                {
                                    tasks.push(ProjectionFrame::NativeField(factory));
                                    tasks.push(ProjectionFrame::Visit(receiver.clone()));
                                    continue;
                                }
                                if let Some((shape, _)) =
                                    self.projection_slot(&runtime_type, struct_name, *idx)?
                                    && self.value_type(&shape.source)?
                                        == Some(ValueType::Constructor)
                                {
                                    selector = shape.name;
                                }
                            }
                            tasks.push(ProjectionFrame::Projection(selector, *idx));
                            tasks.push(ProjectionFrame::Visit(receiver.clone()));
                        }
                        ExprNode::MData { expr, .. } => {
                            tasks.push(ProjectionFrame::Visit(expr.clone()))
                        }
                        _ => values.push(expr.clone()),
                    }
                }
                ProjectionFrame::Remember(source, position) => {
                    if values.len() != position.saturating_add(1) {
                        return Err(unsupported("closed projection lowering result"));
                    }
                    let result = &values[position];
                    if specialize::closed(result) {
                        self.tick()?;
                        let observed = closed.len().saturating_add(1);
                        if observed > self.limits.max_nodes {
                            return Err(IngressError::ResourceLimit {
                                resource: IngressResource::Nodes,
                                limit: self.limits.max_nodes,
                                observed,
                            });
                        }
                        closed
                            .try_reserve(1)
                            .map_err(|_| IngressError::AllocationFailure {
                                resource: IngressResource::Nodes,
                                requested: observed,
                            })?;
                        closed.insert(source, result.clone());
                    }
                }
                ProjectionFrame::Apply(count) => {
                    let start = values
                        .len()
                        .checked_sub(count.saturating_add(1))
                        .ok_or_else(|| unsupported("projection preparation stack"))?;
                    let mut items = values.drain(start..);
                    let mut result = items
                        .next()
                        .ok_or_else(|| unsupported("projection preparation stack"))?;
                    for argument in items {
                        result = Expr::app(result, argument);
                    }
                    values.push(result);
                }
                ProjectionFrame::Lambda(name, type_, info) => {
                    let body = pop(&mut values)?;
                    locals.pop();
                    values.push(Expr::lam(name, type_, body, info));
                }
                ProjectionFrame::LetValue(name, type_, body, nondep) => {
                    let value = pop(&mut values)?;
                    reserve(&mut locals, self.limits.max_context_depth)?;
                    locals.push(type_.clone());
                    tasks.push(ProjectionFrame::LetBody(name, type_, value, nondep));
                    tasks.push(ProjectionFrame::Visit(body));
                }
                ProjectionFrame::LetBody(name, type_, value, nondep) => {
                    let body = pop(&mut values)?;
                    locals.pop();
                    values.push(Expr::let_e(name, type_, value, body, nondep));
                }
                ProjectionFrame::Projection(name, index) => {
                    let receiver = pop(&mut values)?;
                    values.push(Expr::proj(name, index, receiver));
                }
                ProjectionFrame::NativeField(factory) => {
                    let receiver = pop(&mut values)?;
                    values.push(Expr::app(factory, receiver));
                }
            }
        }
        if values.len() != 1 || !locals.is_empty() {
            return Err(unsupported("projection preparation stack"));
        }
        pop(&mut values)
    }
}

#[cfg(test)]
mod cache_tests;

#[cfg(test)]
mod tests {
    use super::*;
    fn record_engine() -> Engine {
        let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
        Engine::with_source_seed(limits).unwrap().into_complete().unwrap()
            .check_source_files(
                &[b"structure Box (A : Type) where\n  value : A\nstructure Other where\n  value : Nat"],
                &KVMap::new(), SourceCheckLimits::new(limits),
            ).unwrap().into_complete().unwrap().engine
    }
    #[test]
    fn equal_bound_variable_nodes_in_different_scopes_do_not_share_a_layout() {
        let engine = record_engine();
        let mut prep = Preparation::new(&engine.environment, IngressLimits::default());
        let receiver = Expr::bvar(0).unwrap();
        let projection = Expr::proj(name("Box"), 0, receiver.clone());
        let mut layouts = Vec::new();
        for field in ["Nat", "String"] {
            let type_ = Expr::app(
                Expr::const_(name("Box"), vec![]),
                Expr::const_(name(field), vec![]),
            );
            let body = Expr::lam(
                Name::anonymous(),
                type_,
                projection.clone(),
                BinderInfo::Default,
            );
            let output = prep.lower_projections(&body).unwrap();
            let ExprNode::Lam { body, .. } = output.node() else {
                panic!("lambda")
            };
            let ExprNode::Proj {
                struct_name,
                expr,
                idx,
            } = body.node()
            else {
                panic!("projection")
            };
            assert_eq!(expr, &receiver);
            assert_eq!(*idx, 0);
            layouts.push(struct_name.clone());
        }
        assert_ne!(layouts[0], layouts[1]);
        assert_eq!(prep.constructors.len(), 2);
        assert_eq!(prep.constructors[0].fields, vec![ValueType::Nat]);
        assert_eq!(prep.constructors[1].fields, vec![ValueType::String]);
    }
    #[test]
    fn incorrect_projection_family_and_field_metadata_cannot_select_a_layout() {
        let engine = record_engine();
        for (family, index) in [("Other", 0), ("Box", 1), ("Missing", 0)] {
            let mut prep = Preparation::new(&engine.environment, IngressLimits::default());
            let type_ = Expr::app(
                Expr::const_(name("Box"), vec![]),
                Expr::const_(name("Nat"), vec![]),
            );
            let body = Expr::lam(
                Name::anonymous(),
                type_,
                Expr::proj(name(family), index, Expr::bvar(0).unwrap()),
                BinderInfo::Default,
            );
            assert!(prep.lower_projections(&body).is_err());
            assert!(prep.constructors.is_empty());
        }
    }

    #[test]
    fn dictionary_metadata_is_static_only_when_all_its_fields_are_inert() {
        let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
        let engine = Engine::with_source_seed(limits)
            .unwrap()
            .into_complete()
            .unwrap()
            .check_source_files(
                &[br#"
structure Token where
  value : Nat
class Action (token : Token) where
  call : Nat -> Nat
def token : Token := { value := 7 }
instance selected : Action token := { call := fun n => n }
def count (n : Nat) : Nat := match n with | .zero => 0 | .succ k => count k + 1
def computedToken : Token := { value := count 30 }
instance computed : Action computedToken := { call := fun n => n }
"#],
                &KVMap::new(),
                SourceCheckLimits::new(limits),
            )
            .unwrap()
            .into_complete()
            .unwrap()
            .engine;
        let constant = |label| Expr::const_(name(label), vec![]);
        let mut prep = Preparation::new(&engine.environment, IngressLimits::default());
        let selected = prep
            .projection_call(
                &constant("Action.call"),
                &[constant("token"), constant("selected")],
            )
            .unwrap();
        assert!(matches!(selected, Some(value) if matches!(value.node(), ExprNode::Lam { .. })));
        // Even though this parameter lives only in the selected field's type,
        // discovering its dictionary must not drop the count computation.
        assert!(
            prep.projection_call(
                &constant("Action.call"),
                &[constant("computedToken"), constant("computed")],
            )
            .unwrap()
            .is_none()
        );
    }

    #[test]
    fn private_variant_projection_keys_must_belong_to_the_selected_family() {
        let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
        let engine = Engine::with_source_seed(limits)
            .unwrap().into_complete().unwrap()
            .check_source_files(
                &[b"mutual\ninductive T : Nat -> Type where | leaf (n : Nat) : T n | node (n : Nat) (f : F n) : T n\ninductive F : Nat -> Type where | nil (n : Nat) : F n | cons (n : Nat) (t : T n) : F n\nend"],
                &KVMap::new(), SourceCheckLimits::new(limits),
            ).unwrap().into_complete().unwrap().engine;
        let mut prep = Preparation::new(&engine.environment, IngressLimits::default());
        let t = Expr::app(Expr::const_(name("T"), vec![]), nat::literal(7));
        let f = Expr::app(Expr::const_(name("F"), vec![]), nat::literal(7));
        let t_shape = prep.record_shape(&t).unwrap().unwrap();
        let f_shape = prep.record_shape(&f).unwrap().unwrap();
        for ctor in &t_shape.constructors {
            // Valid variant projections remain for constructor-case lowering;
            // they are not incorrectly converted into single-record projections.
            assert!(
                prep.projection_slot(&t, &t_shape.projection(ctor), 0)
                    .unwrap()
                    .is_none()
            );
        }
        for ctor in &f_shape.constructors {
            assert!(
                prep.projection_slot(&t, &f_shape.projection(ctor), 0)
                    .is_err()
            );
        }
        assert!(prep.projection_slot(&t, &name("Missing"), 0).is_err());
    }

    #[test]
    fn application_type_inference_does_not_normalize_irrelevant_proof_indices() {
        let admission = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
        let engine = Engine::with_source_seed(admission)
            .unwrap()
            .into_complete()
            .unwrap();
        let nat = Expr::const_(name("Nat"), vec![]);
        let successor = Expr::const_(name("Nat.succ"), vec![]);
        let equality = |value: Expr| {
            [nat.clone(), value.clone(), value].into_iter().fold(
                Expr::const_(name("Eq"), vec![Level::succ(Level::zero()).unwrap()]),
                Expr::app,
            )
        };
        let mut index = nat::literal(0);
        for _ in 0..256 {
            index = Expr::app(successor.clone(), index);
        }
        let predicate = equality(index);
        let function_type = Expr::forall_e(
            name("proof"),
            predicate.clone(),
            nat.clone(),
            BinderInfo::Default,
        );
        // These are valid local assumptions h : predicate and f : predicate -> Nat.
        // The result type of f h does not depend on normalizing the proof's index.
        let context = [predicate, function_type.clone()];
        let application = Expr::app(Expr::bvar(0).unwrap(), Expr::bvar(1).unwrap());
        let limits = IngressLimits {
            max_nodes: 128,
            ..IngressLimits::default()
        };
        let mut prep = Preparation::new(&engine.environment, limits);
        assert_eq!(
            prep.projection_receiver_type(&application, &context)
                .unwrap(),
            Some(nat.clone())
        );
        // The control traverses the same telescope's irrelevant descendants.
        // It establishes that the finite budget really excludes that work.
        let mut full = Preparation::new(&engine.environment, limits);
        assert!(matches!(
            full.normalize_type(&function_type),
            Err(IngressError::ResourceLimit {
                resource: IngressResource::Nodes,
                limit: 128,
                observed: 129,
            })
        ));

        // Opening only the outer binder must still substitute its argument in
        // a dependent result, and actual exhaustion must remain a refusal.
        let dependent = Expr::forall_e(
            name("n"),
            nat.clone(),
            equality(Expr::bvar(0).unwrap()),
            BinderInfo::Default,
        );
        let argument = nat::literal(42);
        let application = Expr::app(Expr::bvar(0).unwrap(), argument.clone());
        let mut prep = Preparation::new(&engine.environment, limits);
        assert_eq!(
            prep.projection_receiver_type(&application, std::slice::from_ref(&dependent))
                .unwrap(),
            Some(equality(argument))
        );
        let mut exhausted = Preparation::new(
            &engine.environment,
            IngressLimits {
                max_nodes: 0,
                ..limits
            },
        );
        assert!(matches!(
            exhausted.projection_receiver_type(&application, &[dependent]),
            Err(IngressError::ResourceLimit {
                resource: IngressResource::Nodes,
                limit: 0,
                observed: 1,
            })
        ));
    }

    #[test]
    fn local_telescope_and_type_synthesis_are_heap_bounded() {
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(|| {
                let environment = Environment::new();
                let mut body = Expr::proj(name("Box"), 0, Expr::bvar(0).unwrap());
                for _ in 0..2000 {
                    body = Expr::lam(
                        Name::anonymous(),
                        Expr::const_(name("Nat"), vec![]),
                        body,
                        BinderInfo::Default,
                    );
                }
                let limits = IngressLimits {
                    max_context_depth: 32,
                    ..IngressLimits::default()
                };
                let mut prep = Preparation::new(&environment, limits);
                assert!(matches!(
                    prep.lower_projections(&body),
                    Err(IngressError::ResourceLimit { .. })
                ));
                assert!(matches!(
                    prep.projection_receiver_type(&body, &[]),
                    Err(IngressError::ResourceLimit { .. })
                ));
            })
            .unwrap()
            .join()
            .unwrap();
    }
}

#[cfg(test)]
mod pruning_tests;
