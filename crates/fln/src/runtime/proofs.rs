//! Post-admission proof erasure. A proof occupies an inert scalar slot in this
//! bounded FIR profile; its construction is never compiled or executed. Keeping
//! slots preserves source de Bruijn indices and field positions. This is not the
//! Reference's packed ABI and does not change any declaration sent to a checker.
use super::*;
use fln_core::level::Level;
mod locals;
mod projections;
pub(super) mod query;
mod singletons;

// Bool.false is the existing, checked scalar-zero binding. Source typing forbids
// observing a proof as a Bool; this representation exists only after admission.
// Record layouts give a type-valued field the same inert slot.
pub(super) fn erased_type() -> Expr {
    Expr::const_(name("Bool"), vec![])
}
pub(super) fn erased_value() -> Expr {
    Expr::const_(name("Bool.false"), vec![])
}

/// Whether `expression` is the bound variable `slot`.
pub(super) fn is_local(expression: &Expr, slot: usize) -> bool {
    matches!(expression.node(), ExprNode::BVar { idx } if usize::try_from(*idx) == Ok(slot))
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum Expected {
    Unknown,
    NonProp,
    Type(Expr),
}

impl Expected {
    fn is_closed(&self) -> bool {
        match self {
            Self::Unknown | Self::NonProp => true,
            Self::Type(type_) => specialize::closed(type_),
        }
    }
}

enum Frame {
    Visit(Expr, Expected),
    Remember((Expr, Expected), usize),
    Keep(Expr),
    Apply(usize, Vec<Option<Expr>>),
    Lambda(Name, Expr, BinderInfo),
    LetValue(Name, Expr, Expr, Expr, bool),
    LetBody(Name, Expr, Expr, bool),
    Projection(Name, u64),
}

impl Preparation<'_> {
    /// Classify source ABI slots in their original, checked telescope. This
    /// shares the runtime's contextual proof/type queries; it does not infer
    /// exported arity from the erased executable expression.
    pub(crate) fn source_parameter_erasures(
        &mut self,
        input: &Expr,
    ) -> Result<(Vec<bool>, usize), IngressError> {
        let before = self.visited;
        let mut context = Vec::new();
        let mut erased = Vec::new();
        let mut type_ = input;
        loop {
            self.tick()?;
            match type_.node() {
                ExprNode::MData { expr, .. } => type_ = expr,
                ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    let slot = self.type_parameter(binder_type)?
                        || self.proposition_type(binder_type, &context)?;
                    reserve(&mut erased, self.limits.max_context_depth)?;
                    erased.push(slot);
                    self.push_proof_local(&mut context, binder_type.clone())?;
                    type_ = body;
                }
                _ => return Ok((erased, self.visited - before)),
            }
        }
    }

    /// A private executable view for the source IR entry, after admission.
    /// Erase proofs in their ORIGINAL contexts first, then replace only the
    /// source telescope's static type slots. Ordinary runtime normalization,
    /// nested motives, record metadata and Type-valued results retain their
    /// existing semantics. No projected declaration is admitted or published.
    pub(crate) fn source_value_view(
        &mut self,
        value: &Expr,
        type_: &Expr,
    ) -> Result<Option<(Expr, Expr)>, IngressError> {
        // A transparent type alias can expose the source telescope itself.
        // Inspect that equivalent type before preserving static argument slots;
        // otherwise the exported ABI would retain slots this view never saw.
        // The original declaration still crosses admission unchanged.
        let normalized_type = self.normalize_type(type_)?;
        let type_ = &normalized_type;
        let mut slots = Vec::new();
        let mut current = type_;
        loop {
            self.tick()?;
            match current.node() {
                ExprNode::MData { expr, .. } => current = expr,
                ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    reserve(&mut slots, self.limits.max_context_depth)?;
                    slots.push(self.type_parameter(binder_type)?);
                    current = body;
                }
                _ => break,
            }
        }
        if !slots.iter().any(|slot| *slot) {
            return Ok(None);
        }
        if !self.proof_erasure_available() {
            return Err(unsupported("source type-slot scalar binding"));
        }
        let value = self.erase_proofs(value, Some(type_.clone()))?;
        let type_ = self.erase_runtime_type(type_)?;
        let value = self.source_slot_view(&value, &slots, false)?;
        let type_ = self.source_slot_view(&type_, &slots, true)?;
        Ok(Some((value, type_)))
    }

    fn source_slot_view(
        &mut self,
        input: &Expr,
        slots: &[bool],
        type_plane: bool,
    ) -> Result<Expr, IngressError> {
        enum Prefix {
            Binder(Name, Expr, BinderInfo),
            Let(Name, Expr, Expr, bool),
            Metadata(KVMap),
        }
        let mut prefix = Vec::new();
        let mut current = input.clone();
        let mut position = 0;
        while position < slots.len() {
            self.tick()?;
            reserve(&mut prefix, self.limits.max_nodes)?;
            match current.node() {
                ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } if type_plane => {
                    prefix.push(Prefix::Binder(
                        binder_name.clone(),
                        if slots[position] {
                            erased_type()
                        } else {
                            binder_type.clone()
                        },
                        *binder_info,
                    ));
                    position += 1;
                    current = body.clone();
                }
                ExprNode::Lam {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } if !type_plane => {
                    prefix.push(Prefix::Binder(
                        binder_name.clone(),
                        if slots[position] {
                            erased_type()
                        } else {
                            binder_type.clone()
                        },
                        *binder_info,
                    ));
                    position += 1;
                    current = body.clone();
                }
                ExprNode::LetE {
                    decl_name,
                    type_,
                    value,
                    body,
                    non_dep,
                } if !type_plane => {
                    prefix.push(Prefix::Let(
                        decl_name.clone(),
                        type_.clone(),
                        value.clone(),
                        *non_dep,
                    ));
                    current = body.clone();
                }
                ExprNode::MData { data, expr } => {
                    prefix.push(Prefix::Metadata(data.clone()));
                    current = expr.clone();
                }
                _ => return Err(unsupported("source type-slot telescope")),
            }
        }
        for frame in prefix.into_iter().rev() {
            self.tick()?;
            current = match frame {
                Prefix::Binder(name, domain, info) if type_plane => {
                    Expr::forall_e(name, domain, current, info)
                }
                Prefix::Binder(name, domain, info) => Expr::lam(name, domain, current, info),
                Prefix::Let(name, type_, value, non_dep) => {
                    Expr::let_e(name, type_, value, current, non_dep)
                }
                Prefix::Metadata(data) => Expr::mdata(data, current),
            };
        }
        Ok(current)
    }

    fn proof_erasure_available(&self) -> bool {
        source_scalar_constructor_binding(self.environment, &name("Bool.false")).is_some()
    }

    pub(super) fn proof_context_depth(&self, observed: usize) -> Result<(), IngressError> {
        if observed > self.limits.max_context_depth {
            return Err(IngressError::ResourceLimit {
                resource: IngressResource::ContextDepth,
                limit: self.limits.max_context_depth,
                observed,
            });
        }
        Ok(())
    }

    fn push_proof_local(
        &mut self,
        locals: &mut Vec<Expr>,
        type_: Expr,
    ) -> Result<(), IngressError> {
        self.tick()?;
        let observed = locals.len().saturating_add(1);
        self.proof_context_depth(observed)?;
        locals
            .try_reserve(1)
            .map_err(|_| IngressError::AllocationFailure {
                resource: IngressResource::ContextDepth,
                requested: observed,
            })?;
        locals.push(type_);
        Ok(())
    }
    fn copy_proof_context(&mut self, context: &[Expr]) -> Result<Vec<Expr>, IngressError> {
        let mut locals = Vec::new();
        for type_ in context {
            self.push_proof_local(&mut locals, type_.clone())?;
        }
        Ok(locals)
    }

    /// Classify an already checked type, not an untrusted proposition by name.
    /// Pi types are propositions exactly when their codomain is a proposition.
    /// Unknown types remain unknown; resource exhaustion is never an erasure.
    pub(super) fn proposition_type(
        &mut self,
        input: &Expr,
        context: &[Expr],
    ) -> Result<bool, IngressError> {
        query::proposition_type(self, input, context)
    }

    /// Only runtime domains/results are replaced. Type arguments to a family
    /// retain their original syntax for monomorphization and layout discovery.
    pub(super) fn erase_runtime_type(&mut self, input: &Expr) -> Result<Expr, IngressError> {
        if !self.proof_erasure_available() {
            return self.erase_data_indices(input);
        }
        self.erase_type_in(input, &[])
    }

    /// A static type function may capture runtime values only in proof domains,
    /// for example `fun b => Nat.beq n m = b -> Bool`. Erase its returned TYPE
    /// under the original lambda context before deciding whether the argument
    /// is closed enough for specialization. It is never an executable closure.
    /// Ordinary propositions and proposition-valued predicates keep their
    /// logical type-plane identity; only returned runtime types are erased.
    pub(in crate::runtime) fn erase_type_argument(
        &mut self,
        input: &Expr,
        context: &[Expr],
    ) -> Result<Expr, IngressError> {
        if !self.proof_erasure_available() {
            return self.erase_hidden_types(input, context);
        }
        if self.rigid_induct_head(input)? {
            self.proof_context_depth(context.len())?;
            return self.erase_hidden_types(input, context);
        }
        let mut locals = self.copy_proof_context(context)?;
        let mut binders = Vec::new();
        let mut body = input.clone();
        loop {
            self.tick()?;
            let normal = self.type_head(&body)?;
            let ExprNode::Lam {
                binder_name,
                binder_type,
                body: next,
                binder_info,
            } = normal.node()
            else {
                if binders.is_empty() || self.proposition_type(&normal, &locals)? {
                    return self.erase_hidden_types(input, context);
                }
                body = self.erase_type_in(&normal, &locals)?;
                break;
            };
            let domain = self.erase_type_in(binder_type, &locals)?;
            self.push_proof_local(&mut locals, binder_type.clone())?;
            reserve(&mut binders, self.limits.max_context_depth)?;
            binders.push((binder_name.clone(), domain, *binder_info));
            body = next.clone();
        }
        for (name, domain, info) in binders.into_iter().rev() {
            self.tick()?;
            body = Expr::lam(name, domain, body, info);
        }
        Ok(body)
    }

    fn erase_type_in(&mut self, input: &Expr, context: &[Expr]) -> Result<Expr, IngressError> {
        self.erase_domains(input, context)
    }

    fn erase_domains(&mut self, input: &Expr, context: &[Expr]) -> Result<Expr, IngressError> {
        enum Work {
            Visit(Expr),
            Domain(Name, Expr, Expr, BinderInfo),
            Body(Name, Expr, BinderInfo),
        }
        self.proof_context_depth(context.len())?;
        if !matches!(input.node(), ExprNode::ForallE { .. }) {
            match self.rigid_binder_class(input)? {
                specialize::RigidBinder::Prop => return Ok(erased_type()),
                specialize::RigidBinder::NonPropData => {
                    return self.erase_hidden_types(input, context);
                }
                specialize::RigidBinder::Sort(_) | specialize::RigidBinder::Unknown => {}
            }
        }
        let mut locals = self.copy_proof_context(context)?;
        let mut work = vec![Work::Visit(input.clone())];
        let mut values = Vec::new();
        while let Some(task) = work.pop() {
            self.tick()?;
            match task {
                Work::Visit(source) => {
                    if !matches!(source.node(), ExprNode::ForallE { .. }) {
                        match self.rigid_binder_class(&source)? {
                            specialize::RigidBinder::Prop => {
                                reserve(&mut values, self.limits.max_nodes)?;
                                values.push(erased_type());
                                continue;
                            }
                            specialize::RigidBinder::NonPropData => {
                                reserve(&mut values, self.limits.max_nodes)?;
                                values.push(self.erase_hidden_types(&source, &locals)?);
                                continue;
                            }
                            specialize::RigidBinder::Sort(_) | specialize::RigidBinder::Unknown => {
                            }
                        }
                    }
                    if self.proposition_type(&source, &locals)? {
                        reserve(&mut values, self.limits.max_nodes)?;
                        values.push(erased_type());
                        continue;
                    }
                    let normal = self.type_head(&source)?;
                    if let ExprNode::ForallE {
                        binder_name,
                        binder_type,
                        body,
                        binder_info,
                    } = normal.node()
                    {
                        reserve(&mut work, self.limits.max_nodes)?;
                        work.push(Work::Domain(
                            binder_name.clone(),
                            binder_type.clone(),
                            body.clone(),
                            *binder_info,
                        ));
                        reserve(&mut work, self.limits.max_nodes)?;
                        work.push(Work::Visit(binder_type.clone()));
                    } else {
                        reserve(&mut values, self.limits.max_nodes)?;
                        values.push(self.erase_hidden_types(&normal, &locals)?);
                    }
                }
                Work::Domain(name, original, body, info) => {
                    let domain = values
                        .pop()
                        .ok_or_else(|| unsupported("proof type domain"))?;
                    self.push_proof_local(&mut locals, original)?;
                    reserve(&mut work, self.limits.max_nodes)?;
                    work.push(Work::Body(name, domain, info));
                    reserve(&mut work, self.limits.max_nodes)?;
                    work.push(Work::Visit(body));
                }
                Work::Body(name, domain, info) => {
                    locals.pop();
                    let body = values.pop().ok_or_else(|| unsupported("proof type body"))?;
                    values.push(Expr::forall_e(name, domain, body, info));
                }
            }
        }
        values.pop().ok_or_else(|| unsupported("proof type result"))
    }

    fn rigid_applied_binder_class(
        &mut self,
        binder_type: &Expr,
        pending_substs: &[Expr],
        base_depth: usize,
    ) -> Result<specialize::RigidBinder, IngressError> {
        let mut cursor = binder_type;
        let mut inner_binders = 0usize;
        loop {
            self.tick()?;
            match cursor.node() {
                ExprNode::MData { expr, .. } => cursor = expr,
                ExprNode::ForallE { body, .. } => {
                    inner_binders = inner_binders.saturating_add(1);
                    cursor = body;
                }
                _ => break,
            }
        }
        let mut head = cursor;
        let mut cod_args = 0usize;
        loop {
            self.tick()?;
            match head.node() {
                ExprNode::MData { expr, .. } => head = expr,
                ExprNode::App { f, .. } => {
                    cod_args = cod_args.saturating_add(1);
                    head = f;
                }
                ExprNode::BVar { idx } => {
                    let Ok(idx) = usize::try_from(*idx) else {
                        return Ok(specialize::RigidBinder::Unknown);
                    };
                    let Some(outer_idx) = idx.checked_sub(inner_binders) else {
                        return Ok(specialize::RigidBinder::Unknown);
                    };
                    if outer_idx >= pending_substs.len() {
                        return Ok(specialize::RigidBinder::Unknown);
                    }
                    let mut replacement = &pending_substs[pending_substs.len() - 1 - outer_idx];
                    let mut remaining = cod_args;
                    while remaining > 0 {
                        self.tick()?;
                        match replacement.node() {
                            ExprNode::MData { expr, .. } => replacement = expr,
                            ExprNode::Lam { body, .. } => {
                                replacement = body;
                                remaining -= 1;
                            }
                            _ => break,
                        }
                    }
                    let class = if remaining == 0 {
                        self.rigid_binder_class(replacement)?
                    } else {
                        let mut rhead = replacement;
                        let mut total_args = remaining;
                        loop {
                            self.tick()?;
                            match rhead.node() {
                                ExprNode::MData { expr, .. } => rhead = expr,
                                ExprNode::App { f, .. } => {
                                    total_args = total_args.saturating_add(1);
                                    rhead = f;
                                }
                                ExprNode::Const { name, levels } => {
                                    break self
                                        .rigid_const_binder_class(name, levels, total_args)?;
                                }
                                _ => break specialize::RigidBinder::Unknown,
                            }
                        }
                    };
                    if matches!(class, specialize::RigidBinder::Prop) {
                        self.proof_context_depth(base_depth.saturating_add(inner_binders))?;
                    }
                    return Ok(class);
                }
                _ => return Ok(specialize::RigidBinder::Unknown),
            }
        }
    }

    fn classify_app_return_prop(
        &mut self,
        head_type: Option<&Expr>,
        args: &[Expr],
        context: &[Expr],
    ) -> Result<Option<bool>, IngressError> {
        let Some(head_type) = head_type else {
            return Ok(None);
        };
        let mut cur = head_type.clone();
        let mut pending = Vec::new();
        for arg in args {
            self.tick()?;
            if !matches!(cur.node(), ExprNode::ForallE { .. }) {
                if !pending.is_empty() {
                    cur = self.substitutions(&cur, &pending)?;
                    pending.clear();
                }
                cur = self.type_head(&cur)?;
            }
            let ExprNode::ForallE { body, .. } = cur.node() else {
                return Ok(None);
            };
            reserve(&mut pending, self.limits.max_nodes)?;
            pending.push(arg.clone());
            cur = body.clone();
        }
        if let Some(is_prop) = self.rigid_sort_class(&cur, context.len())? {
            return Ok(Some(is_prop));
        }
        if !pending.is_empty() {
            cur = self.substitutions(&cur, &pending)?;
        }
        Ok(Some(self.proposition_type(&cur, context)?))
    }

    /// `fun x… => f y…` for a local `f`, where every `y` is the function's own `x` or a proof in
    /// the place of a proof `x`, as in `fun i h => f i (… : i < n + 1)`, with which `Nat.fold`
    /// calls itself. All proofs become the same inert value. The one that the function gets does
    /// as well as any other, and then it is plain to see that all it does is to call `f`.
    fn proof_forwarding(
        &mut self,
        function: &Expr,
        context: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        let mut parameters = Vec::new();
        let mut body = function;
        loop {
            self.tick()?;
            match body.node() {
                ExprNode::MData { expr, .. } => body = expr,
                ExprNode::Lam {
                    binder_name,
                    binder_type,
                    body: inner,
                    binder_info,
                } => {
                    reserve(&mut parameters, self.limits.max_context_depth)?;
                    parameters.push((binder_name, binder_type, *binder_info));
                    body = inner;
                }
                _ => break,
            }
        }
        let count = parameters.len();
        let (head, arguments) = self.spine(body)?;
        if arguments.len() != count
            || !matches!(head.node(), ExprNode::BVar { idx }
                if usize::try_from(*idx).is_ok_and(|slot| slot >= count))
        {
            return Ok(None);
        }
        let mut locals = self.copy_proof_context(context)?;
        let mut proofs = Vec::new();
        for (_, type_, _) in &parameters {
            reserve(&mut proofs, self.limits.max_context_depth)?;
            proofs.push(self.proposition_type(type_, &locals)?);
            self.push_proof_local(&mut locals, (*type_).clone())?;
        }
        if !proofs.contains(&true) {
            return Ok(None);
        }
        let Some(mut type_) = self.projection_receiver_type(&head, &locals)? else {
            return Ok(None);
        };
        let mut given = Vec::new();
        for (index, argument) in arguments.iter().enumerate() {
            self.tick()?;
            if !matches!(type_.node(), ExprNode::ForallE { .. }) {
                type_ = self.substitutions(&type_, &given)?;
                given.clear();
                type_ = self.type_head(&type_)?;
            }
            let ExprNode::ForallE {
                binder_type, body, ..
            } = type_.node()
            else {
                return Ok(None);
            };
            if !is_local(argument, count - index - 1) {
                if !proofs[index] {
                    return Ok(None);
                }
                let domain = self.substitutions(binder_type, &given)?;
                if !self.proposition_type(&domain, &locals)? {
                    return Ok(None);
                }
            }
            reserve(&mut given, self.limits.max_application_args)?;
            given.push(argument.clone());
            type_ = body.clone();
        }
        let mut value = head;
        for slot in (0..count).rev() {
            let own = u32::try_from(slot)
                .ok()
                .and_then(|slot| Expr::bvar(slot).ok())
                .ok_or_else(|| unsupported("proof forwarding scope"))?;
            value = Expr::app(value, own);
        }
        for (index, (name, type_, info)) in parameters.into_iter().enumerate().rev() {
            let domain = self.erase_type_in(type_, &locals[..context.len() + index])?;
            value = Expr::lam(name.clone(), domain, value, info);
        }
        Ok(Some(value))
    }

    pub(super) fn erase_proofs(
        &mut self,
        input: &Expr,
        expected: Option<Expr>,
    ) -> Result<Expr, IngressError> {
        if !self.proof_erasure_available() {
            return Ok(input.clone());
        }
        let mut context = Vec::new();
        let mut work = vec![Frame::Visit(
            input.clone(),
            expected.map_or(Expected::Unknown, Expected::Type),
        )];
        let mut values = Vec::new();
        // Closed inputs and closed expected types cannot depend on the caller's
        // lexical telescope. Reuse only completed closed output, keeping each
        // original occurrence in place: this shares analysis, never execution.
        // Exact syntax keys preserve the same work for shared and independently
        // allocated trees. A fresh table per pass cannot outlive later private
        // definition registration, and failed/partial work is never inserted.
        let mut closed = std::collections::HashMap::<(Expr, Expected), Expr>::new();
        while let Some(task) = work.pop() {
            self.tick()?;
            match task {
                Frame::Visit(expr, expected) => {
                    if specialize::closed(&expr) && expected.is_closed() {
                        self.tick()?;
                        let key = (expr.clone(), expected.clone());
                        if let Some(value) = closed.get(&key) {
                            reserve(&mut values, self.limits.max_nodes)?;
                            values.push(value.clone());
                            continue;
                        }
                        reserve(&mut work, self.limits.max_nodes)?;
                        work.push(Frame::Remember(key, values.len()));
                    }
                    let mut cached_app: Option<(Expr, Vec<Expr>, Option<Option<Expr>>)> = None;
                    let expected = match expected {
                        Expected::NonProp => Expected::NonProp,
                        Expected::Type(type_) => {
                            if self.proposition_type(&type_, &context)? {
                                reserve(&mut values, self.limits.max_nodes)?;
                                values.push(erased_value());
                                continue;
                            }
                            Expected::NonProp
                        }
                        // Typed parents classify proof-producing binders. Do
                        // not reinfer each suffix of a long lambda/let chain.
                        Expected::Unknown
                            if matches!(
                                expr.node(),
                                ExprNode::Lam { .. } | ExprNode::LetE { .. } | ExprNode::Lit { .. }
                            ) =>
                        {
                            Expected::Unknown
                        }
                        Expected::Unknown if matches!(expr.node(), ExprNode::App { .. }) => {
                            let (head, args) = self.spine(&expr)?;
                            if let Some(is_prop) =
                                self.rigid_app_return_prop(&head, args.len(), context.len())?
                            {
                                if is_prop {
                                    reserve(&mut values, self.limits.max_nodes)?;
                                    values.push(erased_value());
                                    continue;
                                }
                                cached_app = Some((head, args, None));
                                Expected::NonProp
                            } else {
                                let head_type = self.projection_receiver_type(&head, &context)?;
                                match self.classify_app_return_prop(
                                    head_type.as_ref(),
                                    &args,
                                    &context,
                                )? {
                                    Some(true) => {
                                        reserve(&mut values, self.limits.max_nodes)?;
                                        values.push(erased_value());
                                        continue;
                                    }
                                    Some(false) => {
                                        cached_app = Some((head, args, Some(head_type)));
                                        Expected::NonProp
                                    }
                                    None => {
                                        cached_app = Some((head, args, Some(head_type)));
                                        Expected::Unknown
                                    }
                                }
                            }
                        }
                        Expected::Unknown => {
                            if let Some(type_) = self.projection_receiver_type(&expr, &context)? {
                                if self.proposition_type(&type_, &context)? {
                                    reserve(&mut values, self.limits.max_nodes)?;
                                    values.push(erased_value());
                                    continue;
                                }
                                Expected::NonProp
                            } else {
                                Expected::Unknown
                            }
                        }
                    };
                    // A bare `@[macro_inline]` constant is the pin's unfolding with no
                    // argument; it precedes every other compilation step, as there.
                    if matches!(expr.node(), ExprNode::Const { .. })
                        && let Some(inlined) = self.macro_inline(&expr, &[])?
                    {
                        reserve(&mut work, self.limits.max_nodes)?;
                        work.push(Frame::Visit(inlined, expected));
                        continue;
                    }
                    // Proof classification and source types use the logical
                    // declaration. Only a remaining executable value may select
                    // its implemented_by replacement before any inlining.
                    if let Some(replacement) = self.implemented_by_call(&expr, &[])? {
                        reserve(&mut work, self.limits.max_nodes)?;
                        work.push(Frame::Visit(replacement, expected));
                        continue;
                    }
                    // Before this pass rewrites the receiver's binder types,
                    // which the refolding check compares exactly.
                    if let ExprNode::Proj {
                        idx,
                        expr: receiver,
                        ..
                    } = expr.node()
                        && let Some(refolded) = self.history_projection_refold(*idx, receiver)?
                    {
                        reserve(&mut work, self.limits.max_nodes)?;
                        work.push(Frame::Visit(refolded, expected));
                        continue;
                    }
                    self.check_noncomputable_head(&expr)?;
                    match expr.node() {
                        ExprNode::App { .. } => {
                            let (head, args, cached_head_type) = match cached_app {
                                Some(cached) => cached,
                                None => {
                                    let (head, args) = self.spine(&expr)?;
                                    (head, args, None)
                                }
                            };
                            // The pin unfolds `@[macro_inline]` applications over their
                            // unevaluated arguments before anything else is compiled.
                            if let Some(inlined) = self.macro_inline(&head, &args)? {
                                reserve(&mut work, self.limits.max_nodes)?;
                                work.push(Frame::Visit(inlined, expected));
                                continue;
                            }
                            if let Some(replacement) = self.implemented_by_call(&head, &args)? {
                                reserve(&mut work, self.limits.max_nodes)?;
                                work.push(Frame::Visit(replacement, expected));
                                continue;
                            }
                            self.check_noncomputable_head(&head)?;
                            if let Some(inlined) = self.inline_generated_projection(&head, &args)? {
                                reserve(&mut work, self.limits.max_nodes)?;
                                work.push(Frame::Visit(inlined, expected));
                                continue;
                            }
                            if let Some(inlined) = self.lazy_conditional(&head, &args)? {
                                reserve(&mut work, self.limits.max_nodes)?;
                                work.push(Frame::Visit(inlined, expected));
                                continue;
                            }
                            if let Some(inlined) = self.lazy_eliminator(&head, &args)? {
                                reserve(&mut work, self.limits.max_nodes)?;
                                work.push(Frame::Visit(inlined, expected));
                                continue;
                            }
                            // Construction and elimination share the admitted
                            // datatype parameter prefix. In particular, source
                            // match/cases must not execute a data-valued parameter
                            // that recursor_shape discards. Indices, minors and
                            // the major are not part of this static prefix.
                            let static_parameters = match head.node() {
                                ExprNode::Const { name, .. } => match self.environment.find(name) {
                                    Some(ConstantInfo::Ctor(ctor)) => ctor.num_params as usize,
                                    Some(ConstantInfo::Rec(rec)) => rec.num_params as usize,
                                    _ => 0,
                                },
                                _ => 0,
                            };
                            let recursor = match head.node() {
                                ExprNode::Const { name, .. } => match self.environment.find(name) {
                                    Some(ConstantInfo::Rec(rec)) => {
                                        let arity = (rec.num_params as usize)
                                            .checked_add(rec.num_motives as usize)
                                            .and_then(|n| n.checked_add(rec.num_minors as usize))
                                            .and_then(|n| n.checked_add(rec.num_indices as usize))
                                            .and_then(|n| n.checked_add(1))
                                            .ok_or_else(|| unsupported("recursor arity"))?;
                                        Some((
                                            rec.num_params as usize,
                                            rec.num_motives as usize,
                                            rec.num_indices as usize,
                                            arity,
                                        ))
                                    }
                                    _ => None,
                                },
                                _ => None,
                            };
                            let mut type_ = match cached_head_type {
                                Some(cached) => cached,
                                None => self.projection_receiver_type(&head, &context)?,
                            };
                            let mut arguments = Vec::new();
                            let local_callbacks = matches!(head.node(), ExprNode::BVar { .. });
                            let recursor_callbacks =
                                recursor.is_some_and(|(_, _, _, arity)| args.len() > arity);
                            let mut callback_types = Vec::new();
                            let mut pending_substs = Vec::new();
                            for (index, arg) in args.iter().enumerate() {
                                self.tick()?;
                                let callback_operand = local_callbacks
                                    || recursor.is_some_and(|(_, _, _, arity)| index >= arity);
                                let needs_callback_domain = (local_callbacks || recursor_callbacks)
                                    && callback_operand
                                    && self.has_literal_callable_tail(arg)?;
                                let (domain, expected_arg, static_sort, rigid_prop) =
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
                                            let rigid =
                                                match self.rigid_binder_class(&binder_type)? {
                                                    specialize::RigidBinder::Unknown
                                                        if !pending_substs.is_empty() =>
                                                    {
                                                        self.rigid_applied_binder_class(
                                                            &binder_type,
                                                            &pending_substs,
                                                            context.len(),
                                                        )?
                                                    }
                                                    other => other,
                                                };
                                            let result = match rigid {
                                                specialize::RigidBinder::Sort(level) => {
                                                    (None, Expected::Unknown, Some(level), false)
                                                }
                                                specialize::RigidBinder::Prop
                                                    if !needs_callback_domain =>
                                                {
                                                    (None, Expected::Unknown, None, true)
                                                }
                                                specialize::RigidBinder::NonPropData
                                                    if !needs_callback_domain =>
                                                {
                                                    (None, Expected::NonProp, None, false)
                                                }
                                                _ if index < static_parameters
                                                    && self
                                                        .rigid_non_sort_head(&binder_type)? =>
                                                {
                                                    (None, Expected::Unknown, None, false)
                                                }
                                                _ => {
                                                    let domain = self.substitutions(
                                                        &binder_type,
                                                        &pending_substs,
                                                    )?;
                                                    let static_sort =
                                                        self.type_parameter_sort(&domain)?;
                                                    let expected_arg =
                                                        Expected::Type(domain.clone());
                                                    (Some(domain), expected_arg, static_sort, false)
                                                }
                                            };
                                            reserve(
                                                &mut pending_substs,
                                                self.limits.max_application_args,
                                            )?;
                                            pending_substs.push(arg.clone());
                                            result
                                        } else {
                                            type_ = None;
                                            pending_substs.clear();
                                            (None, Expected::Unknown, None, false)
                                        }
                                    } else {
                                        (None, Expected::Unknown, None, false)
                                    };
                                // Preserve motives and type arguments verbatim.
                                // They are inputs to checked-family recognition,
                                // not runtime proof computations.
                                let static_type = static_sort.is_some();
                                if local_callbacks || recursor_callbacks {
                                    // Retain the checked domains before proof erasure.
                                    // Later global-call annotation cannot recover a
                                    // local callee's telescope or a recursor's returned
                                    // function telescope. The recursor's own minors
                                    // keep their family-specific lowering; only trailing
                                    // operands need these ordinary callback anchors.
                                    let callback_type = match &domain {
                                        Some(domain)
                                            if callback_operand
                                                && !static_type
                                                && needs_callback_domain =>
                                        {
                                            Some(self.erase_type_in(domain, &context)?)
                                        }
                                        _ => None,
                                    };
                                    reserve(&mut callback_types, self.limits.max_application_args)?;
                                    callback_types.push(callback_type);
                                }
                                reserve(&mut arguments, self.limits.max_application_args)?;
                                arguments.push(if static_type {
                                    // Select hidden carriers while the original
                                    // receiver telescope is still available.
                                    // Closed concrete carrier arguments stay
                                    // intact for constructor callback adapters.
                                    // A checked Prop/predicate parameter is logical
                                    // metadata. Its captured value indices do not
                                    // need runtime carrier discovery; traversing
                                    // them repeatedly also expands shared dictionary
                                    // syntax that specialization will discard.
                                    // Type-valued motives still use their original
                                    // context to erase returned proof dependencies.
                                    Frame::Keep(
                                        if let Some((params, motives, indices, _)) = recursor
                                            && (params..params.saturating_add(motives))
                                                .contains(&index)
                                            && self.refined_index_motive(arg, indices)?.is_some()
                                        {
                                            self.erase_hidden_types(arg, &context)?
                                        } else if arg.has_loose_bvars()
                                            && !static_sort.as_ref().is_some_and(Level::is_zero)
                                        {
                                            self.erase_type_argument(arg, &context)?
                                        } else {
                                            arg.clone()
                                        },
                                    )
                                } else if index < static_parameters {
                                    // Retain exact parameters for dependent domains
                                    // and layout specialization, without caching an
                                    // executable value. The same expression in a
                                    // field, minor, index or major must still visit.
                                    Frame::Keep(arg.clone())
                                } else if rigid_prop {
                                    Frame::Keep(erased_value())
                                } else {
                                    Frame::Visit(arg.clone(), expected_arg)
                                });
                            }
                            reserve(&mut work, self.limits.max_nodes)?;
                            work.push(Frame::Apply(args.len(), callback_types));
                            for task in arguments.into_iter().rev() {
                                reserve(&mut work, self.limits.max_nodes)?;
                                work.push(task);
                            }
                            reserve(&mut work, self.limits.max_nodes)?;
                            let head_expected = if matches!(expected, Expected::NonProp) {
                                Expected::NonProp
                            } else {
                                Expected::Unknown
                            };
                            work.push(Frame::Visit(head, head_expected));
                        }
                        ExprNode::Lam {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => {
                            if let Some(forwarding) = self.proof_forwarding(&expr, &context)? {
                                reserve(&mut values, self.limits.max_nodes)?;
                                values.push(forwarding);
                                continue;
                            }
                            let type_ = self.erase_type_in(binder_type, &context)?;
                            self.push_proof_local(&mut context, binder_type.clone())?;
                            reserve(&mut work, self.limits.max_nodes)?;
                            work.push(Frame::Lambda(binder_name.clone(), type_, *binder_info));
                            reserve(&mut work, self.limits.max_nodes)?;
                            work.push(Frame::Visit(body.clone(), Expected::Unknown));
                        }
                        ExprNode::LetE {
                            decl_name: binder_name,
                            type_,
                            value,
                            body,
                            non_dep: nondep,
                        } => {
                            if self.type_parameter(type_)? {
                                // Source matching retains type-valued let obligations
                                // for both checkers. After admission they are static
                                // type bindings, not executable callbacks. Substitute
                                // capture-avoidantly before erasing runtime annotations.
                                let body = self.substitution(body, value)?;
                                reserve(&mut work, self.limits.max_nodes)?;
                                work.push(Frame::Visit(body, expected));
                                continue;
                            }
                            if let Some(inlined) =
                                self.local_record_template(binder_name, type_, value, body)?
                            {
                                reserve(&mut work, self.limits.max_nodes)?;
                                work.push(Frame::Visit(inlined, expected));
                                continue;
                            }
                            // `let x : T := v; x` has no use site to specialize:
                            // substituting would only drop the typed binding that
                            // `annotate_callable_tail` uses to keep a staged
                            // callback's checked type. Without it an intermediate
                            // stage of a closure with four or more stages is never
                            // registered, and ingress refuses its lambda.
                            let result_binding = matches!(body.node(), ExprNode::BVar { idx: 0 })
                                && matches!(self.value_type(type_)?, Some(ValueType::Closure(_)));
                            if !result_binding
                                && let Some(lambda) = self.local_callable_template(value, type_)?
                            {
                                // A local name must not hide a generic or staged
                                // literal helper from later call-site specialization.
                                // Only lambda syntax moves; computed initializers
                                // retain the ordinary strict binding below.
                                // Retain checked types at its function-return stages
                                // before substitution exposes their literal lambdas.
                                let lambda = self.annotate_callable_tail(&lambda, type_)?;
                                let body = self.substitution(body, &lambda)?;
                                reserve(&mut work, self.limits.max_nodes)?;
                                work.push(Frame::Visit(body, expected));
                                continue;
                            }
                            let runtime_type = self.erase_type_in(type_, &context)?;
                            reserve(&mut work, self.limits.max_nodes)?;
                            work.push(Frame::LetValue(
                                binder_name.clone(),
                                type_.clone(),
                                runtime_type,
                                body.clone(),
                                *nondep,
                            ));
                            reserve(&mut work, self.limits.max_nodes)?;
                            work.push(Frame::Visit(value.clone(), Expected::Type(type_.clone())));
                        }
                        ExprNode::Proj {
                            struct_name,
                            idx,
                            expr,
                        } => {
                            reserve(&mut work, self.limits.max_nodes)?;
                            work.push(Frame::Projection(struct_name.clone(), *idx));
                            reserve(&mut work, self.limits.max_nodes)?;
                            work.push(Frame::Visit(expr.clone(), Expected::Unknown));
                        }
                        ExprNode::MData { expr, .. } => {
                            reserve(&mut work, self.limits.max_nodes)?;
                            work.push(Frame::Visit(expr.clone(), expected));
                        }
                        _ => {
                            reserve(&mut values, self.limits.max_nodes)?;
                            values.push(expr);
                        }
                    }
                }
                Frame::Remember(key, position) => {
                    if values.len() != position.saturating_add(1) {
                        return Err(unsupported("closed proof erasure result"));
                    }
                    let value = &values[position];
                    if specialize::closed(value) {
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
                        closed.insert(key, value.clone());
                    }
                }
                Frame::Keep(expr) => {
                    reserve(&mut values, self.limits.max_nodes)?;
                    values.push(expr);
                }
                Frame::Apply(count, callback_types) => {
                    let start = values
                        .len()
                        .checked_sub(count + 1)
                        .ok_or_else(|| unsupported("proof application stack"))?;
                    let mut args = values.drain(start..);
                    let mut expr = args
                        .next()
                        .ok_or_else(|| unsupported("proof application head"))?;
                    for (index, mut arg) in args.enumerate() {
                        if let Some(Some(type_)) = callback_types.get(index)
                            && let Some(result @ ValueType::Closure(_)) = self.value_type(type_)?
                        {
                            // Proof operands have already become inert scalars. Only
                            // checked callable tails receive ordinary typed bindings.
                            // Leading strict lets stay outside the closure, preserving
                            // captures and left-to-right argument evaluation.
                            arg = self.typed_callable_result(arg, type_.clone(), result)?;
                        }
                        expr = Expr::app(expr, arg);
                    }
                    values.push(expr);
                }
                Frame::Lambda(name, domain, info) => {
                    context.pop();
                    let body = values
                        .pop()
                        .ok_or_else(|| unsupported("proof lambda body"))?;
                    values.push(Expr::lam(name, domain, body, info));
                }
                Frame::LetValue(name, original, type_, body, nondep) => {
                    let value = values.pop().ok_or_else(|| unsupported("proof let value"))?;
                    self.push_proof_local(&mut context, original)?;
                    reserve(&mut work, self.limits.max_nodes)?;
                    work.push(Frame::LetBody(name, type_, value, nondep));
                    reserve(&mut work, self.limits.max_nodes)?;
                    work.push(Frame::Visit(body, Expected::Unknown));
                }
                Frame::LetBody(name, type_, value, nondep) => {
                    context.pop();
                    let body = values.pop().ok_or_else(|| unsupported("proof let body"))?;
                    // Validate the original initializer before removing a dead
                    // source binding: noncomputable dependencies still refuse.
                    // Doing this after the body also removes transitive dead
                    // aliases. Native IO/diagnostic sequencing is introduced
                    // later, outside this source-erasure traversal, and keeps
                    // its strict lets even when an ABI result is unused.
                    if self.local_absent(&body)? {
                        // Absence includes type annotations. This inert value
                        // is never inserted; substitution only decrements the
                        // indices of the surviving outer captures.
                        values.push(self.substitution(&body, &erased_value())?);
                    } else {
                        values.push(Expr::let_e(name, type_, value, body, nondep));
                    }
                }
                Frame::Projection(name, index) => {
                    let expr = values
                        .pop()
                        .ok_or_else(|| unsupported("proof projection receiver"))?;
                    values.push(Expr::proj(name, index, expr));
                }
            }
        }
        if values.len() != 1 || !context.is_empty() {
            return Err(unsupported("proof erasure result"));
        }
        Ok(values.pop().expect("one proof-erased expression"))
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod context_tests;

#[cfg(test)]
mod constructor_parameters;

#[cfg(test)]
mod recursor_parameters;
