//! Computational constant identities before executable inlining.
//!
//! Phase restrictions apply after proof/type erasure, but an erasing compiler
//! pass may also inline a constant and lose its declaration identity. This
//! bounded query shares the preparation's checked proof/type queries without
//! rewriting computational heads or publishing code.
use super::*;

pub(super) mod source;

enum Frame {
    Visit(Expr, Option<Expr>),
    LetBody(Expr, Expr),
    ExitLocal,
}

impl Preparation<'_> {
    /// The pin restores linked recursive references to their logical owner
    /// before phase and attribute lookup. A spelling alone never authorizes it.
    pub(crate) fn runtime_phase_reference(
        &mut self,
        reference: &Name,
    ) -> Result<(Name, usize), IngressError> {
        let before = self.visited;
        self.tick()?;
        let name = self
            .recursive_parent(reference)?
            .unwrap_or_else(|| reference.clone());
        Ok((name, self.visited - before))
    }

    pub(crate) fn runtime_phase_dependencies(
        environment: &Environment,
        value: &Expr,
        type_: &Expr,
        limits: IngressLimits,
    ) -> Result<(BTreeSet<Name>, usize), IngressError> {
        let mut preparation = Preparation::new(environment, limits);
        let dependencies = preparation.phase_body_dependencies(value, type_)?;
        Ok((dependencies, preparation.visited))
    }

    fn meta_dependency(
        &mut self,
        base: &fln_env::constants::ConstantVal,
        value: &Expr,
        meta: &BTreeSet<Name>,
    ) -> Result<Option<Name>, IngressError> {
        self.tick()?;
        if meta.contains(&base.name)
            || self.is_noncomputable_name(&base.name)?
            || self.has_extern_attribute(&base.name)?
        {
            return Ok(None);
        }
        if let Some(target) = self.implementations()?.get(&base.name) {
            return Ok(meta.get(target).cloned());
        }
        for dep in self.phase_body_dependencies(value, &base.type_)? {
            if meta.contains(&dep) {
                return Ok(Some(dep));
            }
            let (owner, _) = self.runtime_phase_reference(&dep)?;
            if meta.contains(&owner) {
                return Ok(Some(owner));
            }
        }
        Ok(None)
    }

    fn phase_body_dependencies(
        &mut self,
        value: &Expr,
        type_: &Expr,
    ) -> Result<BTreeSet<Name>, IngressError> {
        let limits = self.limits;
        let preparation = self;
        let mut dependencies = BTreeSet::new();
        let mut context = Vec::new();
        let mut pending = vec![Frame::Visit(value.clone(), Some(type_.clone()))];
        while let Some(frame) = pending.pop() {
            preparation.tick()?;
            match frame {
                Frame::ExitLocal => {
                    context.pop();
                }
                Frame::LetBody(type_, body) => {
                    preparation.phase_push_local(&mut context, type_)?;
                    reserve(&mut pending, limits.max_nodes)?;
                    pending.push(Frame::ExitLocal);
                    reserve(&mut pending, limits.max_nodes)?;
                    pending.push(Frame::Visit(body, None));
                }
                Frame::Visit(expression, expected) => {
                    let expected = match expected {
                        Some(type_) => Some(type_),
                        None if matches!(
                            expression.node(),
                            ExprNode::Lam { .. } | ExprNode::LetE { .. } | ExprNode::Lit { .. }
                        ) =>
                        {
                            None
                        }
                        None => preparation.projection_receiver_type(&expression, &context)?,
                    };
                    if let Some(type_) = &expected
                        && preparation.phase_irrelevant(type_, &context)?
                    {
                        continue;
                    }
                    match expression.node() {
                        ExprNode::Const { name, .. } => {
                            // Preserve the source identity even if this checked
                            // declaration is transparent, macro_inline or replaced.
                            dependencies.insert(name.clone());
                        }
                        ExprNode::App { .. } => {
                            let (head, arguments) = preparation.spine(&expression)?;
                            let mut current =
                                preparation.projection_receiver_type(&head, &context)?;
                            // Retain original arguments for dependent domains,
                            // including arguments whose proof/type slots are erased.
                            // Data-valued constructor/recursor parameters still
                            // contribute before the pin's later toMono erasure.
                            let mut runtime_arguments = Vec::new();
                            for argument in arguments {
                                preparation.tick()?;
                                let domain = if let Some(type_) = current {
                                    let normal = preparation.type_head(&type_)?;
                                    if let ExprNode::ForallE {
                                        binder_type, body, ..
                                    } = normal.node()
                                    {
                                        current = Some(preparation.substitution(body, &argument)?);
                                        Some(binder_type.clone())
                                    } else {
                                        current = None;
                                        None
                                    }
                                } else {
                                    None
                                };
                                reserve(&mut runtime_arguments, limits.max_application_args)?;
                                runtime_arguments.push(Frame::Visit(argument, domain));
                            }
                            for frame in runtime_arguments.into_iter().rev() {
                                reserve(&mut pending, limits.max_nodes)?;
                                pending.push(frame);
                            }
                            reserve(&mut pending, limits.max_nodes)?;
                            pending.push(Frame::Visit(head, None));
                        }
                        ExprNode::Lam {
                            binder_type, body, ..
                        } => {
                            // Binder annotations supply the lexical telescope,
                            // never executable constant dependencies.
                            preparation.phase_push_local(&mut context, binder_type.clone())?;
                            reserve(&mut pending, limits.max_nodes)?;
                            pending.push(Frame::ExitLocal);
                            reserve(&mut pending, limits.max_nodes)?;
                            pending.push(Frame::Visit(body.clone(), None));
                        }
                        ExprNode::LetE {
                            type_, value, body, ..
                        } => {
                            if preparation.type_parameter(type_)? {
                                // A local type alias can determine later argument
                                // erasure. Substitute it capture-avoidantly, as
                                // ordinary proof preparation does, without visiting
                                // its static initializer as executable code.
                                let body = preparation.substitution(body, value)?;
                                reserve(&mut pending, limits.max_nodes)?;
                                pending.push(Frame::Visit(body, expected));
                            } else {
                                reserve(&mut pending, limits.max_nodes)?;
                                pending.push(Frame::LetBody(type_.clone(), body.clone()));
                                reserve(&mut pending, limits.max_nodes)?;
                                pending.push(Frame::Visit(value.clone(), Some(type_.clone())));
                            }
                        }
                        ExprNode::MData { expr, .. } => {
                            reserve(&mut pending, limits.max_nodes)?;
                            pending.push(Frame::Visit(expr.clone(), expected));
                        }
                        ExprNode::Proj { expr, .. } => {
                            reserve(&mut pending, limits.max_nodes)?;
                            pending.push(Frame::Visit(expr.clone(), None));
                        }
                        ExprNode::ForallE { .. }
                        | ExprNode::Sort { .. }
                        | ExprNode::BVar { .. }
                        | ExprNode::FVar { .. }
                        | ExprNode::MVar { .. }
                        | ExprNode::Lit { .. } => {}
                    }
                }
            }
        }
        Ok(dependencies)
    }

    fn phase_irrelevant(&mut self, type_: &Expr, context: &[Expr]) -> Result<bool, IngressError> {
        Ok(self.type_parameter(type_)? || self.proposition_type(type_, context)?)
    }

    fn phase_push_local(
        &mut self,
        context: &mut Vec<Expr>,
        type_: Expr,
    ) -> Result<(), IngressError> {
        self.tick()?;
        self.proof_context_depth(context.len().saturating_add(1))?;
        reserve(context, self.limits.max_context_depth)?;
        context.push(type_);
        Ok(())
    }
}

#[cfg(test)]
mod tests;
