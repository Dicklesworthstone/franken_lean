//! Proof-producing nested `SizeOf` specifications. The generated container
//! recursor and the container's ordinary `SizeOf` instance are extensionally,
//! but generally not definitionally, equal. Follow `SizeOfSpecNested` in the
//! pinned `Lean/Meta/SizeOf.lean`: induct on the container, use its constructor
//! specifications and induction hypotheses, and memoize `_sizeOf_<k>_eq`.
//!
//! All equality steps are ordinary `Eq.rec` terms. No constructor equation,
//! recursive-call shape, or successful candidate search is proof authority.
use super::*;
use fln_core::level::LevelView;
use fln_core::name::LeafView;

pub(super) struct NestedSpecs {
    helpers: Vec<(Name, Name)>,
    pub(super) parameters: Vec<Expr>,
    pub(super) instances: Vec<Expr>,
    active: Vec<Name>,
    pub(super) declarations: Vec<Declaration>,
}

impl NestedSpecs {
    pub(super) fn new(first: &InductiveVal, block: &[InductiveVal]) -> Self {
        Self {
            helpers: size_of_helpers(first, block).collect(),
            parameters: Vec::new(),
            instances: Vec::new(),
            active: Vec::new(),
            declarations: Vec::new(),
        }
    }
}

fn equation(left: Expr, right: Expr) -> Expr {
    apply_all(
        Expr::const_(Name::from_components(["Eq"]), vec![Level::one()]),
        [nat_const(), left, right],
    )
}

pub(super) fn reflexivity(value: Expr) -> Expr {
    apply_all(
        Expr::const_(Name::from_components(["Eq", "refl"]), vec![Level::one()]),
        [nat_const(), value],
    )
}

fn equation_sides(type_: &Expr) -> Option<(Expr, Expr)> {
    let (head, args) = operators::spine(type_);
    if !matches!(head.node(), ExprNode::Const { name, .. } if name == &Name::from_components(["Eq"]))
        || args.len() != 3
        || args[0] != nat_const()
    {
        return None;
    }
    Some((args[1].clone(), args[2].clone()))
}

fn add(left: Expr, right: Expr) -> Expr {
    apply_all(
        Expr::const_(Name::from_components(["Nat", "add"]), Vec::new()),
        [left, right],
    )
}

fn closed(expression: &Expr) -> bool {
    !expression.has_fvar()
        && !expression.has_loose_bvars()
        && !expression.has_expr_mvar()
        && !expression.has_level_mvar()
}

impl Context {
    fn nested_size_of_tick(&mut self, depth: usize) -> Result<(), NatDefinitionElabError> {
        // The recursive proof search follows sum spines and nested containers.
        // Charge every step and bound host recursion independently of the
        // kernel's later checking budget.
        self.tick()?;
        if depth >= (self.kernel.depth as usize).min(64) {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        Ok(())
    }

    fn nested_size_of_local(
        &mut self,
        name: &str,
        type_: Expr,
    ) -> Result<LocalDecl, NatDefinitionElabError> {
        let id = FVarId(self.fresh_name()?);
        self.txn.lctx.add_param(
            id.clone(),
            Name::from_components([name]),
            type_,
            BinderInfo::Default,
        );
        self.txn
            .lctx
            .find(&id)
            .cloned()
            .ok_or_else(|| failure(SourceInferenceError::Scope))
    }

    /// Transport a Nat-indexed proposition. Keeping the equality proof in the
    /// term also works in the bootstrap seed, before `congrArg`/`Eq.trans` exist.
    fn nested_size_of_transport(
        &mut self,
        left: Expr,
        right: Expr,
        proof: Expr,
        result: impl FnOnce(Expr) -> Expr,
        base: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let saved = self.txn.lctx.clone();
        let outcome = (|| {
            let endpoint = self.nested_size_of_local("b", nat_const())?;
            let b = Expr::fvar(endpoint.id.clone());
            let witness = self.nested_size_of_local("h", equation(left.clone(), b.clone()))?;
            let motive = self.close_binders(&[endpoint, witness], result(b), true)?;
            Ok(apply_all(
                Expr::const_(
                    Name::from_components(["Eq", "rec"]),
                    vec![Level::zero(), Level::one()],
                ),
                [nat_const(), left, motive, base, right, proof],
            ))
        })();
        self.txn.lctx = saved;
        outcome
    }

    fn nested_size_of_add_congruence(
        &mut self,
        a1: Expr,
        b1: Expr,
        a2: Expr,
        b2: Expr,
        first: Expr,
        second: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let left = add(a1.clone(), b1.clone());
        let left_first = left.clone();
        let b1_first = b1.clone();
        let first = self.nested_size_of_transport(
            a1,
            a2.clone(),
            first,
            move |a| equation(left_first, add(a, b1_first)),
            reflexivity(left.clone()),
        )?;
        self.nested_size_of_transport(b1, b2, second, move |b| equation(left, add(a2, b)), first)
    }

    /// Expose a sum without delta-reducing symbolic Nat.add into its
    /// course-of-values recursor. The native source reducer unfolds that
    /// implicit-reducible definition even at instances transparency. Core
    /// reduction plus the two selected definitions instead preserves its
    /// arithmetic spine, as the pin's native Nat reduction does.
    fn nested_size_of_expand(
        &mut self,
        nested: &NestedSpecs,
        value: &Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut value = self.reduce_source_core(value, UnificationTransparency::Instances, true)?;
        loop {
            self.tick()?;
            let (head, _) = operators::spine(&value);
            let ExprNode::Const { name, .. } = head.node() else {
                return Ok(value);
            };
            if name != &Name::from_components(["SizeOf", "sizeOf"])
                && !nested.helpers.iter().any(|(_, function)| function == name)
            {
                return Ok(value);
            }
            let Some(ConstantInfo::Defn(definition)) = self.txn.env.find(name).cloned() else {
                return Ok(value);
            };
            let unfolded = self.unfold_selected_definition(&value, &definition)?;
            let next =
                self.reduce_source_core(&unfolded, UnificationTransparency::Instances, true)?;
            if next == value {
                return Ok(value);
            }
            value = next;
        }
    }

    fn nested_size_of_add_sides(
        &mut self,
        value: &Expr,
    ) -> Result<Option<(Expr, Expr)>, NatDefinitionElabError> {
        let (head, arguments) = operators::spine(value);
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(None);
        };
        if name == &Name::from_components(["Nat", "add"]) && arguments.len() == 2 {
            return Ok(Some((arguments[0].clone(), arguments[1].clone())));
        }
        if name == &Name::from_components(["HAdd", "hAdd"]) && arguments.len() == 6 {
            let left = arguments[4].clone();
            let right = arguments[5].clone();
            // A matching spelling alone does not authorize replacing a user
            // dictionary by Nat.add. The complete applied term must convert.
            if self.coercion_eq(value, &add(left.clone(), right.clone()))? {
                return Ok(Some((left, right)));
            }
        }
        Ok(None)
    }

    pub(super) fn nested_size_of_sum(
        &mut self,
        nested: &mut NestedSpecs,
        hypotheses: &[LocalDecl],
        left: &Expr,
        right: &Expr,
        depth: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.nested_size_of_tick(depth)?;
        if self.coercion_eq(left, right)? {
            return Ok(Some(reflexivity(right.clone())));
        }
        let expanded_left = self.nested_size_of_expand(nested, left)?;
        let expanded_right = self.nested_size_of_expand(nested, right)?;
        let (Some((a1, b1)), Some((a2, b2))) = (
            self.nested_size_of_add_sides(&expanded_left)?,
            self.nested_size_of_add_sides(&expanded_right)?,
        ) else {
            return Ok(None);
        };
        let Some(first) = self.nested_size_of_sum(nested, hypotheses, &a1, &a2, depth + 1)? else {
            return Ok(None);
        };
        let Some(second) = self.nested_size_of_step(nested, hypotheses, &b1, &b2, depth + 1)?
        else {
            return Ok(None);
        };
        Ok(Some(self.nested_size_of_add_congruence(
            a1, b1, a2, b2, first, second,
        )?))
    }

    fn nested_size_of_step(
        &mut self,
        nested: &mut NestedSpecs,
        hypotheses: &[LocalDecl],
        left: &Expr,
        right: &Expr,
        depth: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.nested_size_of_tick(depth)?;
        if self.coercion_eq(left, right)? {
            return Ok(Some(reflexivity(right.clone())));
        }
        let Some(left) = self.nested_size_of_rec_to_helper(nested, left)? else {
            return Ok(None);
        };
        let target = equation(left.clone(), right.clone());
        for hypothesis in hypotheses {
            self.tick()?;
            if self.coercion_eq(&hypothesis.type_, &target)? {
                return Ok(Some(Expr::fvar(hypothesis.id.clone())));
            }
        }
        self.nested_size_of_auxiliary(nested, &left, right, depth + 1)
    }

    fn nested_size_of_rec_to_helper(
        &mut self,
        nested: &NestedSpecs,
        value: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let value = self.whnf_with_transparency(value, UnificationTransparency::Instances, true)?;
        let (head, args) = operators::spine(&value);
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        // An already folded helper can occur under an admitted specification.
        if nested.helpers.iter().any(|(_, function)| function == name) {
            return Ok(Some(value));
        }
        let Some((_, helper)) = nested.helpers.iter().find(|(recursor, _)| recursor == name) else {
            return Ok(None);
        };
        let Some(ConstantInfo::Rec(info)) = self.txn.env.find(name) else {
            return Ok(None);
        };
        let first_index =
            info.num_params as usize + info.num_motives as usize + info.num_minors as usize;
        let major = first_index + info.num_indices as usize;
        if args.len() != major + 1 || levels.is_empty() {
            return Ok(None);
        }
        Ok(Some(apply_all(
            Expr::const_(helper.clone(), levels[1..].to_vec()),
            nested
                .parameters
                .iter()
                .cloned()
                .chain(nested.instances.iter().cloned())
                .chain(args[first_index..].iter().cloned()),
        )))
    }

    /// Type reconstruction alone deliberately does not check application
    /// domains. Motive selection must compare every domain before choosing
    /// which member's helper applies to a mutual container.
    fn nested_size_of_apply(
        &mut self,
        mut function: Expr,
        arguments: &[Expr],
    ) -> Result<Option<(Expr, Expr)>, NatDefinitionElabError> {
        let Some(mut type_) = self.known_type(&function)? else {
            return Ok(None);
        };
        for argument in arguments {
            self.tick()?;
            type_ = self.whnf(&type_)?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = type_.node()
            else {
                return Ok(None);
            };
            let Some(actual) = self.known_type(argument)? else {
                return Ok(None);
            };
            if !self.coercion_eq(&actual, binder_type)? {
                return Ok(None);
            }
            type_ = self.substitute(body, argument)?;
            function = Expr::app(function, argument.clone());
        }
        Ok(Some((function, type_)))
    }

    fn nested_size_of_auxiliary(
        &mut self,
        nested: &mut NestedSpecs,
        left: &Expr,
        right: &Expr,
        depth: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.nested_size_of_tick(depth)?;
        let (head, args) = operators::spine(left);
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        let LeafView::Str(component) = name.leaf_view() else {
            return Ok(None);
        };
        let theorem_name = Name::str(name.parent(), format!("{component}_eq"));
        let theorem = Expr::const_(theorem_name.clone(), levels.clone());
        let target = equation(left.clone(), right.clone());
        if self.txn.env.contains(&theorem_name) {
            let Some((proof, type_)) = self.nested_size_of_apply(theorem, &args)? else {
                return Ok(None);
            };
            return Ok(self.coercion_eq(&type_, &target)?.then_some(proof));
        }
        if nested.active.contains(&theorem_name) {
            return Ok(None);
        }
        let mut level_params = Vec::with_capacity(levels.len());
        for level in levels {
            let LevelView::Param(parameter) = level.view() else {
                return Ok(None);
            };
            level_params.push(parameter.clone());
        }
        let Some(major) = args.last() else {
            return Ok(None);
        };
        let Some(major_type) = self.known_type(major)? else {
            return Ok(None);
        };
        let major_type = self.whnf(&major_type)?;
        let (container, container_args) = operators::spine(&major_type);
        let ExprNode::Const {
            name: container_name,
            ..
        } = container.node()
        else {
            return Ok(None);
        };
        let Some(ConstantInfo::Induct(info)) = self.txn.env.find(container_name).cloned() else {
            return Ok(None);
        };
        let num_params = info.num_params as usize;
        let num_indices = info.num_indices as usize;
        if container_args.len() != num_params + num_indices || args.len() <= num_indices {
            return Ok(None);
        }
        let base_count = args.len() - num_indices - 1;
        let saved = self.txn.lctx.clone();
        nested.active.push(theorem_name.clone());
        let outcome = (|| {
            let applied_container =
                apply_all(container, container_args[..num_params].iter().cloned());
            let Some(index_telescope) = self.known_type(&applied_container)? else {
                return Ok(None);
            };
            let (indices, _) = self.open_forall_telescope(&index_telescope, None)?;
            if indices.len() != num_indices {
                return Ok(None);
            }
            let type_ = apply_all(
                applied_container,
                indices.iter().map(|i| Expr::fvar(i.id.clone())),
            );
            let major = self.nested_size_of_local("x", type_)?;
            let mut parameters = Vec::with_capacity(args.len());
            for argument in &args[..base_count] {
                let ExprNode::FVar { id } = argument.node() else {
                    return Ok(None);
                };
                let Some(local) = self.txn.lctx.find(id) else {
                    return Ok(None);
                };
                parameters.push(local.clone());
            }
            parameters.extend(indices);
            parameters.push(major.clone());
            let left = apply_all(head, parameters.iter().map(|p| Expr::fvar(p.id.clone())));
            let Some(right) = self.size_of_field_term(&major)? else {
                return Ok(None);
            };
            let type_ = self.close_binders(&parameters, equation(left.clone(), right), false)?;
            let Some(value) = self.nested_size_of_induction(nested, &info, &left, depth + 1)?
            else {
                return Ok(None);
            };
            let value = self.close_binders(&parameters, value, true)?;
            if !closed(&type_) || !closed(&value) {
                return Ok(None);
            }
            Ok(Some(TheoremVal {
                base: ConstantVal {
                    name: theorem_name.clone(),
                    level_params,
                    type_,
                },
                value,
                all: vec![theorem_name.clone()],
            }))
        })();
        nested.active.pop();
        self.txn.lctx = saved;
        let Some(declaration) = outcome? else {
            return Ok(None);
        };
        let declaration = Declaration::Thm(declaration);
        let environment = self.txn.env.clone();
        self.txn.env = self.admit_auxiliary_into_env(&environment, declaration.clone())?;
        nested.declarations.push(declaration);
        let Some((proof, type_)) = self.nested_size_of_apply(theorem, &args)? else {
            return Ok(None);
        };
        Ok(self.coercion_eq(&type_, &target)?.then_some(proof))
    }

    fn nested_size_of_induction(
        &mut self,
        nested: &mut NestedSpecs,
        container_info: &InductiveVal,
        left: &Expr,
        depth: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.nested_size_of_tick(depth)?;
        let (helper, helper_args) = operators::spine(left);
        let ExprNode::Const {
            levels: helper_levels,
            ..
        } = helper.node()
        else {
            return Ok(None);
        };
        let num_indices = container_info.num_indices as usize;
        if helper_args.len() <= num_indices {
            return Ok(None);
        }
        let base_count = helper_args.len() - num_indices - 1;
        let base_args = &helper_args[..base_count];
        let indices_major = &helper_args[base_count..];
        let Some(major_type) =
            self.known_type(helper_args.last().expect("nonempty helper arguments"))?
        else {
            return Ok(None);
        };
        let major_type = self.whnf(&major_type)?;
        let (head, arguments) = operators::spine(&major_type);
        let ExprNode::Const { levels, .. } = head.node() else {
            return Ok(None);
        };
        let recursor_name = Name::str(container_info.base.name.clone(), "rec");
        let Some(ConstantInfo::Rec(recursor)) = self.txn.env.find(&recursor_name).cloned() else {
            return Ok(None);
        };
        if recursor.is_unsafe || arguments.len() < recursor.num_params as usize {
            return Ok(None);
        }
        let mut recursor_levels = vec![Level::zero()];
        recursor_levels.extend(levels.iter().cloned());
        let mut value = apply_all(
            Expr::const_(recursor_name, recursor_levels),
            arguments[..recursor.num_params as usize].iter().cloned(),
        );
        for _ in 0..recursor.num_motives {
            self.tick()?;
            let Some(type_) = self.known_type(&value)? else {
                return Ok(None);
            };
            let type_ = self.whnf(&type_)?;
            let ExprNode::ForallE { binder_type, .. } = type_.node() else {
                return Ok(None);
            };
            let saved = self.txn.lctx.clone();
            let outcome = (|| {
                let (ys, _) = self.open_forall_telescope(binder_type, None)?;
                let Some(major) = ys.last() else {
                    return Ok(None);
                };
                let mut arguments = base_args.to_vec();
                arguments.extend(ys.iter().map(|y| Expr::fvar(y.id.clone())));
                let mut selected = None;
                for (_, name) in &nested.helpers {
                    let candidate = Expr::const_(name.clone(), helper_levels.clone());
                    if let Some((candidate, type_)) =
                        self.nested_size_of_apply(candidate, &arguments)?
                        && self.coercion_eq(&type_, &nat_const())?
                    {
                        selected = Some(candidate);
                        break;
                    }
                }
                let Some(left) = selected else {
                    return Ok(None);
                };
                let Some(right) = self.size_of_field_term(major)? else {
                    return Ok(None);
                };
                Ok(Some(self.close_binders(
                    &ys,
                    equation(left, right),
                    true,
                )?))
            })();
            self.txn.lctx = saved;
            let Some(motive) = outcome? else {
                return Ok(None);
            };
            value = Expr::app(value, motive);
        }
        for _ in 0..recursor.num_minors {
            self.tick()?;
            let Some(type_) = self.known_type(&value)? else {
                return Ok(None);
            };
            let type_ = self.whnf(&type_)?;
            let ExprNode::ForallE { binder_type, .. } = type_.node() else {
                return Ok(None);
            };
            let saved = self.txn.lctx.clone();
            let outcome = (|| {
                let (ys, target) = self.open_forall_telescope(binder_type, None)?;
                let target = self.whnf(&target)?;
                let Some((left, right)) = equation_sides(&target) else {
                    return Ok(None);
                };
                let proof = if self.coercion_eq(&left, &right)? {
                    reflexivity(right)
                } else {
                    let (_, right_args) = operators::spine(&right);
                    let Some(ctor_app) = right_args.last() else {
                        return Ok(None);
                    };
                    let Some((spec, spec_type)) = self.nested_size_of_spec_instance(ctor_app)?
                    else {
                        return Ok(None);
                    };
                    let spec_type = self.whnf(&spec_type)?;
                    let Some((spec_left, expanded)) = equation_sides(&spec_type) else {
                        return Ok(None);
                    };
                    if !self.coercion_eq(&right, &spec_left)? {
                        return Ok(None);
                    }
                    let Some(first) =
                        self.nested_size_of_sum(nested, &ys, &left, &expanded, depth + 1)?
                    else {
                        return Ok(None);
                    };
                    // spec : right = expanded. First obtain expanded = right,
                    // then transport the induction proof's right endpoint.
                    let right_result = right.clone();
                    let reverse = self.nested_size_of_transport(
                        right.clone(),
                        expanded.clone(),
                        spec,
                        move |endpoint| equation(endpoint, right_result),
                        reflexivity(right.clone()),
                    )?;
                    self.nested_size_of_transport(
                        expanded,
                        right,
                        reverse,
                        move |endpoint| equation(left, endpoint),
                        first,
                    )?
                };
                Ok(Some(self.close_binders(&ys, proof, true)?))
            })();
            self.txn.lctx = saved;
            let Some(minor) = outcome? else {
                return Ok(None);
            };
            value = Expr::app(value, minor);
        }
        Ok(Some(apply_all(value, indices_major.iter().cloned())))
    }

    /// Apply the container's actual constructor specification, synthesizing
    /// only the intervening SizeOf dictionaries. A custom selected dictionary
    /// must still agree with the specification at the caller's equality check.
    fn nested_size_of_spec_instance(
        &mut self,
        constructor: &Expr,
    ) -> Result<Option<(Expr, Expr)>, NatDefinitionElabError> {
        let (head, arguments) = operators::spine(constructor);
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Ctor(info)) = self.txn.env.find(name).cloned() else {
            return Ok(None);
        };
        if arguments.len() != info.num_params as usize + info.num_fields as usize {
            return Ok(None);
        }
        let spec_name = size_of_spec_name(name);
        if !self.txn.env.contains(&spec_name) {
            return Ok(None);
        }
        let mut value = Expr::const_(spec_name, levels.clone());
        let Some(mut type_) = self.known_type(&value)? else {
            return Ok(None);
        };
        let saved = self.txn.lctx.clone();
        let telescope = self.open_forall_telescope(&type_, None);
        self.txn.lctx = saved;
        let (telescope, _) = telescope?;
        let arity = telescope.len();
        if arity < arguments.len() {
            return Ok(None);
        }
        let first_field = arity - info.num_fields as usize;
        for index in 0..arity {
            self.tick()?;
            type_ = self.whnf(&type_)?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = type_.node()
            else {
                return Ok(None);
            };
            let argument = if index < info.num_params as usize {
                arguments[index].clone()
            } else if index >= first_field {
                arguments[index - first_field + info.num_params as usize].clone()
            } else {
                let Some(instance) = self.coercion_instance(binder_type.clone())? else {
                    return Ok(None);
                };
                let instance = self.instantiate(&instance)?;
                if instance.has_expr_mvar() || instance.has_level_mvar() {
                    return Ok(None);
                }
                instance
            };
            let Some(actual) = self.known_type(&argument)? else {
                return Ok(None);
            };
            if !self.coercion_eq(&actual, binder_type)? {
                return Ok(None);
            }
            type_ = self.substitute(body, &argument)?;
            value = Expr::app(value, argument);
        }
        Ok(Some((value, type_)))
    }
}
