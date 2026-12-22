//! Parameter modes for native instance search, derived from admitted class types.
//!
//! Output annotations affect search only. They do not erase a typing obligation:
//! the selected result must still unify with the original goal before publication.
use super::*;

mod universes;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ParameterMode {
    Input,
    Output,
    SemiOutput,
}

pub(super) struct PreparedTarget {
    pub target: Expr,
    pub expected: Expr,
    /// Erased outputs use placeholders; known prerequisite outputs remain.
    /// Bare unknown semi-outputs are alpha-canonicalized. Never a checker input.
    pub key: Expr,
    /// Caller expression metavariables occurring inside constructor-headed input
    /// arguments (e.g. `Option ?α` in `ForM m (Option ?α) α`). Treated read-only
    /// during candidate matching (`withNewMCtxDepth`), then unified by `outParam`
    /// reconciliation once a parametric instance succeeds.
    pub input_mvars: Vec<MVarId>,
}

impl Context {
    /// An implicit projection argument can still occupy an instance-implicit
    /// slot in the class telescope. The pin's `synthPending` fills that slot
    /// from its own class search; it does not infer it from an arbitrary outer
    /// candidate. Keep the same nesting bound and speculative-state discipline.
    fn synthesize_instance_input(
        &mut self,
        argument: &Expr,
        registry: &InstanceRegistry,
    ) -> Result<(), NatDefinitionElabError> {
        let ExprNode::MVar { id } = argument.node() else {
            return Ok(());
        };
        if self.synth_pending_depth > self.max_synth_pending_depth() {
            return Ok(());
        }
        let declaration = self
            .txn
            .mvars
            .get_decl(id)
            .ok_or_else(|| failure(SourceInferenceError::Scope))?;
        if declaration.kind == MetavarKind::SyntheticOpaque && !self.instance_goals.contains(id) {
            return Ok(());
        }
        let mut trial = self.clone();
        let locals = trial.txn.lctx.clone();
        let equations = std::mem::take(&mut trial.equations);
        trial.synth_pending_depth = trial.synth_pending_depth.saturating_add(1);
        let result = trial.search_instance(id.clone(), registry);
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        if result? == SearchResult::Solved {
            trial.txn.lctx = locals;
            trial.equations = equations;
            trial.synth_pending_depth = self.synth_pending_depth;
            *self = trial;
        }
        Ok(())
    }

    fn instance_parameter_mode(
        &mut self,
        domain: &Expr,
    ) -> Result<ParameterMode, NatDefinitionElabError> {
        // Do not unfold the annotation itself: both gadgets are identities.
        // Only the exact root names have parameter-mode semantics.
        let mut domain = domain;
        loop {
            self.tick()?;
            match domain.node() {
                ExprNode::MData { expr, .. } => domain = expr,
                ExprNode::App { f, .. } => {
                    let mut head = f;
                    loop {
                        self.tick()?;
                        match head.node() {
                            ExprNode::MData { expr, .. } => head = expr,
                            ExprNode::Const { name, .. }
                                if name == &Name::from_components(["outParam"]) =>
                            {
                                return Ok(ParameterMode::Output);
                            }
                            ExprNode::Const { name, .. }
                                if name == &Name::from_components(["semiOutParam"]) =>
                            {
                                return Ok(ParameterMode::SemiOutput);
                            }
                            _ => return Ok(ParameterMode::Input),
                        }
                    }
                }
                _ => return Ok(ParameterMode::Input),
            }
        }
    }

    /// Classify the declared telescope, before substituting any query arguments.
    /// An instance parameter depending on an output is itself an output (Lean
    /// v4.32.0 Class.checkOutParam, issue #1852). Ordinary dependent parameters
    /// are invalid: replacing their dependencies alone would make the target
    /// ill-typed. Semi-outputs do not propagate this rule.
    fn instance_parameter_modes(
        &mut self,
        class_type: &Expr,
    ) -> Result<Vec<ParameterMode>, NatDefinitionElabError> {
        let mut modes = Vec::new();
        let mut telescope = class_type;
        loop {
            self.tick()?;
            match telescope.node() {
                ExprNode::MData { expr, .. } => telescope = expr,
                ExprNode::ForallE {
                    binder_type,
                    body,
                    binder_info,
                    ..
                } => {
                    let mut mode = self.instance_parameter_mode(binder_type)?;
                    if mode != ParameterMode::Output {
                        for (index, previous) in modes.iter().rev().enumerate() {
                            self.tick()?;
                            if *previous != ParameterMode::Output {
                                continue;
                            }
                            let index = u32::try_from(index)
                                .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
                            // has_loose_bvar accounts for binders inside the
                            // domain; a nested binder is not a class parameter.
                            if binder_type.has_loose_bvar(index) {
                                if *binder_info != BinderInfo::InstImplicit {
                                    return Err(failure(
                                        SourceInferenceError::InvalidInstanceBinder,
                                    ));
                                }
                                mode = ParameterMode::Output;
                                break;
                            }
                        }
                    }
                    modes.push(mode);
                    telescope = body;
                }
                ExprNode::Sort { .. } => return Ok(modes),
                _ => return Err(failure(SourceInferenceError::InvalidInstanceBinder)),
            }
        }
    }

    fn class_parameter_modes(
        &mut self,
        class: &Name,
        type_: &Expr,
        registry: &InstanceRegistry,
    ) -> Result<Vec<ParameterMode>, NatDefinitionElabError> {
        let mut modes = self.instance_parameter_modes(type_)?;
        if let Some(parameters) = registry.imported_class_parameters(class) {
            for (index, mode) in modes.iter_mut().enumerate() {
                self.tick()?;
                if parameters.out_params.contains(&(index as u32)) {
                    *mode = ParameterMode::Output;
                } else if *mode == ParameterMode::Output {
                    *mode = ParameterMode::Input;
                }
            }
        }
        Ok(modes)
    }

    /// Whether this blocked prerequisite reads one of the caller's `unknowns` as an ordinary
    /// input and its class has an instance to compare with it. The pin holds those unknowns
    /// read-only, so that comparison throws `isDefEqStuck` out of the whole search; a class
    /// without instances only fails the candidate.
    pub(super) fn instance_goal_waits_for(
        &mut self,
        goal: &MVarId,
        unknowns: &std::collections::HashSet<MVarId>,
        registry: &InstanceRegistry,
    ) -> Result<bool, NatDefinitionElabError> {
        let type_ = self
            .txn
            .mvars
            .get_decl(goal)
            .map(|decl| decl.type_.clone())
            .ok_or_else(|| failure(SourceInferenceError::Scope))?;
        let mut head = self.instantiate(&type_)?;
        while let ExprNode::ForallE { body, .. } = head.node() {
            self.tick()?;
            head = body.clone();
        }
        let mut arguments = Vec::new();
        loop {
            self.tick()?;
            head = match head.node() {
                ExprNode::App { f, a } => {
                    arguments.push(a.clone());
                    f.clone()
                }
                ExprNode::MData { expr, .. } => expr.clone(),
                _ => break,
            };
        }
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(false);
        };
        if !registry.is_class(name) || registry.candidates(name).is_empty() {
            return Ok(false);
        }
        let Some(info) = self.txn.env.find(name).cloned() else {
            return Ok(false);
        };
        let modes = self.class_parameter_modes(name, &info.constant_val().type_, registry)?;
        Ok(arguments
            .iter()
            .rev()
            .zip(modes)
            .filter(|(_, mode)| *mode == ParameterMode::Input)
            .any(|(argument, _)| {
                self.txn
                    .mvars
                    .collect_mvars(argument)
                    .iter()
                    .any(|id| unknowns.contains(id))
            }))
    }

    /// `None` is a blocked input, not an exhausted instance search. Callers run
    /// this in a speculative context, so preparation never publishes fresh holes
    /// when a later input is blocked. The class must already be registered.
    pub(super) fn prepare_instance_target(
        &mut self,
        target: &Expr,
        registry: &InstanceRegistry,
        erase_known_outputs: bool,
    ) -> Result<Option<PreparedTarget>, NatDefinitionElabError> {
        let mut head = target.clone();
        let mut arguments = Vec::new();
        loop {
            self.tick()?;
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
            return Err(failure(SourceInferenceError::InvalidInstanceBinder));
        };
        let info = self
            .txn
            .env
            .find(name)
            .cloned()
            .ok_or_else(|| failure(SourceInferenceError::UnknownConstant(name.clone())))?;
        let base = info.constant_val();
        let imported = registry.imported_class_parameters(name);
        let modes = self.class_parameter_modes(name, &base.type_, registry)?;
        if arguments.len() != modes.len() {
            return Err(failure(SourceInferenceError::InvalidInstanceBinder));
        }
        // The outer request runs the pin's `preprocessOutParam`, even for
        // known outputs. Prerequisites go directly to `tryResolve` instead:
        // all their output values, repeated variables and dependent structure
        // must constrain candidate selection, even when still unknown.
        let (mut prepared_levels, mut key_levels) = if let Some(parameters) = imported {
            self.instance_explicit_output_levels(
                &base.level_params,
                levels,
                &parameters.out_level_params,
            )?
        } else {
            self.instance_search_levels(&base.type_, &modes, &base.level_params, levels)?
        };
        if !erase_known_outputs {
            for ((prepared, key), original) in
                prepared_levels.iter_mut().zip(&mut key_levels).zip(levels)
            {
                self.tick()?;
                *prepared = original.clone();
                *key = original.clone();
            }
        }
        let levels = prepared_levels;
        let mut telescope = self.instantiate_params(&base.type_, &base.level_params, &levels)?;
        let mut prepared = Expr::const_(name.clone(), levels);
        let mut key = Expr::const_(name.clone(), key_levels);
        let mut semi_holes = Vec::new();
        let mut input_mvars = Vec::new();
        for (argument, mode) in arguments.into_iter().rev().zip(modes) {
            self.tick()?;
            telescope = self.instance_type(&telescope)?;
            let ExprNode::ForallE {
                binder_type,
                binder_info,
                body,
                ..
            } = telescope.node()
            else {
                return Err(failure(SourceInferenceError::InvalidInstanceBinder));
            };
            let body = body.clone();
            let mut argument = self.instantiate(&argument)?;
            if mode == ParameterMode::Input && *binder_info == BinderInfo::InstImplicit {
                self.synthesize_instance_input(&argument, registry)?;
                argument = self.instantiate(&argument)?;
            }
            let erase_output = mode == ParameterMode::Output && erase_known_outputs;
            let selected = match mode {
                // An unknown input blocks the goal. A universe hole does not: the pin searches
                // under `withNewMCtxDepth (allowLevelAssignments := true)`, so `Inhabited PUnit.{?u}`
                // is answered by `instInhabitedPUnit.{?u}`. A constructor/constant-headed input
                // carrying inner expression holes (`ForM m (Option ?α) α`, `Membership ?β (Option ?α)`)
                // may also match a parametric instance while treating those caller holes as read-only.
                ParameterMode::Input => {
                    if argument.has_expr_mvar() {
                        let mut head = &argument;
                        let mut arg_spine = Vec::new();
                        loop {
                            self.tick()?;
                            match head.node() {
                                ExprNode::App { f, a } => {
                                    arg_spine.push(a);
                                    head = f;
                                }
                                ExprNode::MData { expr: f, .. } => {
                                    head = f;
                                }
                                _ => break,
                            }
                        }
                        if !matches!(
                            head.node(),
                            ExprNode::Const { .. }
                                | ExprNode::Sort { .. }
                                | ExprNode::ForallE { .. }
                        ) {
                            return Ok(None);
                        }
                        if *name == Name::from_components(["Decidable"]) {
                            arg_spine.reverse();
                            if decidable_predicate_has_bare_mvar_carrier(head, &arg_spine)
                                && !self.lctx_may_provide_decidable(registry)?
                            {
                                return Ok(None);
                            }
                        }
                        input_mvars.extend(self.txn.mvars.collect_mvars(&argument));
                    }
                    argument.clone()
                }
                ParameterMode::Output if erase_output => {
                    // The marker controls selection, not the fresh hole's type.
                    // A recursive candidate normally declares this parameter
                    // without `outParam`. Keep both holes at the same reducible
                    // domain so the typed table recognizes the recursive query
                    // instead of constructing a second generator for it.
                    let domain = self.instance_type(binder_type)?;
                    self.hole(domain)?
                }
                ParameterMode::Output => argument.clone(),
                ParameterMode::SemiOutput => argument.clone(),
            };
            let key_argument = if erase_output {
                Expr::bvar(0).expect("fixed cycle-key placeholder")
            } else if mode == ParameterMode::SemiOutput
                && let ExprNode::MVar { id } = argument.node()
            {
                // Unknown semi-outputs are query variables, not fresh query
                // identities. Preserve repeated-variable equality, and never
                // erase a known semi-output (which filters candidate matching).
                let mut position = None;
                for (index, previous) in semi_holes.iter().enumerate() {
                    self.tick()?;
                    if previous == id {
                        position = Some(index);
                        break;
                    }
                }
                let index = position.unwrap_or(semi_holes.len());
                if position.is_none() {
                    semi_holes.push(id.clone());
                }
                let index = u32::try_from(index + 1)
                    .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
                Expr::bvar(index).map_err(|_| failure(SourceInferenceError::Scope))?
            } else {
                argument
            };
            telescope = self.substitute(&body, &selected)?;
            prepared = Expr::app(prepared, selected);
            key = Expr::app(key, key_argument);
        }
        if !matches!(
            self.instance_type(&telescope)?.node(),
            ExprNode::Sort { .. }
        ) {
            return Err(failure(SourceInferenceError::InvalidInstanceBinder));
        }
        Ok(Some(PreparedTarget {
            target: prepared,
            expected: target.clone(),
            key,
            input_mvars,
        }))
    }

    fn lctx_may_provide_decidable(
        &mut self,
        registry: &InstanceRegistry,
    ) -> Result<bool, NatDefinitionElabError> {
        let decidable = Name::from_components(["Decidable"]);
        let decls = self.txn.lctx.decls().to_vec();
        for decl in decls {
            self.tick()?;
            if decl.binder_info == BinderInfo::InstImplicit
                || self
                    .local_instance_class(&decl.type_, registry)?
                    .is_some_and(|class| class == decidable)
            {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

fn peel_mdata(mut expr: &Expr) -> &Expr {
    while let ExprNode::MData { expr: inner, .. } = expr.node() {
        expr = inner;
    }
    expr
}

fn decidable_predicate_has_bare_mvar_carrier(head: &Expr, args: &[&Expr]) -> bool {
    let ExprNode::Const { name, .. } = head.node() else {
        return false;
    };
    let is_eq = *name == Name::from_components(["Eq"]) || *name == Name::from_components(["Ne"]);
    if is_eq {
        return args
            .first()
            .is_some_and(|arg| matches!(peel_mdata(arg).node(), ExprNode::MVar { .. }));
    }
    let is_rel = *name == Name::from_components(["LE", "le"])
        || *name == Name::from_components(["LT", "lt"])
        || *name == Name::from_components(["GE", "ge"])
        || *name == Name::from_components(["GT", "gt"])
        || *name == Name::from_components(["Dvd", "dvd"]);
    if is_rel {
        return args
            .first()
            .is_some_and(|arg| matches!(peel_mdata(arg).node(), ExprNode::MVar { .. }))
            || args
                .get(1)
                .is_some_and(|arg| matches!(peel_mdata(arg).node(), ExprNode::MVar { .. }));
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    fn context() -> Context {
        Context::new(
            &Environment::new(),
            Budget::for_stack_bytes(2 * 1024 * 1024),
        )
    }

    fn annotation(name: &str, domain: Expr) -> Expr {
        Expr::app(Expr::const_(Name::from_components([name]), vec![]), domain)
    }

    fn telescope(parameters: Vec<(Expr, BinderInfo)>) -> Expr {
        parameters.into_iter().rev().fold(
            Expr::sort(Level::one()),
            |body, (domain, binder_info)| {
                Expr::forall_e(Name::anonymous(), domain, body, binder_info)
            },
        )
    }

    #[test]
    fn parameter_modes_recognize_only_exact_fully_applied_root_annotations() {
        let mut context = context();
        let sort = Expr::sort(Level::one());
        for (name, expected) in [
            (Name::from_components(["outParam"]), ParameterMode::Output),
            (
                Name::from_components(["semiOutParam"]),
                ParameterMode::SemiOutput,
            ),
            (
                Name::from_components(["User", "outParam"]),
                ParameterMode::Input,
            ),
        ] {
            let head = Expr::const_(name, vec![]);
            assert_eq!(
                context.instance_parameter_mode(&head).unwrap(),
                ParameterMode::Input
            );
            let annotation = Expr::app(head, sort.clone());
            assert_eq!(
                context.instance_parameter_mode(&annotation).unwrap(),
                expected
            );
            assert_eq!(
                context
                    .instance_parameter_mode(&Expr::app(annotation, sort.clone()))
                    .unwrap(),
                ParameterMode::Input
            );
        }
        assert_eq!(
            context.instance_parameter_mode(&sort).unwrap(),
            ParameterMode::Input
        );
    }

    #[test]
    fn dependent_instance_outputs_propagate_transitively() {
        let type_ = telescope(vec![
            (
                annotation("outParam", Expr::sort(Level::one())),
                BinderInfo::Default,
            ),
            (
                annotation("D", Expr::bvar(0).unwrap()),
                BinderInfo::InstImplicit,
            ),
            (
                annotation("E", Expr::bvar(0).unwrap()),
                BinderInfo::InstImplicit,
            ),
        ]);
        assert_eq!(
            context().instance_parameter_modes(&type_).unwrap(),
            vec![ParameterMode::Output; 3]
        );
    }

    #[test]
    fn output_dependencies_count_intervening_inputs_and_nested_binders() {
        let sort = Expr::sort(Level::one());
        let nested = Expr::forall_e(
            Name::anonymous(),
            sort.clone(),
            annotation("D", Expr::bvar(2).unwrap()),
            BinderInfo::Default,
        );
        let type_ = telescope(vec![
            (annotation("outParam", sort.clone()), BinderInfo::Default),
            (sort, BinderInfo::Default),
            (nested, BinderInfo::InstImplicit),
        ]);
        assert_eq!(
            context().instance_parameter_modes(&type_).unwrap(),
            vec![
                ParameterMode::Output,
                ParameterMode::Input,
                ParameterMode::Output
            ]
        );
    }

    #[test]
    fn nested_bound_variables_are_not_output_dependencies() {
        let sort = Expr::sort(Level::one());
        let nested = Expr::forall_e(
            Name::anonymous(),
            sort.clone(),
            annotation("D", Expr::bvar(0).unwrap()),
            BinderInfo::Default,
        );
        let type_ = telescope(vec![
            (annotation("outParam", sort), BinderInfo::Default),
            (nested, BinderInfo::InstImplicit),
        ]);
        assert_eq!(
            context().instance_parameter_modes(&type_).unwrap(),
            vec![ParameterMode::Output, ParameterMode::Input]
        );
    }

    #[test]
    fn ordinary_output_dependencies_are_refused_unless_explicitly_marked() {
        for binder_info in [
            BinderInfo::Default,
            BinderInfo::Implicit,
            BinderInfo::StrictImplicit,
        ] {
            let output = annotation("outParam", Expr::sort(Level::one()));
            let invalid = telescope(vec![
                (output.clone(), BinderInfo::Default),
                (Expr::bvar(0).unwrap(), binder_info),
            ]);
            assert!(matches!(
                context().instance_parameter_modes(&invalid),
                Err(NatDefinitionElabError::Inference(
                    SourceInferenceError::InvalidInstanceBinder
                ))
            ));
            let valid = telescope(vec![
                (output, BinderInfo::Default),
                (annotation("outParam", Expr::bvar(0).unwrap()), binder_info),
            ]);
            assert_eq!(
                context().instance_parameter_modes(&valid).unwrap(),
                vec![ParameterMode::Output; 2]
            );
        }
    }

    #[test]
    fn semi_outputs_do_not_turn_dependent_instances_into_outputs() {
        let type_ = telescope(vec![
            (
                annotation("semiOutParam", Expr::sort(Level::one())),
                BinderInfo::Default,
            ),
            (
                annotation("D", Expr::bvar(0).unwrap()),
                BinderInfo::InstImplicit,
            ),
        ]);
        assert_eq!(
            context().instance_parameter_modes(&type_).unwrap(),
            vec![ParameterMode::SemiOutput, ParameterMode::Input]
        );
    }

    #[test]
    fn parameter_classification_exhaustion_is_not_a_class_refusal() {
        let mut context = context();
        context.txn.budget.heartbeats_consumed = context.txn.budget.max_heartbeats;
        assert!(matches!(
            context.instance_parameter_modes(&Expr::sort(Level::one())),
            Err(NatDefinitionElabError::Inference(
                SourceInferenceError::ResourceLimit
            ))
        ));
    }
}
