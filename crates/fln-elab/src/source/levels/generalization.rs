//! Close declaration-local universe holes only after inference has finished.
//!
//! Generalization introduces rigid parameters, never an assumption or a kernel
//! shortcut. The ordinary declaration checker still validates the resulting
//! polymorphic type and value together.

use super::super::*;
use fln_core::level::LevelView;
use std::collections::HashSet;

impl Context {
    /// Header term holes remain errors even when universe holes may be solved
    /// by the body. This deliberately does not weaken query finalization.
    pub(in crate::source) fn require_resolved_terms(
        &self,
        terms: &[Expr],
    ) -> Result<(), NatDefinitionElabError> {
        let mut holes = HashSet::new();
        for term in terms {
            holes.extend(self.txn.mvars.collect_mvars(term));
        }
        // A let-rec's value is deliberately not available while its enclosing
        // declaration elaborates. These are registered, already elaborated
        // obligations, not inference holes; declaration completion assigns
        // them before the final closed-term check and kernel admission.
        for pending in &self.deferred_local_functions {
            holes.remove(&pending.id);
        }
        if let Some(state) = &self.partial {
            for pending in state.locals.obligations() {
                holes.remove(pending);
            }
        }
        if let Some(depth) = self.where_finally_refinement_depth
            && let Some(frames) = self.refinements.get(depth..)
        {
            for frame in frames {
                for (_, goal) in &frame.holes {
                    holes.remove(&goal.id);
                }
            }
        }
        if holes.is_empty() {
            Ok(())
        } else {
            if let Some(error) = self.postponed_application_errors.first() {
                return Err(error.clone());
            }
            Err(failure(SourceInferenceError::UnresolvedHoles {
                count: holes.len(),
            }))
        }
    }

    /// Generalize only reachable, still-unassigned universes in fully inferred
    /// declaration roots (including parameter domains). Residual constraints,
    /// missing instances, and expression holes must be resolved first.
    pub(in crate::source) fn generalize_declaration_universes(
        &mut self,
        terms: &[Expr],
    ) -> Result<(), NatDefinitionElabError> {
        self.generalize_header_universes(terms, &[])
    }

    /// The same when the declaration also has `bodies`. Only the holes of its `headers` become
    /// parameters (`levelMVarToParamTypesPreDecls`, vendored `Lean/Elab/PreDefinition/Basic.lean:
    /// 56-58`); one that only a body has is an error (`ensureNoUnassignedLevelMVarsAtPreDef`,
    /// `PreDefinition/Main.lean:76-99`), so `let h := Sum Nat; 3` is refused. A body's own
    /// parameters still reserve their names.
    pub(in crate::source) fn generalize_header_universes(
        &mut self,
        headers: &[Expr],
        bodies: &[Expr],
    ) -> Result<(), NatDefinitionElabError> {
        self.resolve_instances(true)?;
        self.flush(true)?;
        let mut roots = Vec::with_capacity(headers.len() + bodies.len());
        for term in headers.iter().chain(bodies) {
            roots.push(self.instantiate(term)?);
        }
        self.require_resolved_terms(&roots)?;
        self.generalize_root_universes(&roots, headers.len())?;
        for body in &roots[headers.len()..] {
            if self.instantiate(body)?.has_level_mvar() {
                return Err(failure(SourceInferenceError::UnresolvedUniverses));
            }
        }
        Ok(())
    }

    /// Give the holes of the first `headers` roots parameters whose names no root uses.
    fn generalize_root_universes(
        &mut self,
        roots: &[Expr],
        headers: usize,
    ) -> Result<(), NatDefinitionElabError> {
        // Instantiated roots carry exact, cached subtree flags. With no
        // reachable universe hole the scan cannot publish any assignment or
        // parameter, so avoid walking a fully monomorphic declaration. Keep
        // every finalization check above this shortcut.
        let mut has_holes = false;
        for root in &roots[..headers] {
            self.tick()?;
            if root.has_level_mvar() {
                has_holes = true;
                break;
            }
        }
        if !has_holes {
            return Ok(());
        }

        let mut reserved: HashSet<Name> = self.level_params.iter().cloned().collect();
        reserved.extend(self.source_scope.universes.iter().cloned());
        let mut pending: Vec<_> = roots
            .iter()
            .enumerate()
            .rev()
            .map(|(index, root)| (root, index < headers))
            .collect();
        let mut seen = HashSet::new();
        let mut level_seen = HashSet::new();
        let mut hole_seen = HashSet::new();
        let mut holes = Vec::new();
        // Every header root is scanned before the first body, so a shared subterm counts as the
        // header's.
        while let Some((expr, header)) = pending.pop() {
            self.tick()?;
            if !seen.insert(expr.allocation_identity()) {
                continue;
            }
            // Closed proof fragments cannot contribute holes or reserved
            // names. A rigid parameter still requires traversal even when
            // its subtree contains no holes: a later root can reserve u_1.
            if !expr.has_level_mvar() && !expr.has_level_param() {
                continue;
            }
            let mut levels = Vec::new();
            match expr.node() {
                ExprNode::Sort { level } => levels.push(level),
                ExprNode::Const { levels: args, .. } => levels.extend(args.iter().rev()),
                ExprNode::App { f, a } => pending.extend([(a, header), (f, header)]),
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => pending.extend([(body, header), (binder_type, header)]),
                ExprNode::LetE {
                    type_, value, body, ..
                } => pending.extend([(body, header), (value, header), (type_, header)]),
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                    pending.push((expr, header));
                }
                _ => {}
            }
            while let Some(level) = levels.pop() {
                self.tick()?;
                if !level_seen.insert(std::ptr::from_ref(level)) {
                    continue;
                }
                match level.view() {
                    LevelView::Param(name) => {
                        reserved.insert(name.clone());
                    }
                    LevelView::MVar(id) => {
                        if header && hole_seen.insert(id.clone()) {
                            holes.push(id.clone());
                        }
                    }
                    LevelView::Succ(inner) => levels.push(inner),
                    LevelView::Max(left, right) | LevelView::IMax(left, right) => {
                        levels.extend([right, left]);
                    }
                    LevelView::Zero => {}
                }
            }
        }

        // Stage all names before publishing any generalization assignment.
        // Source-order traversal, not hash-map iteration or allocation IDs,
        // determines their order. Reserve names from all roots before choosing
        // one, including rigid parameters seen only in the declaration body.
        let mut assignments = Vec::with_capacity(holes.len());
        let mut next = 1_u64;
        for id in holes {
            let name = loop {
                self.tick()?;
                let spelling = format!("u_{next}");
                next = next
                    .checked_add(1)
                    .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
                let name = Name::from_components([spelling.as_str()]);
                if reserved.insert(name.clone()) {
                    break name;
                }
            };
            assignments.push((id, name));
        }
        for (id, name) in assignments {
            self.assign_level(id, Level::param(name.clone()))?;
            self.txn.universes.note_generalized(name.clone());
            self.level_params.push(name);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn context() -> Context {
        let budget = Budget::for_stack_bytes(2 * 1024 * 1024);
        let env = crate::seed::bootstrap_nat_environment(budget).unwrap();
        Context::new(&env, budget)
    }

    fn large_closed_natural() -> Expr {
        let successor = Expr::const_(Name::from_components(["Nat", "succ"]), Vec::new());
        let mut value = Expr::const_(Name::from_components(["Nat", "zero"]), Vec::new());
        for _ in 0..4096 {
            value = Expr::app(successor.clone(), value);
        }
        value
    }

    #[test]
    fn monomorphic_declarations_do_not_rescan_large_closed_terms() {
        let mut context = context();
        let root = large_closed_natural();
        let before = context.txn.universes.clone();
        context.txn.budget.max_heartbeats = context.txn.budget.heartbeats_consumed + 32;
        context
            .generalize_declaration_universes(std::slice::from_ref(&root))
            .unwrap();
        assert_eq!(context.txn.universes, before);
        assert!(context.level_params.is_empty());
    }

    #[test]
    fn closed_fragments_are_pruned_without_skipping_later_reserved_names() {
        let mut context = context();
        let closed = large_closed_natural();
        let hole = Expr::sort(context.level().unwrap());
        let rigid = Expr::sort(Level::param(Name::from_components(["u_1"])));
        context.txn.budget.max_heartbeats = context.txn.budget.heartbeats_consumed + 64;
        context
            .generalize_declaration_universes(&[closed, hole.clone(), rigid.clone()])
            .unwrap();
        assert_eq!(context.level_params, vec![Name::from_components(["u_2"])]);
        assert_eq!(context.instantiate(&rigid).unwrap(), rigid);
        assert_eq!(
            context.instantiate(&hole).unwrap(),
            Expr::sort(Level::param(Name::from_components(["u_2"])))
        );
    }

    #[test]
    fn shared_holes_receive_one_parameter_across_all_roots() {
        let mut context = context();
        let hole = context.level().unwrap();
        let sort = Expr::sort(hole.clone());
        let successor = Expr::sort(hole.succ().unwrap());
        context
            .generalize_declaration_universes(&[sort.clone(), successor.clone(), sort.clone()])
            .unwrap();
        let name = Name::from_components(["u_1"]);
        assert_eq!(context.level_params, vec![name.clone()]);
        assert_eq!(
            context.instantiate(&sort).unwrap(),
            Expr::sort(Level::param(name.clone()))
        );
        assert_eq!(
            context.instantiate(&successor).unwrap(),
            Expr::sort(Level::param(name).succ().unwrap())
        );
    }

    #[test]
    fn solved_and_unreachable_universes_are_not_generalized() {
        let mut context = context();
        let solved = context.level().unwrap();
        let unreachable = context.level().unwrap();
        let LevelView::MVar(id) = solved.view() else {
            panic!("fresh universe")
        };
        context.txn.universes.assign(id.clone(), Level::one());
        let root = Expr::sort(solved);
        context
            .generalize_declaration_universes(std::slice::from_ref(&root))
            .unwrap();
        assert!(context.level_params.is_empty());
        assert_eq!(
            context.instantiate(&root).unwrap(),
            Expr::sort(Level::one())
        );
        let LevelView::MVar(id) = unreachable.view() else {
            panic!("fresh universe")
        };
        assert!(!context.txn.universes.is_assigned(id));
    }

    #[test]
    fn parameters_in_later_roots_cannot_be_captured() {
        let mut context = context();
        let root = Expr::sort(context.level().unwrap());
        let rigid = Expr::sort(Level::param(Name::from_components(["u_1"])));
        context
            .generalize_declaration_universes(&[root.clone(), rigid.clone()])
            .unwrap();
        assert_eq!(context.level_params, vec![Name::from_components(["u_2"])]);
        assert_eq!(context.instantiate(&rigid).unwrap(), rigid);
        assert_eq!(
            context.instantiate(&root).unwrap(),
            Expr::sort(Level::param(Name::from_components(["u_2"])))
        );
    }

    #[test]
    fn a_body_reserves_names_but_its_own_holes_are_errors() {
        let mut context = context();
        let shared = Expr::sort(context.level().unwrap());
        let rigid = Expr::sort(Level::param(Name::from_components(["u_1"])));
        // A hole the header shares is the header's, wherever else it occurs.
        context
            .generalize_header_universes(
                std::slice::from_ref(&shared),
                &[Expr::app(rigid, shared.clone())],
            )
            .unwrap();
        let name = Name::from_components(["u_2"]);
        assert_eq!(context.level_params, vec![name.clone()]);
        assert_eq!(
            context.instantiate(&shared).unwrap(),
            Expr::sort(Level::param(name))
        );
        let body = Expr::sort(context.level().unwrap());
        assert!(matches!(
            context.generalize_header_universes(&[nat_const()], &[body]),
            Err(NatDefinitionElabError::Inference(
                SourceInferenceError::UnresolvedUniverses
            ))
        ));
        assert_eq!(context.level_params.len(), 1);
    }

    #[test]
    fn expression_holes_are_not_disguised_as_polymorphism() {
        let mut context = context();
        let hole = context.hole(nat_const()).unwrap();
        assert!(matches!(
            context.generalize_declaration_universes(&[hole]),
            Err(NatDefinitionElabError::Inference(
                SourceInferenceError::UnresolvedHoles { count: 1 }
            ))
        ));
        assert!(context.level_params.is_empty());
    }

    #[test]
    fn exhausted_work_budget_does_not_publish_partial_generalization() {
        let mut context = context();
        let root = Expr::sort(context.level().unwrap());
        let before = context.txn.universes.clone();
        context.txn.budget.max_heartbeats = context.txn.budget.heartbeats_consumed + 1;
        assert!(matches!(
            context.generalize_declaration_universes(&[root]),
            Err(NatDefinitionElabError::Inference(
                SourceInferenceError::ResourceLimit
            ))
        ));
        assert_eq!(context.txn.universes, before);
        assert!(context.level_params.is_empty());
    }
}
