//! Guarded reductions for nullary singleton recursors.
//!
//! Singleton-Prop elimination requires the recursor's K flag and matching indices.
//! A nonrecursive, index-free, zero-field data family can also eta-expand a
//! typed local major to its sole constructor (the pin's `to_cnstr_when_structure`).
//! Reconstruct the actual major domain from its telescope and
//! compare it with the instantiated constructor result using the caller's
//! reduction policy. This is a sufficient conversion rule, never an
//! index-unification or proof-synthesis heuristic.
//! Like beta/iota, it is a reduction aid, not an input typing judgment.
use super::*;

/// An admitted rule guarded by assignment-free type conversion. Nested
/// constructor iota shares the same heap comparison as nullary K reduction.
pub(super) struct Candidate {
    pub(super) pending: Vec<(Expr, Expr)>,
    pub(super) result: Expr,
}

pub(super) struct Comparison {
    pub(super) candidate: Candidate,
    pub(super) blocked_head: Expr,
    pub(super) arguments: Vec<Expr>,
    pub(super) major: usize,
}

impl Engine<'_> {
    pub(super) fn nullary_candidate(
        &mut self,
        rec_head: &Expr,
        recursor: &RecursorVal,
        arguments: &[Expr],
        locals: &LocalContext,
    ) -> Result<Option<Candidate>, UnificationError> {
        self.meter.node()?;
        if recursor.is_unsafe
            || recursor.all.len() != 1
            || recursor.num_motives != 1
            || recursor.num_minors != 1
            || recursor.rules.len() != 1
            || recursor.rules[0].nfields != 0
            || (!recursor.k && recursor.num_indices != 0)
        {
            return Ok(None);
        }
        let rec_head = self.instantiate(rec_head)?;
        let ExprNode::Const { levels, .. } = rec_head.node() else {
            return Ok(None);
        };
        if levels.len() != recursor.base.level_params.len() {
            return Ok(None);
        }
        let (prefix, major) = recursor_positions(recursor)?;
        if major >= arguments.len() {
            return Ok(None);
        }
        let rule = &recursor.rules[0];
        let Some(ConstantInfo::Induct(family)) = self.work.env.find(&recursor.all[0]) else {
            return Ok(None);
        };
        let Some(ConstantInfo::Ctor(ctor)) = self.work.env.find(&rule.ctor) else {
            return Ok(None);
        };
        if family.is_unsafe
            || family.num_nested != 0
            || family.all != recursor.all
            || family.num_indices != recursor.num_indices
            || family.num_params != recursor.num_params
            || family.ctors.len() != 1
            || family.ctors[0] != rule.ctor
            || ctor.is_unsafe
            || ctor.induct != family.base.name
            || ctor.num_params != family.num_params
            || ctor.num_fields != 0
            || ctor.base.level_params != family.base.level_params
        {
            return Ok(None);
        }
        let mut result_sort = &family.base.type_;
        while let ExprNode::ForallE { body, .. } = result_sort.node() {
            self.meter.node()?;
            result_sort = body;
        }
        for _ in &family.base.level_params {
            self.meter.node()?;
        }
        let family_parameters = family.base.level_params.clone();
        let constructor_type = ctor.base.type_.clone();
        let family_levels = if recursor.base.level_params == family_parameters {
            levels.as_slice()
        } else if recursor.base.level_params.len() == family_parameters.len() + 1
            && recursor.base.level_params[1..] == family_parameters
        {
            &levels[1..]
        } else {
            return Ok(None);
        };
        let local_guard = if recursor.k {
            if !matches!(result_sort.node(), ExprNode::Sort { level } if level.is_zero()) {
                return Ok(None);
            }
            None
        } else {
            if family.is_rec
                || family.is_reflexive
                || family.base.name != recursor.all[0]
                || ctor.base.name != rule.ctor
                || ctor.cidx != 0
            {
                return Ok(None);
            }
            let ExprNode::FVar { id } = arguments[arguments.len() - major - 1].node() else {
                return Ok(None);
            };
            let Some(local) = locals.find(id) else {
                return Ok(None);
            };
            // Classify the *instantiated* sort: PUnit.{1} is data while
            // PUnit.{0} is a proposition, and an unsolved level decides neither.
            let sort = crate::universe::parameters::instantiate(
                || self.meter.node(),
                || UnificationError::ExpressionScope,
                result_sort,
                &family_parameters,
                family_levels,
            )?;
            if !matches!(sort.node(), ExprNode::Sort { level } if level.is_never_zero()) {
                return Ok(None);
            }
            let mut expected = Expr::const_(family.base.name.clone(), family_levels.to_vec());
            for parameter in arguments.iter().rev().take(count(recursor.num_params)?) {
                self.meter.node()?;
                expected = Expr::app(expected, parameter.clone());
            }
            Some((expected, local.type_.clone()))
        };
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
        let major_domain = self.instantiate(binder_type)?;
        self.scan(&constructor_type)?;
        let mut constructor_result = crate::universe::parameters::instantiate(
            || self.meter.node(),
            || UnificationError::ExpressionScope,
            &constructor_type,
            &family_parameters,
            family_levels,
        )?;
        for parameter in arguments.iter().rev().take(count(recursor.num_params)?) {
            self.meter.node()?;
            let ExprNode::ForallE { body, .. } = constructor_result.node() else {
                return Ok(None);
            };
            constructor_result = self.substitute(body, parameter)?;
        }
        let constructor_result = self.instantiate(&constructor_result)?;
        // Index conversion resumes on the enclosing reduction machine's heap
        // stack. Neither recursive whnf calls nor speculative hole assignments
        // are needed. A failed comparison restores the blocked eliminator.
        self.scan(&rule.rhs)?;
        let mut result = crate::universe::parameters::instantiate(
            || self.meter.node(),
            || UnificationError::ExpressionScope,
            &rule.rhs,
            &recursor.base.level_params,
            levels,
        )?;
        for argument in arguments.iter().rev().take(prefix) {
            self.meter.node()?;
            result = Expr::app(result, argument.clone());
        }
        let mut pending = vec![(major_domain, constructor_result.clone())];
        if let Some((expected, local_type)) = local_guard {
            // Compare at the caller's transparency without assigning holes.
            // Both the rule's constructor and the local must have this exact
            // family (including its parameters and universe instantiation).
            pending.push((constructor_result, expected.clone()));
            pending.push((expected, self.instantiate(&local_type)?));
        }
        Ok(Some(Candidate { pending, result }))
    }
}
