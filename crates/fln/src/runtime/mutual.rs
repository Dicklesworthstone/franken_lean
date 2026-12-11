//! Native elimination of admitted ground mutual families. Family-local tags
//! remain separate layouts; a branch projects only its selected constructor.
use super::*;
use fln_core::{expr::FVarId, level::Level};
use fln_env::constants::RecursorVal;
mod fold;
mod nested;

pub(super) struct Fold {
    pub group: u32,
    pub selected: usize,
    pub members: Vec<Member>,
    pub arguments: Vec<Expr>,
}

pub(super) struct Member {
    pub name: Name,
    pub self_type: Expr,
    pub domains: Vec<Expr>,
    pub parameters: Vec<ValueType>,
    pub case: variants::Case,
}

pub(super) struct Group {
    // A native auxiliary has no constructor-object layout. An ordinary
    // case needs the selected layout; a fold needs every member's layout.
    shapes: Vec<Option<records::Shape>>,
    families: Vec<Expr>,
    // Logical static parameters retained for reconstructing child indices.
    constructor_families: Option<Vec<Expr>>,
    // A shared physical layout may serve several distinct logical motives.
    shared_layouts: std::collections::HashMap<Expr, std::collections::HashMap<Expr, usize>>,
    selected: usize,
    indices: Vec<Vec<Expr>>,
    minor_offset: usize,
    arity: usize,
}

impl Preparation<'_> {
    fn mutual_group(
        &mut self,
        rec: &RecursorVal,
        levels: &[Level],
        args: &[Expr],
    ) -> Result<Option<Group>, IngressError> {
        if rec.num_motives as usize > rec.all.len() {
            return self.nested_group(rec, levels, args);
        }
        if rec.is_unsafe
            || rec.all.len() < 2
            || rec.num_motives as usize != rec.all.len()
            || levels.len() != rec.base.level_params.len()
            || args.len() < rec.num_params as usize
        {
            return Ok(None);
        }
        let Some(rule) = rec.rules.first() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Ctor(ctor)) = self.environment.find(&rule.ctor) else {
            return Ok(None);
        };
        let Some(ConstantInfo::Induct(family)) = self.environment.find(&ctor.induct) else {
            return Ok(None);
        };
        if family.all != rec.all
            || family.num_params != rec.num_params
            || family.num_indices != rec.num_indices
        {
            return Ok(None);
        }
        let Some(selected) = rec.all.iter().position(|name| name == &ctor.induct) else {
            return Ok(None);
        };
        let mut family_levels = Vec::new();
        for parameter in &family.base.level_params {
            self.tick()?;
            let Some(index) = rec
                .base
                .level_params
                .iter()
                .position(|name| name == parameter)
            else {
                return Ok(None);
            };
            reserve(&mut family_levels, self.limits.max_context_depth)?;
            family_levels.push(levels[index].clone());
        }
        // Mutual members share one parameter telescope. Value-parameter
        // arguments are erased like type arguments and never evaluated.
        let source =
            self.runtime_family(family, &family_levels, &args[..rec.num_params as usize])?;
        let (_, parameters) = self.spine(&source)?;
        if self.value_type(&source)? != Some(ValueType::Constructor) {
            return Ok(None);
        }
        let Some(shapes) = self.record_group(&source)? else {
            return Ok(None);
        };
        // Each sibling has its own index telescope. Sharing a mutual block
        // does not imply equal index arities or equal scalar domains.
        let mut indices = Vec::new();
        for member in &rec.all {
            self.tick()?;
            let Some(ConstantInfo::Induct(info)) = self.environment.find(member) else {
                return Ok(None);
            };
            let Some(domains) = self.index_domains(info, &family_levels, &parameters)? else {
                return Ok(None);
            };
            reserve(&mut indices, self.limits.max_context_depth)?;
            indices.push(domains);
        }
        let mut total = 0usize;
        let mut minor_offset = 0;
        for (index, shape) in shapes.iter().enumerate() {
            self.tick()?;
            if index == selected {
                minor_offset = total;
            }
            total = total
                .checked_add(shape.constructors.len())
                .ok_or_else(|| unsupported("mutual constructor count"))?;
        }
        let shape = &shapes[selected];
        if rec.num_minors as usize != total
            || rec.rules.len() != shape.constructors.len()
            || rec
                .rules
                .iter()
                .zip(&shape.constructors)
                .any(|(rule, ctor)| {
                    rule.ctor != ctor.original || rule.nfields as usize != ctor.fields.len()
                })
        {
            return Ok(None);
        }
        let arity = (rec.num_params as usize)
            .checked_add(shapes.len())
            .and_then(|n| n.checked_add(total))
            .and_then(|n| n.checked_add(rec.num_indices as usize))
            .and_then(|n| n.checked_add(1))
            .ok_or_else(|| unsupported("mutual recursor arity"))?;
        Ok(Some(Group {
            families: shapes.iter().map(|shape| shape.source.clone()).collect(),
            constructor_families: None,
            shared_layouts: Default::default(),
            shapes: shapes.into_iter().map(Some).collect(),
            selected,
            indices,
            minor_offset,
            arity,
        }))
    }

    /// An index-dependent boxed return needs an adapter for the selected peer.
    /// Mutual peers currently share only their checked concrete interfaces.
    fn mutual_indexed_motive(
        &mut self,
        syntax: &Expr,
        indices: &[Expr],
        family: &Expr,
    ) -> Result<Option<Expr>, IngressError> {
        let motive = self.indexed_motive(syntax, indices, family)?;
        if let (Some(motive), Some(boxed)) = (&motive, self.value_types.boxed.clone())
            && indices
                .iter()
                .any(|index| matches!(index.node(), ExprNode::Sort { .. }))
        {
            let mut result = motive;
            while let ExprNode::ForallE { body, .. } = result.node() {
                self.tick()?;
                result = body;
            }
            if result == &boxed {
                return Ok(None);
            }
        }
        Ok(motive)
    }

    /// An ordinary match does not consume any induction hypothesis. Open the
    /// actual selected minors with private markers to establish that fact,
    /// rather than evaluating sibling recursors or inventing dummy values.
    pub(super) fn mutual_case(
        &mut self,
        name: &Name,
        levels: &[Level],
        args: &[Expr],
    ) -> Result<Option<variants::Case>, IngressError> {
        let Some(ConstantInfo::Rec(rec)) = self.environment.find(name) else {
            return Ok(None);
        };
        let Some(group) = self.mutual_group(rec, levels, args)? else {
            return Ok(None);
        };
        if args.len() != group.arity {
            return Ok(None);
        }
        self.mutual_case_with_group(rec, &group, args)
    }

    // Layout discovery and branch synthesis each use bounded heap worklists.
    // Keep their fixed host-stack frames separate as well: constructor proof
    // erasure must finish before reserving the branch-building frame.
    #[inline(never)]
    fn mutual_case_with_group(
        &mut self,
        rec: &RecursorVal,
        group: &Group,
        args: &[Expr],
    ) -> Result<Option<variants::Case>, IngressError> {
        let Some(shape) = &group.shapes[group.selected] else {
            return Ok(None);
        };
        let Some(motive) = self.mutual_indexed_motive(
            &args[rec.num_params as usize + group.selected],
            &group.indices[group.selected],
            &shape.source,
        )?
        else {
            return Ok(None);
        };
        let result = self
            .value_type(&motive)?
            .ok_or_else(|| unsupported("dependent mutual match result"))?;
        let id = self.next_variant;
        self.next_variant = id
            .checked_add(1)
            .ok_or_else(|| unsupported("mutual case identity"))?;
        let case_name = Name::num(super::name("_fln_runtime_mutual_case"), id);
        if self.environment.contains(&case_name) {
            return Err(unsupported("runtime mutual case name collision"));
        }
        let major = Expr::bvar(0).map_err(|_| unsupported("mutual major scope"))?;
        // Only the synthetic IH probes of unindexed nested cases expose
        // literal aliases. Real fields, indices and fold arguments retain
        // their prepared stages and once-only computations.
        let application = if rec.num_motives as usize > rec.all.len()
            && group.indices.iter().all(Vec::is_empty)
        {
            nat::MinorApplication::UnindexedCase
        } else {
            nat::MinorApplication::Strict
        };
        let mut branches = Vec::new();
        let mut constructors = Vec::new();
        for (index, ctor) in shape.constructors.iter().enumerate() {
            self.tick()?;
            let minor = rec.num_params as usize + group.shapes.len() + group.minor_offset + index;
            let mut body = self.lift(&args[minor], 1)?;
            let mut hypotheses = Vec::new();
            for (field, type_) in ctor.fields.iter().enumerate() {
                self.tick()?;
                body = self.constructor_minor_apply(
                    body,
                    ctor,
                    field,
                    Expr::proj(
                        shape.projection(ctor),
                        ctor.physical_field(field),
                        major.clone(),
                    ),
                )?;
                if self.recursive_field(type_, &group.families)?.is_some() {
                    reserve(&mut hypotheses, self.limits.max_context_depth)?;
                    hypotheses.push(FVarId(Name::num(case_name.clone(), field as u64)));
                }
            }
            for marker in hypotheses {
                self.tick()?;
                body = self.minor_apply(body, Expr::fvar(marker), application)?;
            }
            // A retained marker means this is a fold, not a plain case split.
            // It must use the recursive lowering, never a made-up IH value.
            if body.has_fvar() {
                return Ok(None);
            }
            let body = self.typed_callable_result(body, motive.clone(), result)?;
            reserve(&mut branches, self.limits.max_lambda_bindings)?;
            branches.push(Expr::lam(
                Name::num(case_name.clone(), index as u64),
                shape.source.clone(),
                body,
                BinderInfo::Default,
            ));
            reserve(&mut constructors, self.limits.fir.max_constructors)?;
            constructors.push(ctor.name.clone());
        }
        reserve(&mut self.variant_cases, self.limits.fir.max_functions)?;
        self.variant_cases.push(ConstructorCaseBinding {
            name: case_name.clone(),
            constructors,
            result,
        });
        // Evaluate each value index once and in order. A Type index has only
        // an inert slot, with the same layout as the corresponding fold peer.
        let indices = &group.indices[group.selected];
        let count =
            u32::try_from(indices.len()).map_err(|_| unsupported("mutual case index depth"))?;
        let mut major = self.lift(&args[group.arity - 1], count)?;
        for (index, domain) in indices.iter().enumerate().rev() {
            self.tick()?;
            let depth = u32::try_from(index).map_err(|_| unsupported("mutual case index depth"))?;
            let arg = &args[group.arity - 1 - indices.len() + index];
            major = Expr::let_e(
                Name::anonymous(),
                self.lift(&indexed::runtime_index_domain(domain), depth)?,
                self.lift(&indexed::runtime_index_argument(domain, arg), depth)?,
                major,
                false,
            );
        }
        Ok(Some(variants::Case {
            name: case_name,
            major,
            branches,
            result,
            boxed_result: false,
        }))
    }
}

#[cfg(test)]
mod tests;
