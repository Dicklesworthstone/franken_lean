//! The pin's `reduceMatcher?` (vendored `Lean/Meta/WHNF.lean:498-562`): a matcher applied to
//! its alternatives reduces to the alternative its discriminants select, or stays as it is.
//! `whnfCore` tries it at every transparency, so a `match` on a constructor reduces even where
//! no definition unfolds, and a stuck `match` is never unfolded into its case tree.
//!
//! The matcher's body is instantiated at its arguments with a fresh local for each
//! alternative (`forallBoundedTelescope … numAlts`) and reduced with `whnfMatcher`: below
//! default transparency that also unfolds what `canUnfoldAtMatcher` names, and folds `Nat`
//! operations on literals (`reduceNat?`), to expose constructors in discriminants. The result
//! reached an alternative when its head is one of those locals. The matchers declared here
//! split constructors only, so the pin's `unfoldNestedDIte` has nothing to unfold.
use super::*;
use crate::source::matcher::journal::Row;

pub(super) enum MatcherHeadStep {
    Reduced(Expr),
    Stuck,
    NotHandled,
}

/// `canUnfoldAtMatcher`'s additions to the ambient transparency (WHNF.lean:498-519).
pub(crate) fn can_unfold_at_matcher(name: &Name) -> bool {
    matches!(
        name.to_display_string().as_str(),
        "OfNat.ofNat"
            | "NatCast.natCast"
            | "Zero.zero"
            | "One.one"
            | "decEq"
            | "Nat.decEq"
            | "Char.ofNat"
            | "Char.ofNatAux"
            | "String.decEq"
            | "List.hasDecEq"
            | "Fin.ofNat"
            | "UInt8.ofNat"
            | "UInt8.decEq"
            | "UInt16.ofNat"
            | "UInt16.decEq"
            | "UInt32.ofNat"
            | "UInt32.decEq"
            | "UInt64.ofNat"
            | "UInt64.decEq"
            | "HMod.hMod"
            | "Mod.mod"
    )
}

impl Context {
    /// While a matcher's discriminants are reduced, `reduceNat?` (WHNF.lean): a `Nat`
    /// operation on literals is its value. `args` are in order.
    pub(super) fn matcher_nat_literal(
        &mut self,
        name: &Name,
        args: &[Expr],
        zeta_delta: bool,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        if !self.matcher_unfold || args.len() != 2 {
            return Ok(None);
        }
        let operation = name.to_display_string();
        if !matches!(
            operation.as_str(),
            "Nat.beq" | "Nat.ble" | "Nat.add" | "Nat.sub" | "Nat.mul" | "Nat.div" | "Nat.mod"
        ) {
            return Ok(None);
        }
        let mut values = Vec::new();
        for arg in args {
            let reduced =
                self.reduce_source_head(arg, UnificationTransparency::Instances, zeta_delta)?;
            let ExprNode::Lit {
                literal: Literal::Nat(value),
            } = reduced.node()
            else {
                return Ok(None);
            };
            let Some(value) = value.to_u64() else {
                return Ok(None);
            };
            values.push(value);
        }
        let (a, b) = (values[0], values[1]);
        let number = |value: Option<u64>| {
            value.map(|value| Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(value))))
        };
        let boolean = |value: bool| {
            Some(Expr::const_(
                Name::from_components(["Bool", if value { "true" } else { "false" }]),
                Vec::new(),
            ))
        };
        Ok(match operation.as_str() {
            "Nat.beq" => boolean(a == b),
            "Nat.ble" => boolean(a <= b),
            "Nat.add" => number(a.checked_add(b)),
            "Nat.sub" => number(Some(a.saturating_sub(b))),
            "Nat.mul" => number(a.checked_mul(b)),
            "Nat.div" => number(Some(a.checked_div(b).unwrap_or(0))),
            "Nat.mod" => number(Some(if b == 0 { a } else { a % b })),
            _ => None,
        })
    }

    /// Whether a definition the ambient transparency keeps folded unfolds while a matcher's
    /// discriminants are reduced.
    pub(super) fn unfolds_at_matcher(&self, name: &Name) -> bool {
        self.matcher_unfold && can_unfold_at_matcher(name)
    }

    /// Outlined dispatch for `reduce_source_head_with_demand` so the main reduction loop's
    /// debug stack frame does not grow with matcher-only temporaries.
    #[inline(never)]
    pub(super) fn try_reduce_matcher_const(
        &mut self,
        definition: &DefinitionVal,
        levels: &[Level],
        reversed_args: &[Expr],
        iota: bool,
        demand_transparency: UnificationTransparency,
        zeta_delta: bool,
    ) -> Result<MatcherHeadStep, NatDefinitionElabError> {
        let name = &definition.base.name;
        if crate::source::matcher::journal::matcher_shaped(name)
            && let Some(row) = crate::source::matcher::journal::find(&self.txn.env, name)?
            && reversed_args.len() >= row.arity()
        {
            if !iota {
                return Ok(MatcherHeadStep::Stuck);
            }
            let ordered: Vec<Expr> = reversed_args.iter().rev().cloned().collect();
            return Ok(
                match self.reduce_matcher(
                    definition,
                    levels,
                    &ordered,
                    &row,
                    demand_transparency,
                    zeta_delta,
                )? {
                    Some(reduced) => MatcherHeadStep::Reduced(reduced),
                    None => MatcherHeadStep::Stuck,
                },
            );
        }
        if self.matcher_unfold {
            let ordered: Vec<Expr> = reversed_args.iter().rev().cloned().collect();
            if let Some(value) = self.matcher_nat_literal(name, &ordered, zeta_delta)? {
                return Ok(MatcherHeadStep::Reduced(value));
            }
        }
        Ok(MatcherHeadStep::NotHandled)
    }

    /// `matcher` (with `row`) applied to `args`, in order: the selected alternative applied
    /// to its fields and the arguments after the alternatives, or `None` when the match is
    /// stuck.
    pub(super) fn reduce_matcher(
        &mut self,
        matcher: &DefinitionVal,
        levels: &[Level],
        args: &[Expr],
        row: &Row,
        transparency: UnificationTransparency,
        zeta_delta: bool,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let prefix = row.prefix();
        let arity = row.arity();
        if args.len() < arity || matcher.base.level_params.len() != levels.len() {
            return Ok(None);
        }
        let mut application =
            self.instantiate_params(&matcher.value, &matcher.base.level_params, levels)?;
        // `WHNF.lean:522-523`: eagerly unfold nested `dite` constants inside matcher bodies
        // when running below default transparency so literal-test matchers still reduce.
        if matches!(
            transparency,
            UnificationTransparency::None
                | UnificationTransparency::Abbreviations
                | UnificationTransparency::Instances
                | UnificationTransparency::Implicit
        ) {
            application = self.unfold_nested_dite(&application)?;
        }
        let mut type_ =
            self.instantiate_params(&matcher.base.type_, &matcher.base.level_params, levels)?;
        for arg in &args[..prefix] {
            let ExprNode::ForallE { body, .. } = type_.node() else {
                return Ok(None);
            };
            type_ = self.substitute(body, arg)?;
            application = match application.node() {
                ExprNode::Lam { body, .. } => self.substitute(body, arg)?,
                _ => Expr::app(application, arg.clone()),
            };
        }
        let checkpoint = self.txn.lctx.len();
        let mut alternatives = Vec::new();
        let reduced = (|| -> Result<Option<Expr>, NatDefinitionElabError> {
            for _ in prefix..arity {
                let ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    ..
                } = type_.node()
                else {
                    return Ok(None);
                };
                let (binder_name, binder_type, body) =
                    (binder_name.clone(), binder_type.clone(), body.clone());
                let id = FVarId(self.fresh_name()?);
                self.txn
                    .lctx
                    .add_param(id.clone(), binder_name, binder_type, BinderInfo::Default);
                let local = Expr::fvar(id.clone());
                type_ = self.substitute(&body, &local)?;
                application = match application.node() {
                    ExprNode::Lam { body, .. } => self.substitute(body, &local)?,
                    _ => Expr::app(application, local),
                };
                alternatives.push(id);
            }
            // `whnfMatcher`: below default transparency, `canUnfoldAtMatcher` as well.
            let inner = match transparency {
                UnificationTransparency::None
                | UnificationTransparency::Abbreviations
                | UnificationTransparency::Instances => UnificationTransparency::Instances,
                other => other,
            };
            let widened = !matches!(
                transparency,
                UnificationTransparency::Default | UnificationTransparency::SafeDefinitions
            );
            let widened = widened || self.matcher_unfold;
            let saved = std::mem::replace(&mut self.matcher_unfold, widened);
            let reduced = self.reduce_source_head(&application, inner, zeta_delta);
            self.matcher_unfold = saved;
            reduced.map(Some)
        })();
        self.txn.lctx.truncate(checkpoint);
        let Some(reduced) = reduced? else {
            return Ok(None);
        };
        let (head, fields) = {
            let mut fields = Vec::new();
            let mut head = &reduced;
            while let ExprNode::App { f, a } = head.node() {
                fields.push(a.clone());
                head = f;
            }
            fields.reverse();
            (head.clone(), fields)
        };
        let ExprNode::FVar { id } = head.node() else {
            return Ok(None);
        };
        let Some(selected) = alternatives
            .iter()
            .position(|alternative| alternative == id)
        else {
            return Ok(None);
        };
        if fields.iter().any(|field| {
            alternatives.iter().any(|alternative| {
                crate::source::equation_theorems::capture::mentions(field, alternative)
            })
        }) {
            return Ok(None);
        }
        // `WHNF.lean:556`: beta-reduce the selected alternative's own pattern fields directly,
        // and leave over-applied trailing arguments as applications for the outer loop (honoring
        // `beta := false`).
        let mut result = args[prefix + selected].clone();
        for field in fields {
            result = match result.node() {
                ExprNode::Lam { body, .. } => self.substitute(body, &field)?,
                _ => Expr::app(result, field),
            };
        }
        for extra in &args[arity..] {
            result = Expr::app(result, extra.clone());
        }
        Ok(Some(result))
    }

    /// `unfoldNestedDIte` (vendored `Lean/Meta/WHNF.lean:483-493`): replace every `dite`
    /// constant in a matcher body with its instantiated definition value.
    fn unfold_nested_dite(&mut self, expr: &Expr) -> Result<Expr, NatDefinitionElabError> {
        let dite_name = Name::from_components(["dite"]);
        let Some(ConstantInfo::Defn(dite_defn)) = self.txn.env.find(&dite_name).cloned() else {
            return Ok(expr.clone());
        };
        let mut has_dite = false;
        let mut scan = vec![expr];
        while let Some(node) = scan.pop() {
            match node.node() {
                ExprNode::Const { name, .. } if name == &dite_name => {
                    has_dite = true;
                    break;
                }
                ExprNode::App { f, a } => scan.extend([f, a]),
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => scan.extend([binder_type, body]),
                ExprNode::LetE {
                    type_, value, body, ..
                } => scan.extend([type_, value, body]),
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => scan.push(expr),
                _ => {}
            }
        }
        if !has_dite {
            return Ok(expr.clone());
        }
        self.replace_dite_consts(expr, &dite_defn)
    }

    fn replace_dite_consts(
        &mut self,
        expr: &Expr,
        dite_defn: &DefinitionVal,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.tick()?;
        match expr.node() {
            ExprNode::Const { name, levels }
                if name == &dite_defn.base.name
                    && levels.len() == dite_defn.base.level_params.len() =>
            {
                self.instantiate_params(&dite_defn.value, &dite_defn.base.level_params, levels)
            }
            ExprNode::App { f, a } => {
                let f2 = self.replace_dite_consts(f, dite_defn)?;
                let a2 = self.replace_dite_consts(a, dite_defn)?;
                if f2.allocation_identity() == f.allocation_identity()
                    && a2.allocation_identity() == a.allocation_identity()
                {
                    Ok(expr.clone())
                } else {
                    Ok(Expr::app(f2, a2))
                }
            }
            ExprNode::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let t2 = self.replace_dite_consts(binder_type, dite_defn)?;
                let b2 = self.replace_dite_consts(body, dite_defn)?;
                if t2.allocation_identity() == binder_type.allocation_identity()
                    && b2.allocation_identity() == body.allocation_identity()
                {
                    Ok(expr.clone())
                } else {
                    Ok(Expr::lam(binder_name.clone(), t2, b2, *binder_info))
                }
            }
            ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let t2 = self.replace_dite_consts(binder_type, dite_defn)?;
                let b2 = self.replace_dite_consts(body, dite_defn)?;
                if t2.allocation_identity() == binder_type.allocation_identity()
                    && b2.allocation_identity() == body.allocation_identity()
                {
                    Ok(expr.clone())
                } else {
                    Ok(Expr::forall_e(binder_name.clone(), t2, b2, *binder_info))
                }
            }
            ExprNode::LetE {
                decl_name,
                type_,
                value,
                body,
                non_dep,
            } => {
                let t2 = self.replace_dite_consts(type_, dite_defn)?;
                let v2 = self.replace_dite_consts(value, dite_defn)?;
                let b2 = self.replace_dite_consts(body, dite_defn)?;
                if t2.allocation_identity() == type_.allocation_identity()
                    && v2.allocation_identity() == value.allocation_identity()
                    && b2.allocation_identity() == body.allocation_identity()
                {
                    Ok(expr.clone())
                } else {
                    Ok(Expr::let_e(decl_name.clone(), t2, v2, b2, *non_dep))
                }
            }
            ExprNode::MData { data, expr: inner } => {
                let i2 = self.replace_dite_consts(inner, dite_defn)?;
                if i2.allocation_identity() == inner.allocation_identity() {
                    Ok(expr.clone())
                } else {
                    Ok(Expr::mdata(data.clone(), i2))
                }
            }
            ExprNode::Proj {
                struct_name,
                idx,
                expr: inner,
            } => {
                let i2 = self.replace_dite_consts(inner, dite_defn)?;
                if i2.allocation_identity() == inner.allocation_identity() {
                    Ok(expr.clone())
                } else {
                    Ok(Expr::proj(struct_name.clone(), *idx, i2))
                }
            }
            _ => Ok(expr.clone()),
        }
    }
}
