//! The pin's reserved declaration names (v4.32.0). A source declaration may not take a name one
//! of the pin's `registerReservedNamePredicate` predicates claims (`checkNotAlreadyDeclared`,
//! Lean/Elab/DeclModifiers.lean:29-55, which asks for both the user-facing and the private form),
//! and a definition may not be declared once one of its equation names is taken
//! (`ensureEqnReservedNamesAvailable`, Lean/Meta/Eqns.lean:89-92).
//!
//! Ported, each a pure function of the environment and the name:
//! - `eq_<n>`, `eq_def`, `eq_unfold` of a safe definition (Meta/Eqns.lean:57-83, 97-104);
//! - `fun_cases`, `fun_cases_unfolding` of a safe definition, `induct`, `induct_unfolding` of
//!   a structurally or well-founded recursive one (standalone or mutual), and `mutual_induct`,
//!   `mutual_induct_unfolding` of the first member of a mutual recursive block
//!   (Meta/Tactic/FunInd.lean:1500-1534);
//! - `splitter` and `congr_eq_<n>` of a declared matcher (`Meta/Match/MatchEqs.lean:334-355`,
//!   `Meta/Match/Basic.lean:310-317`);
//! - `hinj` of a constructor or an inductive family's `ctorIdx` (Meta/Injective.lean:288-291,
//!   Meta/CtorIdxHInj.lean:58-61);
//! - `hcongr_<n>` and `congr_simp` of any constant (Meta/CongrTheorems.lean:395-406);
//! - the three enum conversion suffixes (Meta/Tactic/BVDecide/Normalize/Enums.lean).
//!
//! Not yet ported: the predicates keyed on constants FrankenLean does not declare: BVDecide
//! match-to-conditional lemmas, method specs (`Meta/MethodSpecs.lean:221`), sparse `casesOn`
//! (`Meta/Constructions/SparseCasesOnEq.lean:92`) and partial fixpoints
//! (`Elab/PreDefinition/PartialFixpoint/Induction.lean:306`).
use fln_core::expr::{Expr, ExprNode};
use fln_core::name::{LeafView, Name};
use fln_env::constants::{ConstantInfo, DefinitionSafety};
use fln_env::environment::Environment;

/// `String.isNat` (Init/Data/String/Slice.lean:976-989): ASCII digits, with an `_` only
/// between two digits.
fn is_nat(text: &str) -> bool {
    let mut last_was_digit = false;
    for character in text.chars() {
        if character == '_' {
            if !last_was_digit {
                return false;
            }
            last_was_digit = false;
        } else if character.is_ascii_digit() {
            last_was_digit = true;
        } else {
            return false;
        }
    }
    last_was_digit
}

fn indexed(suffix: &str, prefix: &str) -> bool {
    suffix.strip_prefix(prefix).is_some_and(is_nat)
}

fn safe_definition(env: &Environment, name: &Name) -> bool {
    matches!(
        env.find(name),
        Some(ConstantInfo::Defn(definition)) if definition.safety == DefinitionSafety::Safe
    )
}

/// Standalone structural recursion leaves the obligation under the definition's
/// lambdas. A mutual wrapper instead points to a shared checked recursor.
pub(in crate::source) fn structurally_recursive(env: &Environment, name: &Name) -> bool {
    let Some(ConstantInfo::Defn(definition)) = env.find(name) else {
        return false;
    };
    let mut body = &definition.value;
    while let ExprNode::Lam { body: inner, .. } = body.node() {
        body = inner;
    }
    if matches!(
        body.node(),
        ExprNode::LetE { decl_name, .. }
            if super::super::recursion::structural_obligation_parameters(decl_name).is_some()
    ) {
        return true;
    }
    // A wrapper may project first the family, then the component of
    // the result. A singleton component inside a mutual block has no
    // projections and still calls the shared auxiliary.
    while let ExprNode::App { f, .. } | ExprNode::Proj { expr: f, .. } = body.node() {
        body = f;
    }
    let ExprNode::Const { name: head, .. } = body.node() else {
        return false;
    };
    if !matches!(head.leaf_view(), LeafView::Str("_mutual"))
        || definition.safety != DefinitionSafety::Safe
        || definition.all.first() != Some(&head.parent())
        || !definition.all.contains(name)
    {
        return false;
    }
    // Structural compilation closes the original bodies as anonymous
    // let obligations. Well-founded groups use a fixpoint instead.
    matches!(env.find(head), Some(ConstantInfo::Defn(aux))
        if aux.safety == DefinitionSafety::Safe
            && matches!(aux.value.node(), ExprNode::LetE { decl_name, .. } if decl_name.is_anonymous()))
}

/// The constant at the head of a definition's value under leading lambdas, if any.
fn body_head_const(mut expr: &Expr) -> Option<&Name> {
    while let ExprNode::Lam { body: inner, .. } = expr.node() {
        expr = inner;
    }
    app_head_const(expr)
}

fn app_head_const(mut expr: &Expr) -> Option<&Name> {
    while let ExprNode::App { f, .. } = expr.node() {
        expr = f;
    }
    match expr.node() {
        ExprNode::Const { name, .. } => Some(name),
        _ => None,
    }
}

fn is_well_founded_fix_head(name: &Name) -> bool {
    *name == Name::from_components(["WellFounded", "fix"])
        || *name == Name::from_components(["WellFounded", "Nat", "fix"])
}

fn has_partial_unsafe_rec(env: &Environment, name: &Name) -> bool {
    matches!(
        env.find(&Name::str(name.clone(), "_unsafe_rec")),
        Some(ConstantInfo::Defn(definition)) if definition.safety == DefinitionSafety::Partial
    )
}

/// Standalone well-founded recursion lowers to `WellFounded.fix` or `WellFounded.Nat.fix` under
/// leading lambdas and admits a `partial` `<name>._unsafe_rec` executable companion
/// (`recursion/well_founded.rs`). Requiring the companion distinguishes elaborated well-founded
/// definitions from manual `WellFounded.fix` definitions, for which the pin does not reserve
/// `induct`.
fn well_founded_recursive(env: &Environment, name: &Name) -> bool {
    let Some(ConstantInfo::Defn(definition)) = env.find(name) else {
        return false;
    };
    definition.safety == DefinitionSafety::Safe
        && has_partial_unsafe_rec(env, name)
        && body_head_const(&definition.value).is_some_and(is_well_founded_fix_head)
}

/// The first member of a mutual recursive block (structural or well-founded) containing `name`.
/// Both mutual paths record the SCC member list in `definition.all` (`all.len() > 1`) and admit
/// a safe `<first>._mutual` definition (`partial/group/ordinary.rs`).
fn mutual_recursive_first<'a>(env: &'a Environment, name: &Name) -> Option<&'a Name> {
    let Some(ConstantInfo::Defn(definition)) = env.find(name) else {
        return None;
    };
    if definition.safety != DefinitionSafety::Safe
        || definition.all.len() <= 1
        || !definition.all.contains(name)
    {
        return None;
    }
    let first = &definition.all[0];
    safe_definition(env, &Name::str(first.clone(), "_mutual")).then_some(first)
}

/// `isReservedName` over the ported predicates. The caller asks for each form of the name, as
/// `checkNotAlreadyDeclared` does; a module's private equation names are found through the
/// private form, so exposure needs no separate case.
pub fn is_reserved(env: &Environment, name: &Name) -> bool {
    let LeafView::Str(suffix) = name.leaf_view() else {
        return false;
    };
    let parent = name.parent();
    match suffix {
        "eq_def" | "eq_unfold" => safe_definition(env, &parent),
        "fun_cases" | "fun_cases_unfolding" => safe_definition(env, &parent),
        "induct" | "induct_unfolding" => {
            safe_definition(env, &parent)
                && (structurally_recursive(env, &parent)
                    || well_founded_recursive(env, &parent)
                    || mutual_recursive_first(env, &parent).is_some())
        }
        "mutual_induct" | "mutual_induct_unfolding" => {
            safe_definition(env, &parent)
                && mutual_recursive_first(env, &parent).is_some_and(|first| first == &parent)
        }
        // Meta/Match/MatchEqs.lean:334-341 (`isMatchEqName?`: `splitter`) and 349-355
        // (`isMatchCongrEqName?`: `congr_eq_<n>`), keyed on declared matchers.
        "splitter" => is_declared_matcher(env, &parent),
        "hinj" => {
            matches!(env.find(&parent), Some(ConstantInfo::Ctor(_)))
                || (matches!(parent.leaf_view(), LeafView::Str("ctorIdx"))
                    && matches!(env.find(&parent.parent()), Some(ConstantInfo::Induct(_))))
        }
        // The pin checks the enum type when realizing the helper. Its declaration-name
        // predicate reserves these suffixes even before the parent exists.
        "enumToBitVec" | "eq_iff_enumToBitVec_eq" | "enumToBitVec_le" => true,
        "congr_simp" => env.contains(&parent),
        _ if indexed(suffix, "congr_eq_") => is_declared_matcher(env, &parent),
        _ if indexed(suffix, "eq_") => safe_definition(env, &parent),
        _ if indexed(suffix, "hcongr_") => env.contains(&parent),
        _ => false,
    }
}

/// The auxiliaries the pin declares beside every structurally recursive definition (standalone or
/// mutual) and every declared matcher: `f._f` (the `brecOn` functional), `f._sunfold` (smart
/// unfolding), `f._unsafe_rec` (the compiler's copy), and `f.match_<n>` (declared matchers
/// recorded in `FrankenLean.matcherInfo.v1`). Well-founded definitions do not declare `_f` or
/// `_sunfold` at the pin, and their `_unsafe_rec` is already admitted directly into the
/// environment. Non-Prop structural definitions admit `_sunfold` directly into the environment
/// and matchers are admitted directly before their owner; this predicate reports re-declaration
/// with the pin's "`<name>` has already been declared" diagnostic.
fn is_declared_matcher(env: &Environment, name: &Name) -> bool {
    super::super::matcher::journal::matcher_shaped(name)
        && env.contains(name)
        && matches!(super::super::matcher::journal::find(env, name), Ok(Some(_)))
}

pub(super) fn is_declared_auxiliary(env: &Environment, name: &Name) -> bool {
    if is_declared_matcher(env, name) {
        return true;
    }
    let LeafView::Str(suffix) = name.leaf_view() else {
        return false;
    };
    let parent = name.parent();
    matches!(suffix, "_f" | "_sunfold" | "_unsafe_rec")
        && safe_definition(env, &parent)
        && structurally_recursive(env, &parent)
}

impl super::SourceScope {
    /// The checked `brecOn` value for display, without the private typing
    /// obligation. In the standalone lowering the functional `owner._f`
    /// follows the major premise. Each nested family adds a motive before
    /// the indices and a functional before the changing arguments.
    pub fn structural_recursor_value(env: &Environment, owner: &Name) -> Option<Expr> {
        let Some(ConstantInfo::Defn(definition)) = env.find(owner) else {
            return None;
        };
        if definition.safety != DefinitionSafety::Safe {
            return None;
        }
        let mut binders = Vec::new();
        let mut value = &definition.value;
        while let ExprNode::Lam {
            binder_name,
            binder_type,
            binder_info,
            body,
        } = value.node()
        {
            binders.push((binder_name.clone(), binder_type, binder_info));
            value = body;
        }
        let ExprNode::LetE {
            decl_name,
            value: obligation,
            body,
            ..
        } = value.node()
        else {
            return None;
        };
        let header = super::super::recursion::structural_obligation_parameters(decl_name)?;
        if header > binders.len() || body.has_loose_bvar(0) {
            return None;
        }
        let mut head = body;
        let mut args = Vec::new();
        while let ExprNode::App { f, a } = head.node() {
            args.push(a);
            head = f;
        }
        args.reverse();
        let ExprNode::Const { name: recursor, .. } = head.node() else {
            return None;
        };
        let Some(ConstantInfo::Induct(family)) = env.find(&recursor.parent()) else {
            return None;
        };
        let (parameters, rest) = args.split_at_checked(family.num_params as usize)?;
        let (motive, applied) = rest.split_first()?;
        let mut motive = *motive;
        // course.rs pairs each auxiliary family's constant motive with a
        // functional returning PUnit.unit. Keep both in the displayed spine.
        // Neither one corresponds to a parameter of the source definition.
        let nested = family.num_nested as usize;
        let (_, rest) = applied.split_at_checked(nested)?;
        let (inputs, rest) =
            rest.split_at_checked((family.num_indices as usize).checked_add(1)?)?;
        let (&worker, rest) = rest.split_first()?;
        let (_, varying) = rest.split_at_checked(nested)?;
        let functional = Name::str(owner.clone(), "_f");
        if recursor.leaf_view() != LeafView::Str("brecOn")
            || family.all.len() != 1
            || !safe_definition(env, recursor)
            || app_head_const(worker)? != &functional
            || !safe_definition(env, &functional)
        {
            return None;
        }
        // course.rs abstracts indices and the major as lambdas, then varying
        // parameters as Pis. Pair each with its actual argument, since their
        // order can differ from the source header on either side of the major.
        let mut telescope = Vec::new();
        let mut seen = vec![false; header];
        for (i, arg) in inputs.iter().chain(varying).enumerate() {
            let ExprNode::BVar { idx } = arg.node() else {
                return None;
            };
            // The private let occupies index zero.
            let offset = usize::try_from(*idx).ok()?;
            if std::mem::replace(seen.get_mut(offset.checked_sub(1)?)?, true) {
                return None;
            }
            let position = binders.len().checked_sub(offset)?;
            let (outer, ..) = binders.get_mut(position)?;
            let lambda = i < inputs.len();
            let (name, domain, body, info) = match motive.node() {
                ExprNode::Lam {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } if lambda => (binder_name, binder_type, body, binder_info),
                ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } if !lambda => (binder_name, binder_type, body, binder_info),
                _ => return None,
            };
            if outer != name && super::super::recursion::course_binder_name(outer).ok()? != *name {
                return None;
            }
            if outer.parent().is_anonymous() && matches!(outer.leaf_view(), LeafView::Num(_)) {
                *outer = Name::from_components(["x"]);
            }
            telescope.push((lambda, outer.clone(), domain, info));
            motive = body;
        }
        let mut rebuilt = motive.clone();
        for (lambda, name, domain, info) in telescope.into_iter().rev() {
            rebuilt = if lambda {
                Expr::lam(name, domain.clone(), rebuilt, *info)
            } else {
                Expr::forall_e(name, domain.clone(), rebuilt, *info)
            };
        }
        let mut display = head.clone();
        for arg in parameters
            .iter()
            .copied()
            .chain([&rebuilt])
            .chain(applied.iter().copied())
        {
            display = Expr::app(display, arg.clone());
        }
        // Removing the unused binder still shifts every reference to an
        // enclosing parameter by one, including references in the motive.
        let mut result = display
            .subst_loose(0, std::slice::from_ref(obligation))
            .ok()?;
        for (name, domain, info) in binders.into_iter().rev() {
            result = Expr::lam(name, domain.clone(), result, *info);
        }
        Some(result)
    }

    /// Recognize a smart-unfolding helper in a freshly elaborated source
    /// batch. Its parent must carry the structural recursion evidence and
    /// the checked helper must have the same telescope as that parent.
    pub fn is_smart_unfolding_helper(env: &Environment, name: &Name) -> bool {
        matches!(name.leaf_view(), LeafView::Str("_sunfold"))
            && is_declared_auxiliary(env, name)
            && matches!(
                (env.find(name), env.find(&name.parent())),
                (Some(ConstantInfo::Defn(helper)), Some(ConstantInfo::Defn(owner)))
                    if helper.safety == DefinitionSafety::Safe
                        && helper.base.level_params == owner.base.level_params
                        && helper.base.type_ == owner.base.type_
            )
    }
}

/// `ensureEqnReservedNamesAvailable`: the first equation name already declared, if any. The pin
/// checks only `eq_1` of the indexed ones.
pub(super) fn taken_equation_name(env: &Environment, declaration: &Name) -> Option<Name> {
    ["eq_unfold", "eq_def", "eq_1"]
        .into_iter()
        .map(|suffix| Name::str(declaration.clone(), suffix))
        .find(|name| env.contains(name))
}

/// The names of the functional induction principles that the pin generates on demand: one for each
/// function, and one of a whole group under its first.
pub(in crate::source) const INDUCTION_PRINCIPLES: [&str; 2] = ["induct", "mutual_induct"];

#[cfg(test)]
mod tests {
    use super::{is_declared_auxiliary, is_nat, is_reserved};
    use fln_core::expr::{BinderInfo, Expr};
    use fln_core::level::Level;
    use fln_core::name::Name;
    use fln_env::constants::{
        ConstantInfo, ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints,
    };
    use fln_env::environment::Environment;

    fn n(path: &str) -> Name {
        Name::from_components(path.split('.'))
    }

    fn defn(name: &str, value: Expr, safety: DefinitionSafety, all: Vec<Name>) -> ConstantInfo {
        ConstantInfo::Defn(DefinitionVal {
            base: ConstantVal {
                name: n(name),
                level_params: Vec::new(),
                type_: Expr::sort(Level::one()),
            },
            value,
            hints: ReducibilityHints::Regular(1),
            safety,
            all,
        })
    }

    #[test]
    fn is_nat_matches_the_pins_examples() {
        for (text, expected) in [
            ("0", true),
            ("123", true),
            ("1_000", true),
            ("", false),
            ("_123", false),
            ("123_", false),
            ("12__34", false),
            ("0xff", false),
            ("2+3", false),
        ] {
            assert_eq!(is_nat(text), expected, "{text:?}");
        }
    }

    #[test]
    fn well_founded_and_mutual_reserved_and_auxiliary_predicates() {
        let sort = Expr::sort(Level::zero());
        let wf_fix = Expr::lam(
            n("x"),
            sort.clone(),
            Expr::app(
                Expr::const_(n("WellFounded.Nat.fix"), Vec::new()),
                sort.clone(),
            ),
            BinderInfo::Default,
        );
        let generic_wf_fix =
            Expr::app(Expr::const_(n("WellFounded.fix"), Vec::new()), sort.clone());
        let structural_mutual = Expr::let_e(
            Name::anonymous(),
            sort.clone(),
            sort.clone(),
            sort.clone(),
            false,
        );

        let env = Environment::new()
            // Standalone well-founded: WellFounded.Nat.fix + partial _unsafe_rec.
            .add_decl(defn(
                "wf",
                wf_fix.clone(),
                DefinitionSafety::Safe,
                vec![n("wf")],
            ))
            .unwrap()
            .add_decl(defn(
                "wf._unsafe_rec",
                sort.clone(),
                DefinitionSafety::Partial,
                vec![n("wf._unsafe_rec")],
            ))
            .unwrap()
            // Manual WellFounded.fix without _unsafe_rec must NOT reserve `induct`.
            .add_decl(defn(
                "manualWf",
                generic_wf_fix,
                DefinitionSafety::Safe,
                vec![n("manualWf")],
            ))
            .unwrap()
            // The structural wrappers project the result of the shared
            // recursor. The member list alone does not identify a wrapper.
            .add_decl(defn(
                "meven._mutual",
                structural_mutual,
                DefinitionSafety::Safe,
                vec![n("meven._mutual")],
            ))
            .unwrap()
            .add_decl(defn(
                "meven",
                Expr::proj(n("PProd"), 0, Expr::const_(n("meven._mutual"), vec![])),
                DefinitionSafety::Safe,
                vec![n("meven"), n("modd")],
            ))
            .unwrap()
            .add_decl(defn(
                "modd",
                Expr::proj(n("PProd"), 1, Expr::const_(n("meven._mutual"), vec![])),
                DefinitionSafety::Safe,
                vec![n("meven"), n("modd")],
            ))
            .unwrap()
            .add_decl(defn(
                "detached",
                sort.clone(),
                DefinitionSafety::Safe,
                vec![n("meven"), n("detached")],
            ))
            .unwrap()
            // Mutual well-founded: all = [mwfA, mwfB], mwfA._mutual is WellFounded.Nat.fix.
            .add_decl(defn(
                "mwfA._mutual",
                wf_fix,
                DefinitionSafety::Safe,
                vec![n("mwfA._mutual")],
            ))
            .unwrap()
            .add_decl(defn(
                "mwfA",
                sort.clone(),
                DefinitionSafety::Safe,
                vec![n("mwfA"), n("mwfB")],
            ))
            .unwrap()
            .add_decl(defn(
                "mwfB",
                sort,
                DefinitionSafety::Safe,
                vec![n("mwfA"), n("mwfB")],
            ))
            .unwrap();

        for reserved in [
            "wf.induct",
            "wf.induct_unfolding",
            "meven.mutual_induct",
            "meven.mutual_induct_unfolding",
            "meven.induct",
            "modd.induct",
            "modd.induct_unfolding",
            "mwfA.mutual_induct",
            "mwfA.mutual_induct_unfolding",
            "mwfA.induct",
            "mwfB.induct",
            "mwfB.induct_unfolding",
        ] {
            assert!(
                is_reserved(&env, &n(reserved)),
                "expected reserved: {reserved}"
            );
        }
        for free in [
            "wf.mutual_induct",
            "manualWf.induct",
            "manualWf.induct_unfolding",
            "modd.mutual_induct",
            "modd.mutual_induct_unfolding",
            "mwfB.mutual_induct",
            "mwfB.mutual_induct_unfolding",
        ] {
            assert!(!is_reserved(&env, &n(free)), "expected free: {free}");
        }
        for aux in [
            "meven._f",
            "meven._sunfold",
            "meven._unsafe_rec",
            "modd._f",
            "modd._sunfold",
            "modd._unsafe_rec",
        ] {
            assert!(
                is_declared_auxiliary(&env, &n(aux)),
                "expected declared auxiliary: {aux}"
            );
        }
        for non_aux in [
            "detached._f",
            "detached._sunfold",
            "detached._unsafe_rec",
            "wf._f",
            "wf._sunfold",
            "manualWf._f",
            "mwfA._f",
            "mwfA._sunfold",
            "mwfB._f",
            "mwfB._sunfold",
        ] {
            assert!(
                !is_declared_auxiliary(&env, &n(non_aux)),
                "expected non-auxiliary: {non_aux}"
            );
        }
    }
}
