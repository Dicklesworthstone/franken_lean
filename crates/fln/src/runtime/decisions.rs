//! Runtime representations for admitted constructive decisions.
//!
//! Decidable has a uniform constructor layout independent of its proposition;
//! the proposition and proof fields are static/erased. The Boolean result
//! lives in the seed's constructor tag or the pinned Prelude's data field.
//! Native decisions check the admitted contracts. A familiar name alone
//! never authorizes erasure. The logical declarations remain unchanged.

use super::*;
use fln_core::level::Level;
use fln_core::name::LeafView;
mod text;
pub(super) use text::Store;

fn required_decision_name(candidate: &Name, carrier: &str, instance: bool) -> bool {
    ["Bool", "Eq", "Decidable", "False", "True", "Not", "decide"]
        .into_iter()
        .any(|expected| candidate == &name(expected))
        || candidate == &name(carrier)
        || candidate == &name(&format!("{carrier}.decEq"))
        || carrier == "Nat" && candidate == &name("Nat.beq")
        || instance && candidate == &name(&format!("instDecidableEq{carrier}"))
}

/// `Not` is a static proof-field alias. The pinned Prelude and source seed
/// have the same `fun p : Prop => p -> False` body, but use different binder
/// names and unfolding hints. Neither changes this erased representation.
/// Keep the type, value, universes, safety and mutual group bound to the
/// canonical declaration; a same-named foreign alias still cannot qualify.
fn canonical_decision_proof_alias(actual: Option<&ConstantInfo>, expected: &DefinitionVal) -> bool {
    matches!(actual, Some(ConstantInfo::Defn(actual))
        if actual.base.name == expected.base.name
            && actual.base.level_params == expected.base.level_params
            && crate::olean_imports::expr_eqv(&actual.base.type_, &expected.base.type_)
            && crate::olean_imports::expr_eqv(&actual.value, &expected.value)
            && actual.safety == expected.safety
            && actual.all == expected.all)
}

/// Share the existing admitted decision models with source ABI analysis.
/// The caller opens actual dictionary bodies and separately checks executable
/// journals on the seeded decision; this function grants no name-only rule.
/// Returning consumed work also on refusal keeps the caller's budget exact.
pub(crate) fn source_nat_equality_contract(
    environment: &Environment,
    pinned: bool,
    limits: IngressLimits,
) -> (Result<(), IngressError>, usize) {
    let mut preparation = Preparation::new(environment, limits);
    let result = if pinned {
        // The @Nat.decEq inventory also binds Decidable.decide, its
        // casesOn/recursor and Bool constructors. The shared checker validates
        // each dependency's digest and executable journals, including the
        // outer Boolean projection; the name alone grants no authority.
        preparation
            .native_natural_decision_model(&name("Nat.decEq"))
            .and_then(|canonical| {
                if canonical {
                    Ok(())
                } else {
                    Err(unsupported("source natural equality decision model"))
                }
            })
    } else {
        preparation.checked_equality_decision_contract("Nat", false)
    };
    (result, preparation.visited)
}

impl Preparation<'_> {
    /// Native decisions return immediate tags at the ABI. Golem's Decidable
    /// layout instead retains one inert proof slot. Adapt only after the full
    /// imported or seeded model and execution checks. Never unfold the proof body.
    pub(super) fn native_natural_decision_target(
        &mut self,
        requested: &Name,
    ) -> Result<Option<Name>, IngressError> {
        // Reuse the applied equality model when the decision itself escapes
        // as a function or is consumed by a constructor match.
        if requested == &name("String.decEq") || requested == &name("instDecidableEqChar") {
            return self.native_text_decision_target(requested);
        }
        if let Some(target) = self.word_decision_target(requested)? {
            return Ok(Some(target));
        }
        let (index, suffix) = match requested.leaf_view() {
            LeafView::Str("decEq") => (0, "decEq"),
            LeafView::Str("decLe") => (1, "decLe"),
            LeafView::Str("decLt") => (2, "decLt"),
            _ => return Ok(None),
        };
        if requested.parent() != name("Nat") || self.csimp_target(requested)?.is_some() {
            return Ok(None);
        }
        let target = name(&format!("_fln_runtime_nat_{suffix}"));
        if self.has_extern_attribute(requested)? {
            if self.text_decisions.natural_primitives[index].is_some() {
                self.tick()?;
                return Ok(Some(target));
            }
            source_intrinsics::check_selected_extern_attribute(
                self.environment,
                requested,
                &mut self.externs,
                &mut self.visited,
                self.limits,
            )?;
            if !self.native_natural_decision_model(requested)? {
                return Ok(None);
            }
        } else if suffix != "decEq" || self.seed_equality_mismatch("Nat", false)?.is_some() {
            // The seed defines decEq by structural recursion without an
            // extern. Its orderings already return Bool, not Decidable.
            // Leave unrelated source definitions on their usual path.
            return Ok(None);
        } else if self.text_decisions.natural_primitives[index].is_some() {
            // The seed contract above also checks the current owner's rules.
            return Ok(Some(target));
        }
        let decision = Expr::app(
            Expr::const_(name("Decidable"), vec![]),
            Expr::const_(name("True"), vec![]),
        );
        if self.value_type(&decision)? != Some(ValueType::Constructor) {
            return Err(unsupported("native decision constructor representation"));
        }
        let primitive = name(&format!("_fln_runtime_nat_{suffix}_abi"));
        if self.environment.contains(&primitive) || self.has_private_callable(&primitive) {
            return Err(unsupported("native decision primitive name collision"));
        }
        let mut binding = generated_runtime_intrinsic_binding(
            requested,
            vec![ValueType::Nat, ValueType::Nat],
            ValueType::Bool,
            None,
        )
        .ok_or_else(|| unsupported("native decision generated ABI row"))?;
        binding.name = primitive.clone();
        let natural = Expr::const_(name("Nat"), vec![]);
        let mut value = Expr::const_(primitive, vec![]);
        for index in [1, 0] {
            value = Expr::app(
                value,
                Expr::bvar(index).expect("fixed native decision argument"),
            );
        }
        self.remember_decision_adapter(&target, natural, decision, value)?;
        self.text_decisions.natural_primitives[index] = Some(binding);
        Ok(Some(target))
    }

    /// Install the two-argument constructor wrapper before publishing any
    /// pending primitive. Both representations use the same strict binders.
    pub(super) fn remember_decision_adapter(
        &mut self,
        target: &Name,
        domain: Expr,
        decision: Expr,
        comparison: Expr,
    ) -> Result<(), IngressError> {
        let mut value = self.native_decision_from_bool(&decision, comparison)?;
        let mut type_ = decision;
        for _ in 0..2 {
            value = Expr::lam(
                Name::anonymous(),
                domain.clone(),
                value,
                BinderInfo::Default,
            );
            type_ = Expr::forall_e(
                Name::anonymous(),
                domain.clone(),
                type_,
                BinderInfo::Default,
            );
        }
        self.remember_native_scalar_adapter_definition(DefinitionVal {
            base: fln_env::constants::ConstantVal {
                name: target.clone(),
                level_params: Vec::new(),
                type_,
            },
            value,
            hints: fln_env::constants::ReducibilityHints::Abbrev,
            safety: fln_env::constants::DefinitionSafety::Safe,
            all: Vec::new(),
        })
    }

    pub(super) fn native_natural_decision_call(
        &mut self,
        head: &Expr,
        arguments: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        if !levels.is_empty() {
            return Ok(None);
        }
        Ok(self.native_natural_decision_target(name)?.map(|target| {
            arguments
                .iter()
                .cloned()
                .fold(Expr::const_(target, vec![]), Expr::app)
        }))
    }

    pub(crate) fn native_decision_intrinsic_binding(
        &self,
        requested: &Name,
    ) -> Option<IntrinsicBinding> {
        self.text_decisions
            .natural_primitives
            .iter()
            .flatten()
            .find(|binding| &binding.name == requested)
            .cloned()
    }

    pub(super) fn native_decision_intrinsic_type(&self, requested: &Name) -> Option<Expr> {
        self.native_decision_intrinsic_binding(requested).map(|_| {
            let natural = Expr::const_(name("Nat"), vec![]);
            let mut type_ = Expr::const_(name("Bool"), vec![]);
            for _ in 0..2 {
                type_ = Expr::forall_e(
                    Name::anonymous(),
                    natural.clone(),
                    type_,
                    BinderInfo::Default,
                );
            }
            type_
        })
    }

    /// Proposition arguments do not affect Decidable's runtime layout.
    /// Both models retain one erased proof slot. Choose a closed
    /// representative only AFTER admission, in the compiler's type plane. The
    /// original proposition, proof and decision are never changed in the logical
    /// environment. In particular, do not evaluate the decision to choose a tag.
    pub(super) fn decision_representation(
        &mut self,
        head: &Expr,
        arguments: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        if !matches!(head.node(), ExprNode::Const { name: n, levels }
            if n == &name("Decidable") && levels.is_empty())
            || arguments.len() != 1
        {
            return Ok(None);
        }
        self.checked_decision_family()?;
        Ok(Some(Expr::app(
            head.clone(),
            Expr::const_(name("True"), vec![]),
        )))
    }

    /// Construct a closed `Decidable True` from a Boolean expression under either
    /// the standalone 2-constructor seed (`Decidable.isFalse`/`Decidable.isTrue`)
    /// or the Lean v4.36+ 1-constructor `class Decidable` (`Decidable.intro`).
    pub(super) fn native_decision_from_bool(
        &mut self,
        decision: &Expr,
        bool_value: Expr,
    ) -> Result<Expr, IngressError> {
        if self.canonical_v436_decidable_family() {
            return self
                .specialize_constructor(
                    &Expr::const_(name("Decidable.intro"), vec![]),
                    &[
                        Expr::const_(name("True"), vec![]),
                        bool_value,
                        proofs::erased_value(),
                    ],
                )?
                .ok_or_else(|| unsupported("native decision constructor adapter"));
        }
        let mut branches = Vec::new();
        for constructor in ["Decidable.isFalse", "Decidable.isTrue"] {
            let value = self
                .specialize_constructor(
                    &Expr::const_(name(constructor), vec![]),
                    &[Expr::const_(name("True"), vec![]), proofs::erased_value()],
                )?
                .ok_or_else(|| unsupported("native decision constructor adapter"))?;
            branches.push(value);
        }
        let motive = Expr::lam(
            Name::anonymous(),
            Expr::const_(name("Bool"), vec![]),
            decision.clone(),
            BinderInfo::Default,
        );
        Ok([motive, branches.remove(0), branches.remove(0), bool_value]
            .into_iter()
            .fold(
                Expr::const_(name("Bool.rec"), vec![Level::one()]),
                Expr::app,
            ))
    }

    /// Verify the Lean v4.36+ 1-constructor `class Decidable (p : Prop)` family:
    /// `Decidable.intro : {p : Prop} -> (decide : Bool) -> Bool.Reflects decide p -> Decidable p`,
    /// its canonical `Decidable.rec`, `Bool.Reflects`, and the canonical `Bool` family.
    pub(super) fn canonical_v436_decidable_family(&self) -> bool {
        let prop = Expr::sort(Level::zero());
        let type0 = Expr::sort(Level::one());
        let bool_ty = Expr::const_(name("Bool"), vec![]);
        let dec_ty = Expr::const_(name("Decidable"), vec![]);
        let reflects = Expr::const_(name("Bool.Reflects"), vec![]);
        let b = |idx| Expr::bvar(idx).expect("fixed Decidable telescope");

        let expected_induct_ty =
            Expr::forall_e(Name::anonymous(), prop.clone(), type0, BinderInfo::Default);
        let Some(ConstantInfo::Induct(induct)) = self.environment.find(&name("Decidable")) else {
            return false;
        };
        if !induct.base.level_params.is_empty()
            || induct.num_params != 1
            || induct.num_indices != 0
            || induct.all != [name("Decidable")]
            || induct.ctors != [name("Decidable.intro")]
            || induct.num_nested != 0
            || induct.is_rec
            || induct.is_unsafe
            || induct.is_reflexive
            || !crate::olean_imports::expr_eqv(&induct.base.type_, &expected_induct_ty)
        {
            return false;
        }

        // @Decidable.intro : {p : Prop} -> (decide : Bool) -> Bool.Reflects decide p -> Decidable p
        let expected_ctor_ty = Expr::forall_e(
            Name::anonymous(),
            prop.clone(),
            Expr::forall_e(
                Name::anonymous(),
                bool_ty.clone(),
                Expr::forall_e(
                    Name::anonymous(),
                    Expr::app(Expr::app(reflects.clone(), b(0)), b(1)),
                    Expr::app(dec_ty.clone(), b(2)),
                    BinderInfo::Default,
                ),
                BinderInfo::Default,
            ),
            BinderInfo::Implicit,
        );
        let Some(ConstantInfo::Ctor(ctor)) = self.environment.find(&name("Decidable.intro")) else {
            return false;
        };
        if !ctor.base.level_params.is_empty()
            || ctor.induct != name("Decidable")
            || ctor.cidx != 0
            || ctor.num_params != 1
            || ctor.num_fields != 2
            || ctor.is_unsafe
            || !crate::olean_imports::expr_eqv(&ctor.base.type_, &expected_ctor_ty)
        {
            return false;
        }

        let Some(ConstantInfo::Rec(rec)) = self.environment.find(&name("Decidable.rec")) else {
            return false;
        };
        if rec.base.level_params.len() != 1
            || rec.all != [name("Decidable")]
            || rec.num_params != 1
            || rec.num_indices != 0
            || rec.num_motives != 1
            || rec.num_minors != 1
            || rec.k
            || rec.is_unsafe
            || rec.rules.len() != 1
            || rec.rules[0].ctor != name("Decidable.intro")
            || rec.rules[0].nfields != 2
        {
            return false;
        }
        let u = rec.base.level_params[0].clone();
        let dec_intro = Expr::const_(name("Decidable.intro"), vec![]);
        let expected_rec_ty = Expr::forall_e(
            Name::anonymous(),
            prop.clone(),
            Expr::forall_e(
                Name::anonymous(),
                Expr::forall_e(
                    Name::anonymous(),
                    Expr::app(dec_ty.clone(), b(0)),
                    Expr::sort(Level::param(u)),
                    BinderInfo::Default,
                ),
                Expr::forall_e(
                    Name::anonymous(),
                    Expr::forall_e(
                        Name::anonymous(),
                        bool_ty.clone(),
                        Expr::forall_e(
                            Name::anonymous(),
                            Expr::app(Expr::app(reflects.clone(), b(0)), b(2)),
                            Expr::app(
                                b(2),
                                Expr::app(Expr::app(Expr::app(dec_intro, b(3)), b(1)), b(0)),
                            ),
                            BinderInfo::Default,
                        ),
                        BinderInfo::Default,
                    ),
                    Expr::forall_e(
                        Name::anonymous(),
                        Expr::app(dec_ty, b(2)),
                        Expr::app(b(2), b(0)),
                        BinderInfo::Default,
                    ),
                    BinderInfo::Default,
                ),
                BinderInfo::Implicit,
            ),
            BinderInfo::Implicit,
        );
        if !crate::olean_imports::expr_eqv(&rec.base.type_, &expected_rec_ty) {
            return false;
        }
        // Recursor rhs: fun {p} {motive} intro decide reflects_decide => intro decide reflects_decide
        let expected_rhs = Expr::lam(
            Name::anonymous(),
            prop.clone(),
            Expr::lam(
                Name::anonymous(),
                Expr::forall_e(
                    Name::anonymous(),
                    Expr::app(Expr::const_(name("Decidable"), vec![]), b(0)),
                    Expr::sort(Level::param(rec.base.level_params[0].clone())),
                    BinderInfo::Default,
                ),
                Expr::lam(
                    Name::anonymous(),
                    Expr::forall_e(
                        Name::anonymous(),
                        bool_ty.clone(),
                        Expr::forall_e(
                            Name::anonymous(),
                            Expr::app(Expr::app(reflects.clone(), b(0)), b(2)),
                            Expr::app(
                                b(2),
                                Expr::app(
                                    Expr::app(
                                        Expr::app(
                                            Expr::const_(name("Decidable.intro"), vec![]),
                                            b(3),
                                        ),
                                        b(1),
                                    ),
                                    b(0),
                                ),
                            ),
                            BinderInfo::Default,
                        ),
                        BinderInfo::Default,
                    ),
                    Expr::lam(
                        Name::anonymous(),
                        bool_ty.clone(),
                        Expr::lam(
                            Name::anonymous(),
                            Expr::app(Expr::app(reflects.clone(), b(0)), b(3)),
                            Expr::app(Expr::app(b(2), b(1)), b(0)),
                            BinderInfo::Default,
                        ),
                        BinderInfo::Default,
                    ),
                    BinderInfo::Default,
                ),
                BinderInfo::Implicit,
            ),
            BinderInfo::Implicit,
        );
        if !crate::olean_imports::expr_eqv(&rec.rules[0].rhs, &expected_rhs) {
            return false;
        }

        // Bool.Reflects : Bool -> Prop -> Prop (safe, non-mutual, 0 levels)
        let expected_reflects_ty = Expr::forall_e(
            Name::anonymous(),
            bool_ty,
            Expr::forall_e(Name::anonymous(), prop.clone(), prop, BinderInfo::Default),
            BinderInfo::Default,
        );
        let Some(ConstantInfo::Defn(reflects_def)) = self.environment.find(&name("Bool.Reflects"))
        else {
            return false;
        };
        if !reflects_def.base.level_params.is_empty()
            || reflects_def.safety != fln_env::constants::DefinitionSafety::Safe
            || reflects_def.all != [name("Bool.Reflects")]
            || !crate::olean_imports::expr_eqv(&reflects_def.base.type_, &expected_reflects_ty)
        {
            return false;
        }

        // Bool itself must match the canonical seed family.
        for expected in fln_elab::seed::source_seed() {
            if let Declaration::Inductive(block) = expected
                && block
                    .types
                    .iter()
                    .any(|family| family.base.name == name("Bool"))
            {
                return block.types.iter().all(|e| {
                    matches!(self.environment.find(&e.base.name), Some(ConstantInfo::Induct(a)) if a == e)
                }) && block.ctors.iter().all(|e| {
                    matches!(self.environment.find(&e.base.name), Some(ConstantInfo::Ctor(a)) if a == e)
                }) && block.recursors.iter().all(|e| {
                    matches!(self.environment.find(&e.base.name), Some(ConstantInfo::Rec(a)) if a == e)
                });
            }
        }
        false
    }

    // Keep the full contract walk off the hot type-probe frame: most callers
    // are not inspecting Decidable, and allocating cloned ConstantInfo values
    // inline in `decision_representation` consumed bounded host test stacks.
    #[inline(never)]
    fn checked_decision_family(&mut self) -> Result<(), IngressError> {
        if !self.specializations.decision_family_checked {
            // Recognition includes the proof-field aliases and the closed
            // representative. A same-named foreign family cannot acquire this
            // erasure, and a failed check never fills the cached guard.
            let v436_decidable = self.canonical_v436_decidable_family();
            for expected in fln_elab::seed::source_seed() {
                self.tick()?;
                match expected {
                    Declaration::Inductive(block)
                        if block.types.iter().any(|family| {
                            ["Decidable", "True", "False"]
                                .iter()
                                .any(|label| family.base.name == name(label))
                        }) =>
                    {
                        if v436_decidable
                            && block
                                .types
                                .iter()
                                .any(|family| family.base.name == name("Decidable"))
                        {
                            continue;
                        }
                        for expected in &block.types {
                            self.tick()?;
                            if !matches!(
                                self.environment.find(&expected.base.name),
                                Some(ConstantInfo::Induct(actual)) if actual == expected
                            ) {
                                return Err(unsupported("noncanonical decision family"));
                            }
                        }
                        for expected in &block.ctors {
                            self.tick()?;
                            if !matches!(
                                self.environment.find(&expected.base.name),
                                Some(ConstantInfo::Ctor(actual)) if actual == expected
                            ) {
                                return Err(unsupported("noncanonical decision constructor"));
                            }
                        }
                        for expected in &block.recursors {
                            self.tick()?;
                            if !matches!(
                                self.environment.find(&expected.base.name),
                                Some(ConstantInfo::Rec(actual)) if actual == expected
                            ) {
                                return Err(unsupported("noncanonical decision recursor"));
                            }
                        }
                    }
                    Declaration::Defn(expected)
                        if expected.base.name == name("Not")
                            && !canonical_decision_proof_alias(
                                self.environment.find(&expected.base.name),
                                expected,
                            ) =>
                    {
                        return Err(unsupported("noncanonical decision proof field"));
                    }
                    _ => {}
                }
            }
            if source_scalar_constructor_binding(self.environment, &name("Bool.false")).is_none() {
                return Err(unsupported("decision proof erasure unavailable"));
            }
            self.specializations.decision_family_checked = true;
        }
        Ok(())
    }

    fn checked_equality_decision_contract(
        &mut self,
        carrier: &str,
        instance: bool,
    ) -> Result<(), IngressError> {
        match self.seed_equality_mismatch(carrier, instance)? {
            Some(kind) => Err(unsupported(kind)),
            None => Ok(()),
        }
    }

    fn seed_decision_overridden(&mut self, name: &Name) -> Result<bool, IngressError> {
        Ok(self.has_implementation(name)?
            || self.has_extern_attribute(name)?
            || self.is_noncomputable_name(name)?)
    }

    /// A different model can still execute as ordinary source. Never turn
    /// a budget stop or a malformed metadata journal into a model mismatch.
    fn seed_equality_mismatch(
        &mut self,
        carrier: &str,
        instance: bool,
    ) -> Result<Option<&'static str>, IngressError> {
        let carrier_index = match carrier {
            "Nat" => 0,
            "Bool" => 1,
            _ => return Err(unsupported("equality decision carrier")),
        };
        let form_index = usize::from(instance);
        // The environment is immutable, but csimp resolution uses the rules
        // captured when each declaration was admitted. Reuse a successful
        // check across owners only when the journal has no replacements.
        if self.specializations.equality_decisions_checked[carrier_index][form_index]
            && (self.csimp.as_ref().is_some_and(|rules| rules.is_empty())
                || self.specializations.equality_decision_owner == self.csimp_owner)
        {
            self.tick()?;
            return Ok(None);
        }
        // Use the same candidates admitted by the source seed. Checking only
        // the instance wrapper would miss a replaced carrier decEq dependency;
        // checking only decEq would miss changed eliminator rules.
        for expected in fln_elab::seed::source_seed() {
            self.tick()?;
            let canonical = match expected {
                Declaration::Axiom(expected)
                    if required_decision_name(&expected.base.name, carrier, instance) =>
                {
                    !self.seed_decision_overridden(&expected.base.name)?
                        && matches!(self.environment.find(&expected.base.name),
                        Some(ConstantInfo::Axiom(actual)) if actual == expected)
                }
                Declaration::Defn(expected)
                    if required_decision_name(&expected.base.name, carrier, instance) =>
                {
                    if self.seed_decision_overridden(&expected.base.name)? {
                        return Ok(Some("replaced equality decision definition"));
                    }
                    if expected.base.name == name("Not") {
                        canonical_decision_proof_alias(
                            self.environment.find(&expected.base.name),
                            expected,
                        )
                    } else {
                        matches!(self.environment.find(&expected.base.name),
                            Some(ConstantInfo::Defn(actual)) if actual == expected)
                    }
                }
                Declaration::Inductive(block)
                    if block.types.iter().any(|family| {
                        required_decision_name(&family.base.name, carrier, instance)
                    }) =>
                {
                    for expected in &block.types {
                        self.tick()?;
                        if self.seed_decision_overridden(&expected.base.name)?
                            || !matches!(self.environment.find(&expected.base.name),
                            Some(ConstantInfo::Induct(actual)) if actual == expected)
                        {
                            return Ok(Some("noncanonical equality decision family"));
                        }
                    }
                    for expected in &block.ctors {
                        self.tick()?;
                        if self.seed_decision_overridden(&expected.base.name)?
                            || !matches!(self.environment.find(&expected.base.name),
                            Some(ConstantInfo::Ctor(actual)) if actual == expected)
                        {
                            return Ok(Some("noncanonical equality decision constructor"));
                        }
                    }
                    for expected in &block.recursors {
                        self.tick()?;
                        if self.seed_decision_overridden(&expected.base.name)?
                            || !matches!(self.environment.find(&expected.base.name),
                            Some(ConstantInfo::Rec(actual)) if actual == expected)
                        {
                            return Ok(Some("noncanonical equality decision recursor"));
                        }
                    }
                    true
                }
                _ => continue,
            };
            if !canonical {
                return Ok(Some("noncanonical equality decision definition"));
            }
        }
        // A mismatch or resource stop above must never warm this contract.
        if self.csimp.as_ref().is_some_and(|rules| !rules.is_empty())
            && self.specializations.equality_decision_owner != self.csimp_owner
        {
            self.specializations.equality_decisions_checked = [[false; 2]; 2];
            self.specializations
                .equality_decision_owner
                .clone_from(&self.csimp_owner);
        }
        self.specializations.equality_decisions_checked[carrier_index][form_index] = true;
        Ok(None)
    }

    fn bool_equality_value(&mut self, left: Expr, right: Expr) -> Result<Expr, IngressError> {
        let bool_type = Expr::const_(name("Bool"), vec![]);
        let motive = Expr::lam(
            Name::anonymous(),
            bool_type.clone(),
            self.lift(&bool_type, 1)?,
            BinderInfo::Default,
        );
        let right_value = Expr::bvar(0).map_err(|_| unsupported("Boolean equality scope"))?;
        let left_value = Expr::bvar(1).map_err(|_| unsupported("Boolean equality scope"))?;
        let negated_right = [
            motive.clone(),
            Expr::const_(name("Bool.true"), vec![]),
            Expr::const_(name("Bool.false"), vec![]),
            right_value.clone(),
        ]
        .into_iter()
        .fold(
            Expr::const_(name("Bool.rec"), vec![fln_core::level::Level::one()]),
            Expr::app,
        );
        let equality = [motive, negated_right, right_value, left_value]
            .into_iter()
            .fold(
                Expr::const_(name("Bool.rec"), vec![fln_core::level::Level::one()]),
                Expr::app,
            );
        Ok(Expr::let_e(
            Name::anonymous(),
            bool_type.clone(),
            left,
            Expr::let_e(
                Name::anonymous(),
                bool_type,
                self.lift(&right, 1)?,
                equality,
                false,
            ),
            false,
        ))
    }

    pub(super) fn nat_equality_decision(
        &mut self,
        head: &Expr,
        arguments: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        self.equality_decision(head, arguments)
    }

    fn equality_decision(
        &mut self,
        head: &Expr,
        arguments: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        let ExprNode::Const {
            name: callee,
            levels,
        } = head.node()
        else {
            return Ok(None);
        };
        let pinned = callee == &name("Decidable.decide");
        if (!pinned && callee != &name("decide")) || !levels.is_empty() || arguments.len() != 2 {
            return Ok(None);
        }
        if self.csimp_target(callee)?.is_some() {
            return Ok(None);
        }

        // The first argument is an admitted proposition, hence static. Keep
        // every runtime initializer inside the decision in its original order.
        // No initializer is substituted, duplicated, or dropped.
        let mut decision = arguments[1].clone();
        let mut bindings = Vec::new();
        loop {
            self.tick()?;
            match decision.node() {
                ExprNode::MData { expr, .. } => {
                    decision = expr.clone();
                    continue;
                }
                ExprNode::LetE {
                    decl_name,
                    type_,
                    value,
                    body,
                    non_dep,
                } => {
                    reserve(&mut bindings, self.limits.max_context_depth)?;
                    bindings.push((decl_name.clone(), type_.clone(), value.clone(), *non_dep));
                    decision = body.clone();
                    continue;
                }
                _ => {}
            }
            let (callee, operands) = self.spine(&decision)?;
            if matches!(callee.node(), ExprNode::Lam { .. } | ExprNode::LetE { .. }) {
                let Some(reduced) = self.static_apply(&callee, &operands)? else {
                    return Ok(None);
                };
                decision = reduced;
                continue;
            }
            let ExprNode::Const {
                name: callee,
                levels,
            } = callee.node()
            else {
                return Ok(None);
            };
            if pinned {
                if !levels.is_empty() {
                    return Ok(None);
                }
                return self.text_equality_decision(callee, &operands, bindings);
            }
            let (carrier, instance) = if callee == &name("Nat.decEq") {
                ("Nat", false)
            } else if callee == &name("instDecidableEqNat") {
                ("Nat", true)
            } else if callee == &name("Bool.decEq") {
                ("Bool", false)
            } else if callee == &name("instDecidableEqBool") {
                ("Bool", true)
            } else {
                return Ok(None);
            };
            if !levels.is_empty() || operands.len() != 2 || self.csimp_target(callee)?.is_some() {
                return Ok(None);
            }
            self.checked_equality_decision_contract(carrier, instance)?;
            let result = if carrier == "Nat" {
                operands
                    .into_iter()
                    .fold(Expr::const_(name("Nat.beq"), vec![]), Expr::app)
            } else {
                self.bool_equality_value(operands[0].clone(), operands[1].clone())?
            };
            return self.restore_decision_bindings(result, bindings).map(Some);
        }
    }

    fn restore_decision_bindings(
        &mut self,
        mut result: Expr,
        bindings: Vec<(Name, Expr, Expr, bool)>,
    ) -> Result<Expr, IngressError> {
        for (name, type_, value, nondep) in bindings.into_iter().rev() {
            self.tick()?;
            result = Expr::let_e(name, type_, value, result, nondep);
        }
        Ok(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::level::Level;

    fn constant(spelling: &str) -> Expr {
        Expr::const_(name(spelling), vec![])
    }

    fn apply(spelling: &str, operands: impl IntoIterator<Item = Expr>) -> Expr {
        operands.into_iter().fold(constant(spelling), Expr::app)
    }

    #[test]
    fn equality_contract_reuse_keeps_dynamic_operands_within_linear_work_budget() {
        let env = environment("Nat", "");
        let mut prep = Preparation::new(
            &env,
            IngressLimits {
                max_nodes: 4096,
                ..IngressLimits::default()
            },
        );
        for ordinal in 0..256 {
            let left = nat::literal(ordinal);
            let right = nat::literal(ordinal + 1);
            let callee = if ordinal % 2 == 0 {
                "Nat.decEq"
            } else {
                "instDecidableEqNat"
            };
            assert_eq!(
                prep.equality_decision(
                    &constant("decide"),
                    &decide_args(apply(callee, [left.clone(), right.clone()])),
                )
                .unwrap(),
                Some(apply("Nat.beq", [left, right])),
            );
        }
        assert!(prep.visited < 4096);
        eprintln!(
            "256 canonical equality decisions: {} preparation visits",
            prep.visited
        );
    }

    #[test]
    fn equality_contract_cache_separates_carriers_and_instance_wrappers() {
        for (carrier, carrier_index, other) in [("Nat", 0, "Bool"), ("Bool", 1, "Nat")] {
            // The direct function is canonical but its instance wrapper is not.
            // Checking the first must not authorize the second, nor a different
            // carrier whose equality function was never installed here.
            let env = environment(carrier, &format!("instDecidableEq{carrier}"));
            let mut prep = Preparation::new(&env, IngressLimits::default());
            prep.checked_equality_decision_contract(carrier, false)
                .unwrap();
            let before = prep.visited;
            prep.checked_equality_decision_contract(carrier, false)
                .unwrap();
            assert_eq!(prep.visited - before, 1);
            assert!(
                prep.checked_equality_decision_contract(carrier, true)
                    .is_err()
            );
            assert!(
                prep.checked_equality_decision_contract(other, false)
                    .is_err()
            );
            assert_eq!(
                prep.specializations.equality_decisions_checked[carrier_index],
                [true, false]
            );
            assert_eq!(
                prep.specializations.equality_decisions_checked[1 - carrier_index],
                [false; 2]
            );
            assert!(
                prep.checked_equality_decision_contract("Unknown", false)
                    .is_err()
            );
        }
    }

    #[test]
    fn equality_contract_caches_only_complete_checks_and_never_bypasses_limits() {
        for (carrier, carrier_index) in [("Nat", 0), ("Bool", 1)] {
            for instance in [false, true] {
                let env = environment(carrier, "");
                let mut prep = Preparation::new(
                    &env,
                    IngressLimits {
                        max_nodes: 64,
                        ..IngressLimits::default()
                    },
                );
                assert!(matches!(
                    prep.checked_equality_decision_contract(carrier, instance),
                    Err(IngressError::ResourceLimit { .. })
                ));
                assert_eq!(
                    prep.specializations.equality_decisions_checked,
                    [[false; 2]; 2]
                );
                let spent = prep.visited;
                prep.limits = IngressLimits::default();
                prep.checked_equality_decision_contract(carrier, instance)
                    .unwrap();
                assert!(prep.visited > spent);
                assert!(
                    prep.specializations.equality_decisions_checked[carrier_index]
                        [usize::from(instance)]
                );

                let before = prep.visited;
                prep.checked_equality_decision_contract(carrier, instance)
                    .unwrap();
                assert_eq!(prep.visited - before, 1);
                prep.limits.max_nodes = prep.visited;
                assert!(matches!(
                    prep.checked_equality_decision_contract(carrier, instance),
                    Err(IngressError::ResourceLimit { .. })
                ));

                // Another preparation cannot inherit the successful read, even
                // when it borrows the same immutable environment.
                let mut fresh = Preparation::new(
                    &env,
                    IngressLimits {
                        max_nodes: 64,
                        ..IngressLimits::default()
                    },
                );
                assert!(
                    fresh
                        .checked_equality_decision_contract(carrier, instance)
                        .is_err()
                );
                assert_eq!(
                    fresh.specializations.equality_decisions_checked,
                    [[false; 2]; 2]
                );
                assert!(fresh.lambdas.is_empty() && fresh.constructors.is_empty());
            }
        }
    }

    #[test]
    fn decision_layout_does_not_depend_on_or_evaluate_the_proposition() {
        let env = environment("Nat", "");
        let mut prep = Preparation::new(&env, IngressLimits::default());
        let representative = apply("Decidable", [constant("True")]);
        for proposition in [
            constant("True"),
            constant("False"),
            Expr::bvar(0).unwrap(),
            apply("unevaluatedProposition", [nat::literal(17)]),
        ] {
            assert_eq!(
                prep.decision_representation(&constant("Decidable"), &[proposition])
                    .unwrap(),
                Some(representative.clone())
            );
        }
        assert!(prep.specializations.decision_family_checked);
        assert_eq!(
            prep.value_type(&apply("Decidable", [Expr::bvar(0).unwrap()]))
                .unwrap(),
            Some(ValueType::Constructor)
        );
    }

    #[test]
    fn decision_layout_refuses_replaced_authority_and_cannot_cache_a_failed_check() {
        for replaced in [
            "Decidable",
            "Decidable.isTrue",
            "Decidable.isFalse",
            "Decidable.rec",
            "True",
            "True.intro",
            "False",
            "Not",
            "Bool.false",
        ] {
            let env = environment("Nat", replaced);
            let mut prep = Preparation::new(&env, IngressLimits::default());
            for _ in 0..2 {
                assert!(
                    prep.decision_representation(&constant("Decidable"), &[constant("True")])
                        .is_err(),
                    "{replaced}"
                );
                assert!(!prep.specializations.decision_family_checked);
            }
            assert!(prep.constructors.is_empty());
        }
    }

    #[test]
    fn proof_alias_accepts_pinned_binder_and_hint_variations_but_not_other_changes() {
        let seed = environment("Nat", "");
        let ConstantInfo::Defn(expected) = seed.find(&name("Not")).unwrap() else {
            panic!("the canonical proof alias is a definition");
        };
        let prop = Expr::sort(Level::zero());
        let mut imported = expected.clone();
        imported.base.type_ =
            Expr::forall_e(name("a"), prop.clone(), prop.clone(), BinderInfo::Default);
        imported.value = Expr::lam(
            name("a"),
            prop.clone(),
            Expr::forall_e(
                name("a._@._internal._hyg.0"),
                Expr::bvar(0).unwrap(),
                constant("False"),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        imported.hints = fln_env::constants::ReducibilityHints::Regular(1);
        assert_ne!(imported, *expected);

        let with_not = |definition: &DefinitionVal| {
            seed.constants()
                .fold(Environment::new(), |environment, (n, info)| {
                    let info = if n == &name("Not") {
                        ConstantInfo::Defn(definition.clone())
                    } else {
                        info.clone()
                    };
                    environment.add_decl(info).unwrap()
                })
        };
        let admitted = with_not(&imported);
        let mut preparation = Preparation::new(&admitted, IngressLimits::default());
        assert_eq!(
            preparation
                .decision_representation(&constant("Decidable"), &[constant("True")])
                .unwrap(),
            Some(apply("Decidable", [constant("True")]))
        );
        assert_eq!(
            preparation
                .equality_decision(
                    &constant("decide"),
                    &decide_args(apply("Nat.decEq", [nat::literal(3), nat::literal(4)])),
                )
                .unwrap(),
            Some(apply("Nat.beq", [nat::literal(3), nat::literal(4)]))
        );
        assert_eq!(
            admitted.find(&name("Not")),
            Some(&ConstantInfo::Defn(imported.clone()))
        );

        let mut wrong_body = imported.clone();
        wrong_body.value = Expr::lam(
            name("a"),
            prop.clone(),
            constant("True"),
            BinderInfo::Default,
        );
        let mut wrong_type = imported.clone();
        wrong_type.base.type_ = Expr::forall_e(
            name("a"),
            Expr::sort(Level::one()),
            prop,
            BinderInfo::Default,
        );
        let mut wrong_levels = imported.clone();
        wrong_levels.base.level_params.push(name("u"));
        let mut unsafe_alias = imported.clone();
        unsafe_alias.safety = fln_env::constants::DefinitionSafety::Unsafe;
        let mut wrong_group = imported;
        wrong_group.all.push(name("other"));
        for altered in [
            wrong_body,
            wrong_type,
            wrong_levels,
            unsafe_alias,
            wrong_group,
        ] {
            let environment = with_not(&altered);
            let mut preparation = Preparation::new(&environment, IngressLimits::default());
            assert!(
                preparation
                    .decision_representation(&constant("Decidable"), &[constant("True")])
                    .is_err()
            );
            assert!(!preparation.specializations.decision_family_checked);
        }
    }

    #[test]
    fn decision_layout_retains_arity_and_work_limits() {
        let env = environment("Nat", "");
        let mut prep = Preparation::new(&env, IngressLimits::default());
        for (head, args) in [
            (constant("Decidable"), vec![]),
            (
                constant("Decidable"),
                vec![constant("True"), constant("False")],
            ),
            (
                Expr::const_(name("Decidable"), vec![Level::zero()]),
                vec![constant("True")],
            ),
            (constant("userDecision"), vec![constant("True")]),
        ] {
            assert_eq!(prep.decision_representation(&head, &args).unwrap(), None);
        }
        assert!(!prep.specializations.decision_family_checked);
        let mut prep = Preparation::new(
            &env,
            IngressLimits {
                max_nodes: 1,
                ..IngressLimits::default()
            },
        );
        assert!(matches!(
            prep.decision_representation(&constant("Decidable"), &[constant("True")]),
            Err(IngressError::ResourceLimit { .. })
        ));
        assert!(!prep.specializations.decision_family_checked);
    }

    // Deliberately install unchecked metadata here to exercise the authority
    // guard itself. Public source ingress still requires both checking engines.
    fn environment(carrier: &str, replaced: &str) -> Environment {
        let mut environment = Environment::new();
        for declaration in fln_elab::seed::source_seed_declarations() {
            match declaration {
                Declaration::Axiom(mut value)
                    if required_decision_name(&value.base.name, carrier, true) =>
                {
                    if value.base.name == name(replaced) {
                        value.is_unsafe = !value.is_unsafe;
                    }
                    environment = environment.add_decl(ConstantInfo::Axiom(value)).unwrap();
                }
                Declaration::Defn(mut value)
                    if required_decision_name(&value.base.name, carrier, true) =>
                {
                    if value.base.name == name(replaced) {
                        value.value = constant("Bool.false");
                    }
                    environment = environment.add_decl(ConstantInfo::Defn(value)).unwrap();
                }
                Declaration::Inductive(block)
                    if block
                        .types
                        .iter()
                        .any(|family| required_decision_name(&family.base.name, carrier, true)) =>
                {
                    for mut value in block.types {
                        if value.base.name == name(replaced) {
                            value.num_indices += 1;
                        }
                        environment = environment.add_decl(ConstantInfo::Induct(value)).unwrap();
                    }
                    for mut value in block.ctors {
                        if value.base.name == name(replaced) {
                            value.num_fields += 1;
                        }
                        environment = environment.add_decl(ConstantInfo::Ctor(value)).unwrap();
                    }
                    for mut value in block.recursors {
                        if value.base.name == name(replaced) {
                            value.num_minors += 1;
                        }
                        environment = environment.add_decl(ConstantInfo::Rec(value)).unwrap();
                    }
                }
                _ => {}
            }
        }
        environment
    }

    fn decide_args(decision: Expr) -> [Expr; 2] {
        // The proposition is static and has already been checked. Its exact
        // syntax may be altered by earlier proof/type erasure.
        [constant("Bool.false"), decision]
    }

    #[test]
    fn seed_decision_adapter_respects_executable_overrides_and_retries_after_exhaustion() {
        let requested = name("Nat.decEq");
        let target = name("_fln_runtime_nat_decEq");
        let ordinary = |mut prep: Preparation<'_>| {
            assert_eq!(
                prep.native_natural_decision_target(&requested).unwrap(),
                None
            );
            assert!(prep.text_decisions.natural_primitives[0].is_none());
            assert!(!prep.has_private_callable(&target));
            assert!(!prep.specializations.equality_decisions_checked[0][0]);
        };
        for changed in ["Nat.decEq", "Nat.rec", "Decidable.isTrue", "Decidable.rec"] {
            ordinary(Preparation::new(
                &environment("Nat", changed),
                IngressLimits::default(),
            ));
        }
        let env = environment("Nat", "");
        let initializers = BTreeSet::from([name("Nat.rec")]);
        ordinary(
            Preparation::new(&env, IngressLimits::default())
                .with_runtime_initializers(&initializers),
        );
        let tagged = fln_elab::noncomputable::register(&env, &requested).unwrap();
        ordinary(Preparation::new(&tagged, IngressLimits::default()));
        let ConstantInfo::Defn(mut replacement) = env.find(&requested).unwrap().clone() else {
            unreachable!();
        };
        replacement.base.name = name("alternateDecision");
        replacement.all = vec![replacement.base.name.clone()];
        let extended = env.add_decl(ConstantInfo::Defn(replacement)).unwrap();
        let changed =
            fln_elab::implemented_by::register(&extended, &requested, &name("alternateDecision"))
                .unwrap();
        ordinary(Preparation::new(&changed, IngressLimits::default()));

        let mut prep = Preparation::new(
            &env,
            IngressLimits {
                max_nodes: 64,
                ..IngressLimits::default()
            },
        );
        assert!(matches!(
            prep.native_natural_decision_target(&requested),
            Err(IngressError::ResourceLimit {
                resource: IngressResource::Nodes,
                ..
            })
        ));
        assert!(prep.text_decisions.natural_primitives[0].is_none());
        assert!(!prep.has_private_callable(&target));
        prep.limits = IngressLimits::default();
        assert_eq!(
            prep.native_natural_decision_target(&requested).unwrap(),
            Some(target)
        );
        assert!(prep.text_decisions.natural_primitives[0].is_some());
    }

    #[test]
    fn nat_decision_requires_definitions_and_every_canonical_family_dependency() {
        let decision = apply("instDecidableEqNat", [nat::literal(3), nat::literal(4)]);
        for replaced in [
            "decide",
            "Nat.decEq",
            "instDecidableEqNat",
            "Nat.beq",
            "Nat",
            "Nat.succ",
            "Nat.rec",
            "Bool",
            "Bool.true",
            "Bool.rec",
            "Eq",
            "Eq.refl",
            "Eq.rec",
            "Decidable",
            "Decidable.isTrue",
            "Decidable.rec",
            "False",
            "True",
            "Not",
        ] {
            let environment = environment("Nat", replaced);
            assert!(
                Preparation::new(&environment, IngressLimits::default())
                    .equality_decision(&constant("decide"), &decide_args(decision.clone()))
                    .is_err(),
                "replaced dependency {replaced} was accepted"
            );
        }
        let environment = environment("Nat", "");
        for callee in ["Nat.decEq", "instDecidableEqNat"] {
            let actual = Preparation::new(&environment, IngressLimits::default())
                .equality_decision(
                    &constant("decide"),
                    &decide_args(apply(callee, [nat::literal(3), nat::literal(4)])),
                )
                .unwrap();
            assert_eq!(
                actual,
                Some(apply("Nat.beq", [nat::literal(3), nat::literal(4)]))
            );
        }
    }

    #[test]
    fn bool_decision_requires_the_canonical_bool_equality_contract() {
        let decision = apply(
            "instDecidableEqBool",
            [constant("Bool.true"), constant("Bool.false")],
        );
        for replaced in [
            "decide",
            "Bool.decEq",
            "instDecidableEqBool",
            "Bool",
            "Bool.true",
            "Bool.rec",
            "Eq",
            "Eq.refl",
            "Eq.rec",
            "Decidable",
            "Decidable.isTrue",
            "Decidable.rec",
            "False",
            "True",
            "Not",
        ] {
            let environment = environment("Bool", replaced);
            assert!(
                Preparation::new(&environment, IngressLimits::default())
                    .equality_decision(&constant("decide"), &decide_args(decision.clone()))
                    .is_err(),
                "replaced dependency {replaced} was accepted"
            );
        }
        let environment = environment("Bool", "");
        for callee in ["Bool.decEq", "instDecidableEqBool"] {
            let actual = Preparation::new(&environment, IngressLimits::default())
                .equality_decision(
                    &constant("decide"),
                    &decide_args(apply(
                        callee,
                        [constant("Bool.true"), constant("Bool.false")],
                    )),
                )
                .unwrap()
                .expect("canonical Boolean equality lowers");
            let ExprNode::LetE {
                type_, value, body, ..
            } = actual.node()
            else {
                panic!("left Boolean operand must be strict");
            };
            assert_eq!(*type_, constant("Bool"));
            assert_eq!(*value, constant("Bool.true"));
            let ExprNode::LetE {
                type_, value, body, ..
            } = body.node()
            else {
                panic!("right Boolean operand must be strict");
            };
            assert_eq!(*type_, constant("Bool"));
            assert_eq!(*value, constant("Bool.false"));
            assert!(matches!(body.node(), ExprNode::App { .. }));
        }
    }

    #[test]
    fn decision_lambda_wrappers_keep_strict_operands_once_and_in_scope() {
        let environment = environment("Nat", "");
        let variable = |index| Expr::bvar(index).unwrap();
        let lambda = Expr::lam(
            name("a"),
            constant("Nat"),
            Expr::lam(
                name("b"),
                constant("Nat"),
                apply("Nat.decEq", [variable(1), variable(0)]),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        let left = apply("Nat.add", [variable(0), nat::literal(3)]);
        let right = apply("Nat.add", [variable(1), nat::literal(4)]);
        let decision = Expr::app(Expr::app(lambda, left.clone()), right);
        let actual = Preparation::new(&environment, IngressLimits::default())
            .equality_decision(&constant("decide"), &decide_args(decision))
            .unwrap();
        let expected = Expr::let_e(
            name("a"),
            constant("Nat"),
            left,
            Expr::let_e(
                name("b"),
                constant("Nat"),
                apply("Nat.add", [variable(2), nat::literal(4)]),
                apply("Nat.beq", [variable(1), variable(0)]),
                false,
            ),
            false,
        );
        assert_eq!(actual, Some(expected));
    }

    #[test]
    fn unrelated_decisions_remain_ordinary_source_and_budget_stops_are_typed() {
        let environment = environment("Nat", "");
        let mut preparation = Preparation::new(&environment, IngressLimits::default());
        assert_eq!(
            preparation
                .equality_decision(
                    &constant("decide"),
                    &decide_args(constant("instDecidableTrue")),
                )
                .unwrap(),
            None
        );
        assert_eq!(
            preparation
                .equality_decision(
                    &constant("decide"),
                    &decide_args(Expr::app(
                        Expr::app(
                            Expr::const_(name("Nat.decEq"), vec![Level::one()]),
                            nat::literal(0),
                        ),
                        nat::literal(0),
                    )),
                )
                .unwrap(),
            None
        );
        let limits = IngressLimits {
            max_nodes: 0,
            ..IngressLimits::default()
        };
        assert!(matches!(
            Preparation::new(&environment, limits).equality_decision(
                &constant("decide"),
                &decide_args(apply("Nat.decEq", [nat::literal(0), nat::literal(0)])),
            ),
            Err(IngressError::ResourceLimit {
                resource: IngressResource::Nodes,
                ..
            })
        ));
    }
}
