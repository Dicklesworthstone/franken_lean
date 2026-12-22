//! Constructor equality reasoning using only admitted recursors and Eq.rec.
//!
//! A field selector maps every other constructor to the actual left field as
//! a fallback. A discriminator maps the left constructor to T -> T and the
//! right constructor to T. Transporting identity along the supplied equality
//! then proves T. No no-confusion axiom, guessed equality, or checking shortcut
//! is introduced. Proof-valued families are deliberately excluded.
use super::decision::{apps, constant};
use super::*;
use fln_env::constants::{ConstantInfo, InductiveVal, RecursorVal};
use std::collections::HashSet;

struct Family {
    type_: Expr,
    family: InductiveVal,
    recursor: RecursorVal,
    levels: Vec<Level>,
    parameters: Vec<Expr>,
    indices: Vec<Expr>,
}
struct Constructor {
    name: Name,
    fields: Vec<Typed>,
}
enum Selection<'a> {
    Empty,
    Field {
        ctor: &'a Name,
        index: usize,
        fallback: &'a Expr,
    },
    FieldType {
        ctor: &'a Name,
        index: usize,
        fallback: &'a Expr,
    },
    Tag {
        ctor: &'a Name,
        selected: &'a Expr,
        other: &'a Expr,
    },
}

impl Context {
    fn equality_spine(&mut self, term: &Expr) -> Result<(Expr, Vec<Expr>), NatDefinitionElabError> {
        let mut head = self.whnf(term)?;
        let mut arguments = Vec::new();
        loop {
            self.tick()?;
            match head.node() {
                ExprNode::MData { expr, .. } => head = expr.clone(),
                ExprNode::App { f, a } => {
                    arguments.push(a.clone());
                    head = f.clone();
                }
                _ => break,
            }
        }
        arguments.reverse();
        Ok((head, arguments))
    }

    fn reasoning_family(
        &mut self,
        alpha: &Expr,
        data_only: bool,
    ) -> Result<Option<Family>, NatDefinitionElabError> {
        let type_ = self.whnf(alpha)?;
        let (head, mut arguments) = self.equality_spine(&type_)?;
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Induct(family)) = self.txn.env.find(name).cloned() else {
            return Ok(None);
        };
        if family.is_unsafe
            || family.is_reflexive
            || family.num_nested != 0
            || family.all != [name.clone()]
            || levels.len() != family.base.level_params.len()
            || arguments.len() != family.num_params as usize + family.num_indices as usize
        {
            return Ok(None);
        }
        let Some(sort) = self.known_type(&type_)? else {
            return Ok(None);
        };
        if data_only
            && self.sort_level(&Typed {
                value: type_.clone(),
                type_: sort,
            })? == Level::zero()
        {
            return Ok(None);
        }
        let Some(ConstantInfo::Rec(recursor)) =
            self.txn.env.find(&Name::str(name.clone(), "rec")).cloned()
        else {
            return Ok(None);
        };
        // Selecting a type through a proof-only eliminator is not permissible.
        if recursor.is_unsafe
            || recursor.all != family.all
            || recursor.num_motives != 1
            || recursor.num_params != family.num_params
            || recursor.num_indices != family.num_indices
            || recursor.num_minors as usize != family.ctors.len()
            || recursor.rules.len() != family.ctors.len()
            || recursor.base.level_params.len() != levels.len() + 1
            || recursor.base.level_params[1..] != family.base.level_params
        {
            return Ok(None);
        }
        let indices = arguments.split_off(family.num_params as usize);
        Ok(Some(Family {
            type_,
            family,
            recursor,
            levels: levels.clone(),
            parameters: arguments,
            indices,
        }))
    }

    /// Open exactly one expected binder under a fresh identity. Result-function
    /// binders must not be mistaken for constructor fields or recursor hypotheses.
    fn equality_open(&mut self, type_: &mut Expr) -> Result<LocalDecl, NatDefinitionElabError> {
        let exposed = self.whnf(type_)?;
        let ExprNode::ForallE {
            binder_type,
            body,
            binder_info,
            ..
        } = exposed.node()
        else {
            return Err(error(TacticError::ConstructorEquality));
        };
        let mut local = self.equality_local(binder_type.clone())?;
        local.binder_info = *binder_info;
        local.index = self.txn.lctx.len();
        eliminate::add_local(&mut self.txn.lctx, &local);
        *type_ = self.substitute(body, &Expr::fvar(local.id.clone()))?;
        Ok(local)
    }

    fn equality_apply(
        &mut self,
        function: Typed,
        value: Expr,
    ) -> Result<Typed, NatDefinitionElabError> {
        let type_ = self.whnf(&function.type_)?;
        let ExprNode::ForallE { body, .. } = type_.node() else {
            return Err(error(TacticError::ConstructorEquality));
        };
        Ok(Typed {
            type_: self.substitute(body, &value)?,
            value: Expr::app(function.value, value),
        })
    }

    fn equality_constructor(
        &mut self,
        term: &Expr,
        family: &Family,
    ) -> Result<Option<Constructor>, NatDefinitionElabError> {
        let (mut head, mut arguments) = self.equality_spine(term)?;
        if let ExprNode::Lit {
            literal: Literal::Nat(n),
        } = head.node()
            && arguments.is_empty()
            && family.family.base.name == Name::from_components(["Nat"])
            && family.levels.is_empty()
            && family.parameters.is_empty()
            && family.indices.is_empty()
        {
            if n.limbs_le().is_empty() {
                head = Expr::const_(Name::from_components(["Nat", "zero"]), Vec::new());
            } else {
                for _ in n.limbs_le() {
                    self.tick()?;
                }
                let previous = fln_bignum::nat::BigNatView::from_limbs_le(n.limbs_le())
                    .sub(fln_bignum::nat::BigNatView::from_limbs_le(&[1]));
                arguments.push(Expr::lit(Literal::Nat(
                    fln_bignum::interop::literal_from_bignat(&previous),
                )));
                head = Expr::const_(Name::from_components(["Nat", "succ"]), Vec::new());
            }
        }
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Ctor(ctor)) = self.txn.env.find(name).cloned() else {
            return Ok(None);
        };
        if ctor.is_unsafe
            || ctor.induct != family.family.base.name
            || !family.family.ctors.contains(name)
            || ctor.num_params != family.family.num_params
            || levels.len() != family.levels.len()
            || !levels
                .iter()
                .zip(&family.levels)
                .all(|(a, b)| a.is_equiv(b))
            || arguments.len() != ctor.num_params as usize + ctor.num_fields as usize
        {
            return Ok(None);
        }
        let mut type_ =
            self.instantiate_params(&ctor.base.type_, &ctor.base.level_params, levels)?;
        let mut fields = Vec::new();
        for (i, value) in arguments.into_iter().enumerate() {
            let exposed = self.whnf(&type_)?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = exposed.node()
            else {
                return Ok(None);
            };
            if i >= ctor.num_params as usize {
                fields.push(Typed {
                    value: value.clone(),
                    type_: binder_type.clone(),
                });
            }
            type_ = self.substitute(body, &value)?;
        }
        Ok(Some(Constructor {
            name: name.clone(),
            fields,
        }))
    }

    /// Build an index-generalized recursor function returning a fixed codomain.
    /// Only a selector whose chosen field really has that fixed type is usable;
    /// dependencies on other constructor fields are never silently erased.
    fn equality_selector(
        &mut self,
        family: &Family,
        codomain: &Expr,
        selection: Selection<'_>,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        Ok(self
            .equality_selector_general(family, codomain, selection, None)?
            .map(|function| family.indices.iter().cloned().fold(function, Expr::app)))
    }

    /// Return a selector still generalized over its indices. The value selector
    /// can use a separately constructed type selector as its dependent motive.
    fn equality_selector_general(
        &mut self,
        family: &Family,
        codomain: &Expr,
        selection: Selection<'_>,
        motive: Option<Expr>,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let saved = self.txn.lctx.clone();
        let result = self.equality_selector_inner(family, codomain, selection, motive);
        self.txn.lctx = saved;
        result
    }

    fn equality_selector_inner(
        &mut self,
        family: &Family,
        codomain: &Expr,
        selection: Selection<'_>,
        dependent_motive: Option<Expr>,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let Some(type_) = self.known_type(codomain)? else {
            return Ok(None);
        };
        let universe = self.sort_level(&Typed {
            value: codomain.clone(),
            type_,
        })?;
        let mut levels = vec![universe];
        levels.extend(family.levels.iter().cloned());
        let rec = &family.recursor;
        let mut function = Typed {
            value: Expr::const_(rec.base.name.clone(), levels.clone()),
            type_: self.instantiate_params(&rec.base.type_, &rec.base.level_params, &levels)?,
        };
        for param in &family.parameters {
            function = self.equality_apply(function, param.clone())?;
        }
        let ty = self.whnf(&function.type_)?;
        let ExprNode::ForallE { binder_type, .. } = ty.node() else {
            return Ok(None);
        };
        let saved = self.txn.lctx.clone();
        let motive = if let Some(motive) = dependent_motive {
            motive
        } else {
            let mut motive_type = binder_type.clone();
            let mut binders = Vec::new();
            for _ in 0..=family.family.num_indices {
                binders.push(self.equality_open(&mut motive_type)?);
            }
            let mut motive = codomain.clone();
            for binder in binders.iter().rev() {
                motive = self.close_equality_binder(binder, motive, true)?;
            }
            motive
        };
        self.txn.lctx = saved.clone();
        function = self.equality_apply(function, motive)?;
        let mut seen = HashSet::new();
        for rule in &rec.rules {
            self.tick()?;
            if !family.family.ctors.contains(&rule.ctor) || !seen.insert(rule.ctor.clone()) {
                return Ok(None);
            }
            let Some(ConstantInfo::Ctor(ctor)) = self.txn.env.find(&rule.ctor).cloned() else {
                return Ok(None);
            };
            if ctor.is_unsafe
                || ctor.induct != family.family.base.name
                || ctor.num_fields != rule.nfields
            {
                return Ok(None);
            }
            self.txn.lctx = saved.clone();
            let ty = self.whnf(&function.type_)?;
            let ExprNode::ForallE { binder_type, .. } = ty.node() else {
                return Ok(None);
            };
            let mut minor_type = binder_type.clone();
            let mut binders = Vec::new();
            let mut recursive = 0;
            for recursive_field in self.constructor_recursive_fields(&ctor)? {
                let field = self.equality_open(&mut minor_type)?;
                if recursive_field {
                    recursive += 1;
                }
                binders.push(field);
            }
            let value = match &selection {
                Selection::Empty => return Ok(None),
                Selection::Field { ctor, index, .. } if *ctor == &rule.ctor => {
                    let Some(field) = binders.get(*index) else {
                        return Ok(None);
                    };
                    Expr::fvar(field.id.clone())
                }
                Selection::FieldType { ctor, index, .. } if *ctor == &rule.ctor => {
                    let Some(field) = binders.get(*index) else {
                        return Ok(None);
                    };
                    field.type_.clone()
                }
                Selection::Field { fallback, .. } | Selection::FieldType { fallback, .. } => {
                    (*fallback).clone()
                }
                Selection::Tag {
                    ctor,
                    selected,
                    other,
                } => {
                    if *ctor == &rule.ctor {
                        (*selected).clone()
                    } else {
                        (*other).clone()
                    }
                }
            };
            for _ in 0..recursive {
                binders.push(self.equality_open(&mut minor_type)?);
            }
            // Compare only after opening the hypotheses: the minor result can
            // be a computation of the type selector on this constructor.
            let Some(actual_type) = self.known_type(&value)? else {
                return Ok(None);
            };
            let actual_type = self.whnf(&actual_type)?;
            let expected_type = self.whnf(&minor_type)?;
            if !self.proof_types_match_default(&actual_type, &expected_type)? {
                return Ok(None);
            }
            let mut minor = value;
            for binder in binders.iter().rev() {
                minor = self.close_equality_binder(binder, minor, true)?;
            }
            self.txn.lctx = saved.clone();
            function = self.equality_apply(function, minor)?;
        }
        Ok(Some(function.value))
    }

    /// Transport a supplied proof, not a fabricated equality, through a type
    /// family. The equality witness binder stays explicit even when unused.
    pub(super) fn equality_transport(
        &mut self,
        equality: &Typed,
        codomain: &Expr,
        base: Expr,
        universe: Level,
    ) -> Result<Expr, NatDefinitionElabError> {
        let target = self.whnf(&equality.type_)?;
        let (level, alpha, left, right) =
            equality_target(&target).ok_or_else(|| error(TacticError::ExpectedEquality))?;
        let endpoint = self.equality_local(alpha.clone())?;
        let witness = self.equality_local(equality::equation(
            level.clone(),
            alpha.clone(),
            left.clone(),
            Expr::fvar(endpoint.id.clone()),
        ))?;
        let result = Expr::app(codomain.clone(), Expr::fvar(endpoint.id.clone()));
        let result = self.close_equality_binder(&witness, result, true)?;
        let motive = self.close_equality_binder(&endpoint, result, true)?;
        Ok([alpha, left, motive, base, right, equality.value.clone()]
            .into_iter()
            .fold(
                Expr::const_(Name::from_components(["Eq", "rec"]), vec![universe, level]),
                Expr::app,
            ))
    }

    fn constructor_clash(
        &mut self,
        equality: &Typed,
        family: &Family,
        right: &Name,
        target: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let Some(type_) = self.known_type(target)? else {
            return Ok(None);
        };
        let universe = self.sort_level(&Typed {
            value: target.clone(),
            type_,
        })?;
        let empty_target = if !universe.is_zero() && self.has_empty_proposition_seed()? {
            Some((target.clone(), universe.clone()))
        } else {
            None
        };
        let (target, universe) = if empty_target.is_some() {
            (
                Expr::const_(Name::from_components(["False"]), vec![]),
                Level::zero(),
            )
        } else {
            (target.clone(), universe)
        };
        let local = self.equality_local(target.clone())?;
        let identity_type = self.close_equality_binder(&local, target.clone(), false)?;
        let identity = self.close_equality_binder(&local, Expr::fvar(local.id.clone()), true)?;
        let Some(selector) = self.equality_selector(
            family,
            &Expr::sort(universe.clone()),
            Selection::Tag {
                ctor: right,
                selected: &target,
                other: &identity_type,
            },
        )?
        else {
            return Ok(None);
        };
        let mut proof = self.equality_transport(equality, &selector, identity, universe)?;
        if let Some((target, universe)) = empty_target {
            let empty =
                self.equality_local(Expr::const_(Name::from_components(["False"]), vec![]))?;
            let motive = self.close_equality_binder(&empty, target, true)?;
            proof = [motive, proof].into_iter().fold(
                Expr::const_(Name::from_components(["False", "rec"]), vec![universe]),
                Expr::app,
            );
        }
        Ok(Some(proof))
    }

    fn constructor_field_equality(
        &mut self,
        equality: &Typed,
        family: &Family,
        left: &Constructor,
        right: &Constructor,
        index: usize,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let field = &left.fields[index];
        let other = &right.fields[index];
        if !self.proof_types_match_default(&field.type_, &other.type_)? {
            return self.dependent_constructor_field_equality(equality, family, left, right, index);
        }
        let Some(selector) = self.equality_selector(
            family,
            &field.type_,
            Selection::Field {
                ctor: &left.name,
                index,
                fallback: &field.value,
            },
        )?
        else {
            let Some(mut derived) =
                self.dependent_constructor_field_equality(equality, family, left, right, index)?
            else {
                return Ok(None);
            };
            // The domains were checked convertible above. Eq's admitted K rule
            // makes this cast the identity; keep its evidence in the value and
            // expose the useful homogeneous equation to later tactics.
            let Some(type_) = self.known_type(&field.type_)? else {
                return Ok(None);
            };
            let level = self.sort_level(&Typed {
                value: field.type_.clone(),
                type_,
            })?;
            derived.type_ = equality::equation(
                level,
                field.type_.clone(),
                field.value.clone(),
                other.value.clone(),
            );
            return Ok(Some(derived));
        };
        let Some(type_) = self.known_type(&field.type_)? else {
            return Ok(None);
        };
        let universe = self.sort_level(&Typed {
            value: field.type_.clone(),
            type_,
        })?;
        let endpoint = self.equality_local(family.type_.clone())?;
        let equation = equality::equation(
            universe.clone(),
            field.type_.clone(),
            field.value.clone(),
            Expr::app(selector, Expr::fvar(endpoint.id.clone())),
        );
        let motive = self.close_equality_binder(&endpoint, equation, true)?;
        let base =
            equality::reflexivity(universe.clone(), field.type_.clone(), field.value.clone());
        Ok(Some(Typed {
            value: self.equality_transport(equality, &motive, base, Level::zero())?,
            type_: equality::equation(
                universe,
                field.type_.clone(),
                field.value.clone(),
                other.value.clone(),
            ),
        }))
    }

    /// Congruence under a nondependent function, retaining the supplied evidence.
    pub(super) fn selector_congruence(
        &mut self,
        equality: &Typed,
        codomain: &Expr,
        universe: &Level,
        selector: &Expr,
    ) -> Result<Typed, NatDefinitionElabError> {
        let type_ = self.whnf(&equality.type_)?;
        let (_, alpha, left, right) =
            equality_target(&type_).ok_or_else(|| error(TacticError::ExpectedEquality))?;
        let selected_left = Expr::app(selector.clone(), left);
        let selected_right = Expr::app(selector.clone(), right);
        let endpoint = self.equality_local(alpha)?;
        let result = equality::equation(
            universe.clone(),
            codomain.clone(),
            selected_left.clone(),
            Expr::app(selector.clone(), Expr::fvar(endpoint.id.clone())),
        );
        let motive = self.close_equality_binder(&endpoint, result, true)?;
        let base = equality::reflexivity(universe.clone(), codomain.clone(), selected_left.clone());
        Ok(Typed {
            value: self.equality_transport(equality, &motive, base, Level::zero())?,
            type_: equality::equation(
                universe.clone(),
                codomain.clone(),
                selected_left,
                selected_right,
            ),
        })
    }

    /// Cast through an equality of types using the identity type family. This
    /// is an ordinary Eq.rec, including its actual type-equality evidence.
    fn cast_constructor_field(
        &mut self,
        type_equality: &Typed,
        value: Expr,
        universe: &Level,
    ) -> Result<Expr, NatDefinitionElabError> {
        let type_local = self.equality_local(Expr::sort(universe.clone()))?;
        let motive =
            self.close_equality_binder(&type_local, Expr::fvar(type_local.id.clone()), true)?;
        self.equality_transport(type_equality, &motive, value, universe.clone())
    }

    /// A dependent field cannot be extracted with a constant-codomain selector.
    /// Instead construct a type selector D and a value selector d : (x : F) -> D x.
    /// Equality induction gives cast (congrArg D h) (d left) = d right. The cast
    /// remains in the hypothesis unless checked conversion can eliminate it;
    /// in particular, values of unrelated types are never compared directly.
    fn dependent_constructor_field_equality(
        &mut self,
        equality: &Typed,
        family: &Family,
        left: &Constructor,
        right: &Constructor,
        index: usize,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let field = &left.fields[index];
        let other = &right.fields[index];
        let Some(type_) = self.known_type(&field.type_)? else {
            return Ok(None);
        };
        let universe = self.sort_level(&Typed {
            value: field.type_.clone(),
            type_,
        })?;
        if universe == Level::zero() {
            return Ok(None);
        }
        let Some(type_) = self.known_type(&other.type_)? else {
            return Ok(None);
        };
        if self.sort_level(&Typed {
            value: other.type_.clone(),
            type_,
        })? != universe
        {
            return Ok(None);
        }
        let sort = Expr::sort(universe.clone());
        let Some(general_type_selector) = self.equality_selector_general(
            family,
            &sort,
            Selection::FieldType {
                ctor: &left.name,
                index,
                fallback: &field.type_,
            },
            None,
        )?
        else {
            return Ok(None);
        };
        let Some(general_value_selector) = self.equality_selector_general(
            family,
            &field.type_,
            Selection::Field {
                ctor: &left.name,
                index,
                fallback: &field.value,
            },
            Some(general_type_selector.clone()),
        )?
        else {
            return Ok(None);
        };
        let type_selector = family
            .indices
            .iter()
            .cloned()
            .fold(general_type_selector, Expr::app);
        let value_selector = family
            .indices
            .iter()
            .cloned()
            .fold(general_value_selector, Expr::app);
        let target = self.whnf(&equality.type_)?;
        let (family_level, _, left_endpoint, right_endpoint) =
            equality_target(&target).ok_or_else(|| error(TacticError::ExpectedEquality))?;
        let endpoint = self.equality_local(family.type_.clone())?;
        let endpoint_value = Expr::fvar(endpoint.id.clone());
        let witness = self.equality_local(equality::equation(
            family_level.clone(),
            family.type_.clone(),
            left_endpoint.clone(),
            endpoint_value.clone(),
        ))?;
        let abstract_equality = Typed {
            value: Expr::fvar(witness.id.clone()),
            type_: witness.type_.clone(),
        };
        let sort_universe = universe
            .clone()
            .succ()
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        let type_equality =
            self.selector_congruence(&abstract_equality, &sort, &sort_universe, &type_selector)?;
        let selected_left = Expr::app(value_selector.clone(), left_endpoint.clone());
        let transported =
            self.cast_constructor_field(&type_equality, selected_left.clone(), &universe)?;
        let motive_result = equality::equation(
            universe.clone(),
            Expr::app(type_selector.clone(), endpoint_value.clone()),
            transported,
            Expr::app(value_selector.clone(), endpoint_value),
        );
        let motive = self.close_equality_binder(&witness, motive_result, true)?;
        let motive = self.close_equality_binder(&endpoint, motive, true)?;
        let base = equality::reflexivity(
            universe.clone(),
            Expr::app(type_selector.clone(), left_endpoint.clone()),
            selected_left.clone(),
        );
        let value = [
            family.type_.clone(),
            left_endpoint,
            motive,
            base,
            right_endpoint,
            equality.value.clone(),
        ]
        .into_iter()
        .fold(
            Expr::const_(
                Name::from_components(["Eq", "rec"]),
                vec![Level::zero(), family_level],
            ),
            Expr::app,
        );
        let actual_type_equality =
            self.selector_congruence(equality, &sort, &sort_universe, &type_selector)?;
        let transported =
            self.cast_constructor_field(&actual_type_equality, selected_left, &universe)?;
        Ok(Some(Typed {
            value,
            type_: equality::equation(
                universe,
                other.type_.clone(),
                transported,
                other.value.clone(),
            ),
        }))
    }

    pub(super) fn inject_proof_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        args: &[Syntax],
    ) -> Result<(), NatDefinitionElabError> {
        let [keyword, Syntax::Ident { val: name, .. }, names] = args else {
            return Err(error(TacticError::MalformedScript));
        };
        expect_atom(keyword, "injection", "constructor equality tactic")?;
        let with_names = expect_null_args(names, "injection with")?;
        let rows = match with_names {
            [] => &[][..],
            [with, names] => {
                expect_atom(with, "with", "injection names")?;
                expect_null_args(names, "injection names")?
            }
            _ => return Err(error(TacticError::MalformedScript)),
        };
        let mut names = Vec::new();
        let mut seen = HashSet::new();
        for row in rows {
            let name = match row {
                Syntax::Ident { val, .. } if seen.insert(val.clone()) => val.clone(),
                // `ident <|> hole`: a `_` is a `Term.hole`.
                Syntax::Node { kind, args, .. }
                    if kind == &parser_kind(&["Term", "hole"])
                        && matches!(args.as_slice(), [Syntax::Atom { val, .. }] if val == "_") =>
                {
                    Name::anonymous()
                }
                _ => return Err(error(TacticError::MalformedScript)),
            };
            names.push(name);
        }
        let work = proof.work.len();
        let before: HashSet<FVarId> = goal.lctx.decls().iter().map(|l| l.id.clone()).collect();
        self.inject_named_proof_goal(proof, goal, name, &names)?;
        // The pin's `evalInjection` ends with `tryAssumption` on the goal it leaves (vendored
        // src/Lean/Elab/Tactic/Injection.lean): any hypothesis, a new equation or an older
        // one, that proves it closes it, so a following tactic finds no goal. Only the tactic
        // does this; `cases` reaches the same injection (`Meta.injection`) without it.
        let left = (proof.work.len() > work)
            .then(|| proof.work.pop_if(|w| matches!(w, Work::Goal(_))))
            .flatten();
        if let Some(Work::Goal(child)) = left {
            self.txn.lctx = child.lctx.clone();
            // The pin's `noConfusion` makes no equation for a proof field, so its
            // `tryAssumption` cannot use one. This injection still makes them, unnamed; they
            // are kept out of the search.
            let mut proof_fields = HashSet::new();
            for local in child.lctx.decls() {
                if before.contains(&local.id) {
                    continue;
                }
                let type_ = self.whnf(&local.type_)?;
                if super::equality::proof_equation(&type_) {
                    proof_fields.insert(local.id.clone());
                }
            }
            match self.matching_assumption_except(&child, &proof_fields)? {
                Some(value) => self.close_proof_goal(child, value)?,
                None => proof.work.push(Work::Goal(child)),
            }
        }
        Ok(())
    }

    pub(super) fn inject_named_proof_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        name: &Name,
        names: &[Name],
    ) -> Result<(), NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        self.resolve_instances(false)?;
        self.flush(false)?;
        let local = goal
            .lctx
            .find_by_user_name(name)
            .cloned()
            .ok_or_else(|| error(TacticError::ConstructorEquality))?;
        self.inject_local_proof_goal(proof, goal, local, names)
    }

    /// `injections` (`Meta.injections`, vendored src/Lean/Meta/Tactic/Injection.lean:119-146):
    /// `injection` on each hypothesis in context order that is an equation (or a homogeneous
    /// `HEq`) whose sides are not both literals, the equations each makes tried next, at most
    /// five deep; one that fails, or whose continuation exhausts that depth, is undone and
    /// skipped. Then the pin's `tryAssumption` on the goal left (`evalInjections`). Names for the
    /// new equations are refused, typed: this engine's `injection` does not hand back the ones
    /// it leaves unused.
    pub(super) fn injections_proof_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        args: &[Syntax],
    ) -> Result<(), NatDefinitionElabError> {
        let [keyword, names] = args else {
            return Err(error(TacticError::MalformedScript));
        };
        expect_atom(keyword, "injections", "injections keyword")?;
        self.require_declared_tactic(&["Lean", "Parser", "Tactic", "injections"])?;
        if !expect_null_args(names, "injections names")?.is_empty() {
            return Err(error(TacticError::UnsupportedTactic(parser_kind(&[
                "Tactic",
                "injections",
            ]))));
        }
        self.txn.lctx = goal.lctx.clone();
        self.resolve_instances(false)?;
        self.flush(false)?;
        let locals: std::collections::VecDeque<FVarId> = goal
            .lctx
            .decls()
            .iter()
            .map(|local| local.id.clone())
            .collect();
        let Some(child) = self.injections_at(proof, goal, locals, 5, &HashSet::new())? else {
            return Ok(());
        };
        self.txn.lctx = child.lctx.clone();
        match self.matching_assumption(&child)? {
            Some(value) => self.close_proof_goal(child, value),
            None => {
                proof.work.push(Work::Goal(child));
                Ok(())
            }
        }
    }

    /// `Meta.injections.go`: the goal left, or `None` when an injection closed it.
    fn injections_at(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        mut locals: std::collections::VecDeque<FVarId>,
        depth: usize,
        forbidden: &HashSet<FVarId>,
    ) -> Result<Option<ProofGoal>, NatDefinitionElabError> {
        loop {
            self.tick()?;
            if depth == 0 {
                return Err(error(TacticError::InjectionsDepth));
            }
            let Some(id) = locals.pop_front() else {
                return Ok(Some(goal));
            };
            if forbidden.contains(&id) {
                continue;
            }
            let Some(local) = goal.lctx.find(&id).cloned() else {
                continue;
            };
            self.txn.lctx = goal.lctx.clone();
            if !self.injections_candidate(&local)? {
                continue;
            }
            let snapshot = (Box::new(self.clone()), proof.clone());
            let attempt = (|| {
                let before: HashSet<FVarId> = goal
                    .lctx
                    .decls()
                    .iter()
                    .map(|local| local.id.clone())
                    .collect();
                let height = proof.work.len();
                self.inject_local_proof_goal(proof, goal.clone(), local.clone(), &[])?;
                if proof.work.len() == height && self.txn.mvars.is_assigned(&goal.id) {
                    return Ok(None);
                }
                let Some(Work::Goal(child)) = proof.work.pop() else {
                    return Err(error(TacticError::MalformedScript));
                };
                let mut next: std::collections::VecDeque<FVarId> = child
                    .lctx
                    .decls()
                    .iter()
                    .filter(|local| !before.contains(&local.id))
                    .map(|local| local.id.clone())
                    .collect();
                next.extend(locals.iter().cloned());
                let mut forbidden = forbidden.clone();
                forbidden.insert(id.clone());
                self.injections_at(proof, child, next, depth - 1, &forbidden)
            })();
            match attempt {
                Ok(result) => return Ok(result),
                Err(problem)
                    if backtrack::recoverable(&problem)
                        || matches!(
                            &problem,
                            NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                                TacticError::InjectionsDepth
                            ))
                        ) =>
                {
                    let spent = self.txn.budget.heartbeats_consumed;
                    let aux_names = self.aux_names.take();
                    *self = *snapshot.0;
                    *proof = snapshot.1;
                    self.txn.budget.heartbeats_consumed = spent;
                    self.aux_names = aux_names;
                }
                Err(problem) => return Err(problem),
            }
        }
    }

    /// `matchEqHEq?` on `local`'s type, as written or in weak head normal form, with sides that
    /// are not both literals once in weak head normal form.
    fn injections_candidate(&mut self, local: &LocalDecl) -> Result<bool, NatDefinitionElabError> {
        let mut type_ = self.instantiate(&local.type_)?;
        for attempt in 0..2 {
            if attempt == 1 {
                type_ = self.whnf(&type_)?;
            }
            if let Some((_, _, left, right)) = equality_target(&type_) {
                return self.injections_sides_not_literals(&left, &right);
            }
            if let Some((_, alpha, left, beta, right)) =
                super::equality::heterogeneous_target(&type_)
            {
                if !self.proof_types_match_default(&alpha, &beta)? {
                    return Ok(false);
                }
                return self.injections_sides_not_literals(&left, &right);
            }
        }
        Ok(false)
    }

    fn injections_sides_not_literals(
        &mut self,
        left: &Expr,
        right: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        Ok(!(self.whnf_is_nat_literal(left)? && self.whnf_is_nat_literal(right)?))
    }

    /// Whether the pin's `whnf` makes `expr` a raw `Nat` literal: this engine's, then each
    /// `Nat.succ` of a literal folded as `reduceNat?` folds it (`isRawNatLit`).
    fn whnf_is_nat_literal(&mut self, expr: &Expr) -> Result<bool, NatDefinitionElabError> {
        let mut current = expr.clone();
        loop {
            self.tick()?;
            current = self.whnf(&current)?;
            match current.node() {
                ExprNode::Lit {
                    literal: fln_core::expr::Literal::Nat(_),
                } => return Ok(true),
                ExprNode::App { f, a }
                    if matches!(f.node(), ExprNode::Const { name, levels }
                    if name == &Name::from_components(["Nat", "succ"]) && levels.is_empty()) =>
                {
                    current = a.clone();
                }
                _ => return Ok(false),
            }
        }
    }

    pub(super) fn inject_local_proof_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        local: LocalDecl,
        names: &[Name],
    ) -> Result<(), NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        let equality = self
            .homogeneous_equality_evidence(&Typed {
                value: Expr::fvar(local.id),
                type_: local.type_,
            })?
            .ok_or_else(|| error(TacticError::ExpectedEquality))?;
        let type_ = equality.type_.clone();
        let (_, alpha, lhs, rhs) =
            equality_target(&type_).ok_or_else(|| error(TacticError::ExpectedEquality))?;
        let family = self
            .reasoning_family(&alpha, true)?
            .ok_or_else(|| error(TacticError::ConstructorEquality))?;
        let left = self
            .equality_constructor(&lhs, &family)?
            .ok_or_else(|| error(TacticError::ConstructorEquality))?;
        let right = self
            .equality_constructor(&rhs, &family)?
            .ok_or_else(|| error(TacticError::ConstructorEquality))?;
        if left.name != right.name {
            if !names.is_empty() {
                return Err(error(TacticError::ConstructorEquality));
            }
            let value = self
                .constructor_clash(&equality, &family, &right.name, &goal.target)?
                .ok_or_else(|| error(TacticError::ConstructorEquality))?;
            return self.close_proof_goal(goal, value);
        }
        // The pin's `injectionIntro` makes a field's `HEq` an `Eq` only when its two types
        // are definitionally equal (`heqToEq`, vendored src/Lean/Meta/Tactic/Subst.lean:122-138,
        // called at Injection.lean:88,92). Where they differ the equation stays an `HEq`,
        // which the dependent continuation provides; a cast equation instead would mention
        // `h`, so a later `subst` of its right-hand variable would be cyclic.
        for (field, other) in left.fields.iter().zip(&right.fields) {
            self.tick()?;
            if !self.proof_types_match_default(&field.type_, &other.type_)? {
                return self.inject_dependent_proof_goal(proof, goal, &equality, names);
            }
        }
        let mut equalities = Vec::new();
        for i in 0..left.fields.len() {
            self.tick()?;
            if let Some(equality) =
                self.constructor_field_equality(&equality, &family, &left, &right, i)?
            {
                equalities.push(equality);
            }
        }
        if equalities.len() < left.fields.len() {
            // A dependent field cannot in general be projected into one fixed
            // result type. Retain every field in constructor order by passing
            // typed heterogeneous equalities to a checked continuation instead.
            return self.inject_dependent_proof_goal(proof, goal, &equality, names);
        }
        if equalities.is_empty() {
            return Err(error(TacticError::ConstructorEquality));
        }
        // Names go, in order, to the equations the pin makes: never to a proof field's.
        let named = equalities
            .iter()
            .filter(|e| !super::equality::proof_equation(&e.type_))
            .count();
        if names.len() > named {
            return Err(error(TacticError::InjectionUnusedNames {
                unused: names[named..].to_vec(),
            }));
        }
        // The pin's `injectionCore` assigns the goal `noConfusion h ?new` and `injectionIntro`
        // then `intro`s each equation of `?new`'s target (vendored
        // src/Lean/Meta/Tactic/Injection.lean:52-56,82-95): every equation is an ordinary
        // hypothesis, never a local definition, and `?new` keeps the goal's tag. A `let` would
        // make `subst` zeta-reduce it (`evalSubst`, vendored
        // src/Lean/Elab/Tactic/BuiltinTactic.lean:481-491) instead of eliminating a variable.
        // So the equations are binders of a continuation the checked proofs are applied to.
        self.txn.lctx = goal.lctx.clone();
        let mut next = names.iter();
        let mut locals = Vec::new();
        let mut proofs = Vec::new();
        for equality in equalities {
            let mut local = self.equality_local(equality.type_)?;
            if !super::equality::proof_equation(&local.type_)
                && let Some(name) = next.next()
            {
                local.user_name = name.clone();
            }
            locals.push(local);
            proofs.push(equality.value);
        }
        let (hole, child) = self.injected_equations_goal(&goal, locals)?;
        proof
            .work
            .push(Work::Close(goal, proofs.into_iter().fold(hole, Expr::app)));
        proof.work.push(Work::Goal(child));
        Ok(())
    }
}

impl Context {
    /// Deriving reuses the same checked selector/transport proof as injection.
    /// The caller supplies an actual constructor equality and a bounded field
    /// index; a missing or dependent selector is never replaced with an axiom.
    pub(in crate::source) fn constructor_injection_evidence(
        &mut self,
        evidence: &Typed,
        index: usize,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let type_ = self.whnf(&evidence.type_)?;
        let Some((_, alpha, lhs, rhs)) = equality_target(&type_) else {
            return Ok(None);
        };
        let Some(family) = self.reasoning_family(&alpha, true)? else {
            return Ok(None);
        };
        let Some(left) = self.equality_constructor(&lhs, &family)? else {
            return Ok(None);
        };
        let Some(right) = self.equality_constructor(&rhs, &family)? else {
            return Ok(None);
        };
        if left.name != right.name || index >= left.fields.len() || index >= right.fields.len() {
            return Ok(None);
        }
        self.constructor_field_equality(evidence, &family, &left, &right, index)
    }

    /// A constructor clash is ordinary equality elimination into False.
    pub(in crate::source) fn constructor_clash_evidence(
        &mut self,
        evidence: &Typed,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let false_ = Expr::const_(Name::from_components(["False"]), Vec::new());
        Ok(self
            .refute_index_evidence(evidence, &false_)?
            .map(|value| Typed {
                value,
                type_: false_,
            }))
    }

    /// Only the generated index equation is considered here, not arbitrary
    /// assumptions in the user's context. Missing branches require explicit
    /// constructor/literal inconsistency in their retained equation premises.
    pub(super) fn refute_index_evidence(
        &mut self,
        evidence: &Typed,
        target: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let type_ = self.whnf(&evidence.type_)?;
        let Some((level, alpha, left, right)) = equality_target(&type_) else {
            return Ok(None);
        };
        let alpha = self.whnf(&alpha)?;
        let left = self.whnf(&left)?;
        let right = self.whnf(&right)?;
        // Preserve the actual proof as the recursor argument, but construct its
        // motive at reduced endpoints. In particular, literal comparison at the
        // reflexive base must stay closed even if the input was a local let.
        // Both kernels still check conversion from the proof's original type.
        let evidence = Typed {
            value: evidence.value.clone(),
            type_: equality::equation(level, alpha.clone(), left.clone(), right.clone()),
        };
        if let Some(term) = self.unequal_nat_literals(&evidence, &alpha, &left, &right, target)? {
            return Ok(Some(term));
        }
        if let Some(term) = self.refute_acyclic_nat(&evidence, &alpha, &left, &right, target)? {
            return Ok(Some(term));
        }
        let Some(family) = self.reasoning_family(&alpha, true)? else {
            return Ok(None);
        };
        let Some(left) = self.equality_constructor(&left, &family)? else {
            return Ok(None);
        };
        let Some(right) = self.equality_constructor(&right, &family)? else {
            return Ok(None);
        };
        if left.name == right.name {
            return Ok(None);
        }
        self.constructor_clash(&evidence, &family, &right.name, target)
    }

    pub(super) fn empty_evidence(
        &mut self,
        evidence: &Typed,
        target: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let Some(family) = self.reasoning_family(&evidence.type_, false)? else {
            return Ok(None);
        };
        if !family.family.ctors.is_empty() {
            return Ok(None);
        }
        // Indexed contradiction search can already have proved the False
        // subgoal requested by an outer elimination. Keep that proof intact.
        // The outer conversion to the caller's result still needs its recursor.
        if target == &evidence.type_
            && target == &Expr::const_(Name::from_components(["False"]), Vec::new())
        {
            return Ok(Some(evidence.value.clone()));
        }
        Ok(self
            .equality_selector(&family, target, Selection::Empty)?
            .map(|function| Expr::app(function, evidence.value.clone())))
    }

    /// Unequal compact literals use the already admitted Nat.beq computation,
    /// rather than peeling an astronomically large chain of successor nodes.
    /// The resulting Bool equality is justified by Eq.rec and checked conversion.
    fn unequal_nat_literals(
        &mut self,
        equality: &Typed,
        alpha: &Expr,
        left: &Expr,
        right: &Expr,
        target: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let (
            ExprNode::Lit {
                literal: Literal::Nat(a),
            },
            ExprNode::Lit {
                literal: Literal::Nat(b),
            },
        ) = (left.node(), right.node())
        else {
            return Ok(None);
        };
        for _ in a.limbs_le().iter().chain(b.limbs_le()) {
            self.tick()?;
        }
        if a == b || alpha != &Expr::const_(Name::from_components(["Nat"]), Vec::new()) {
            return Ok(None);
        }
        let bool_type = Expr::const_(Name::from_components(["Bool"]), Vec::new());
        let yes = Expr::const_(Name::from_components(["Bool", "true"]), Vec::new());
        let no = Expr::const_(Name::from_components(["Bool", "false"]), Vec::new());
        let compare = Expr::app(
            Expr::const_(Name::from_components(["Nat", "beq"]), Vec::new()),
            left.clone(),
        );
        let endpoint = self.equality_local(alpha.clone())?;
        let eq = equality::equation(
            Level::one(),
            bool_type.clone(),
            yes.clone(),
            Expr::app(compare, Expr::fvar(endpoint.id.clone())),
        );
        let motive = self.close_equality_binder(&endpoint, eq, true)?;
        let base = equality::reflexivity(Level::one(), bool_type.clone(), yes.clone());
        let proof = self.equality_transport(equality, &motive, base, Level::zero())?;
        let equation = Typed {
            value: proof,
            type_: equality::equation(Level::one(), bool_type.clone(), yes, no),
        };
        let Some(family) = self.reasoning_family(&bool_type, true)? else {
            return Ok(None);
        };
        self.constructor_clash(
            &equation,
            &family,
            &Name::from_components(["Bool", "false"]),
            target,
        )
    }

    /// Acyclic `Nat` equality refutation (`Lean/Meta/Tactic/Acyclic.lean` for
    /// `n = n + k` / `n + k = n` with `k >= 1`): build `Nat.le (succ n) (succ^k n)`
    /// from `Nat.le.refl` + `Nat.le.step`, transport against `Nat.lt_irrefl n`,
    /// and eliminate `False` into `target`.
    fn refute_acyclic_nat(
        &mut self,
        equality: &Typed,
        alpha: &Expr,
        left: &Expr,
        right: &Expr,
        target: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let nat = Expr::const_(Name::from_components(["Nat"]), Vec::new());
        if *alpha != nat {
            return Ok(None);
        }
        let nat_le = Name::from_components(["Nat", "le"]);
        let nat_le_refl = Name::from_components(["Nat", "le", "refl"]);
        let nat_le_step = Name::from_components(["Nat", "le", "step"]);
        let nat_succ = Name::from_components(["Nat", "succ"]);
        let nat_lt_irrefl = Name::from_components(["Nat", "lt_irrefl"]);
        let false_name = Name::from_components(["False"]);
        if !matches!(self.txn.env.find(&nat_le), Some(ConstantInfo::Induct(_)))
            || !matches!(self.txn.env.find(&nat_le_refl), Some(ConstantInfo::Ctor(_)))
            || !matches!(self.txn.env.find(&nat_le_step), Some(ConstantInfo::Ctor(_)))
            || !matches!(self.txn.env.find(&nat_succ), Some(ConstantInfo::Ctor(_)))
            || !matches!(
                self.txn.env.find(&nat_lt_irrefl),
                Some(ConstantInfo::Thm(_) | ConstantInfo::Defn(_) | ConstantInfo::Axiom(_))
            )
            || !matches!(
                self.txn.env.find(&false_name),
                Some(ConstantInfo::Induct(_))
            )
        {
            return Ok(None);
        }
        let peel_succ_to_fvar = |this: &mut Self,
                                 var: &FVarId,
                                 mut expr: Expr|
         -> Result<Option<usize>, NatDefinitionElabError> {
            let mut steps = 0usize;
            while steps < 64 {
                this.tick()?;
                let reduced = this.whnf(&expr)?;
                match reduced.node() {
                    ExprNode::App { f, a }
                        if matches!(
                            f.node(),
                            ExprNode::Const { name, levels }
                                if name == &nat_succ && levels.is_empty()
                        ) =>
                    {
                        steps += 1;
                        expr = a.clone();
                    }
                    ExprNode::FVar { id } if id == var && steps > 0 => return Ok(Some(steps)),
                    _ => return Ok(None),
                }
            }
            Ok(None)
        };
        let (var_expr, steps, lhs_is_var) = if let ExprNode::FVar { id } = left.node()
            && let Some(steps) = peel_succ_to_fvar(self, id, right.clone())?
        {
            (left.clone(), steps, true)
        } else if let ExprNode::FVar { id } = right.node()
            && let Some(steps) = peel_succ_to_fvar(self, id, left.clone())?
        {
            (right.clone(), steps, false)
        } else {
            return Ok(None);
        };
        let succ_const = Expr::const_(nat_succ, Vec::new());
        let le_const = Expr::const_(nat_le, Vec::new());
        let succ_var = Expr::app(succ_const.clone(), var_expr.clone());
        let mut hlt = Expr::app(Expr::const_(nat_le_refl, Vec::new()), succ_var.clone());
        let mut cur = succ_var.clone();
        for _ in 1..steps {
            self.tick()?;
            hlt = apps(
                Expr::const_(nat_le_step.clone(), Vec::new()),
                [succ_var.clone(), cur.clone(), hlt],
            );
            cur = Expr::app(succ_const.clone(), cur);
        }
        let lt_irrefl = Expr::app(Expr::const_(nat_lt_irrefl, Vec::new()), var_expr);
        let false_type = Expr::const_(false_name, Vec::new());
        let endpoint = self.equality_local(nat)?;
        let le_endpoint = apps(le_const, [succ_var, Expr::fvar(endpoint.id.clone())]);
        let false_proof = if lhs_is_var {
            let pred = Expr::forall_e(
                Name::anonymous(),
                le_endpoint,
                false_type.clone(),
                BinderInfo::Default,
            );
            let motive = self.close_equality_binder(&endpoint, pred, true)?;
            let neg = self.equality_transport(equality, &motive, lt_irrefl, Level::zero())?;
            Expr::app(neg, hlt)
        } else {
            let motive = self.close_equality_binder(&endpoint, le_endpoint, true)?;
            let lt_self = self.equality_transport(equality, &motive, hlt, Level::zero())?;
            Expr::app(lt_irrefl, lt_self)
        };
        self.empty_evidence(
            &Typed {
                value: false_proof,
                type_: false_type,
            },
            target,
        )
    }

    pub(super) fn contradict_proof_goal(
        &mut self,
        goal: ProofGoal,
    ) -> Result<(), NatDefinitionElabError> {
        self.resolve_instances(false)?;
        self.flush(false)?;
        let original: Vec<_> = goal
            .lctx
            .decls()
            .iter()
            .filter(|local| !self.is_matrix_hypothesis(local))
            .map(|local| Typed {
                value: Expr::fvar(local.id.clone()),
                type_: local.type_.clone(),
            })
            .collect();
        match self.contradict_evidence_goal(goal.clone(), original.clone()) {
            Ok(()) => Ok(()),
            Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                TacticError::NoContradiction,
            ))) => {
                // Mirror `Contradiction.lean:217-221` (`elimEmptyInductive` for non-Eq/HEq
                // hypotheses, such as `h : i < 0` i.e. `Nat.le (i + 1) 0` or `x : Fin 0`).
                let mut non_eq = Vec::new();
                self.txn.lctx = goal.lctx.clone();
                for item in original {
                    self.tick()?;
                    let ty = self.whnf(&item.type_)?;
                    if equality_target(&ty).is_none()
                        && super::equality::heterogeneous_target(&ty).is_none()
                    {
                        non_eq.push(item);
                    }
                }
                if self.close_indexed_empty_leaf(goal, &non_eq)? {
                    return Ok(());
                }
                Err(error(TacticError::NoContradiction))
            }
            Err(problem) => Err(problem),
        }
    }

    /// Contradiction from an explicit set of checked evidence. Empty matches
    /// pass only their discriminants and exposed constructor fields: the pin's
    /// matcher closure does not capture unrelated ambient hypotheses.
    pub(in crate::source) fn contradict_evidence_goal(
        &mut self,
        goal: ProofGoal,
        original: Vec<Typed>,
    ) -> Result<(), NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        self.resolve_instances(false)?;
        self.flush(false)?;
        // The pin's `contradictionCore` (vendored Lean/Meta/Tactic/Contradiction.lean) refutes
        // an `Eq` or `HEq` hypothesis by its HEAD constructors only; it never injects into
        // fields. A nested clash it reaches only through `decide` (`Config.useDecide`,
        // default true): for a hypothesis with no free variables whose `decide` evaluates
        // to `false`. `HEq` has no `Decidable` instance, so an `HEq` never gets that far.
        // So field descent is allowed only from a closed `Eq` hypothesis with a
        // `Decidable` instance, where a nested clash is exactly a `false` decision.
        let mut pending = std::collections::VecDeque::new();
        for local in &original {
            self.tick()?;
            let descend = self.contradiction_may_descend(&local.type_)?;
            pending.push_back((local.clone(), descend));
        }
        let mut negative = Vec::new();
        for local in &original {
            self.tick()?;
            let ty = self.whnf(&local.type_)?;
            if let ExprNode::ForallE {
                binder_type, body, ..
            } = ty.node()
            {
                negative.push((local.value.clone(), binder_type.clone(), body.clone()));
                // Reflexive equality is useful evidence even without a named
                // proof local. A failed conversion does not mutate the store.
                if let Some((level, alpha, left, right)) = equality_target(binder_type)
                    && self.proof_types_match(&left, &right)?
                {
                    let proof = equality::reflexivity(level, alpha, left);
                    let applied = Typed {
                        value: Expr::app(local.value.clone(), proof.clone()),
                        type_: self.substitute(body, &proof)?,
                    };
                    if let Some(result) = self.empty_evidence(&applied, &goal.target)? {
                        return self.close_proof_goal(goal, result);
                    }
                }
            }
        }
        let mut seen = HashSet::new();
        // Pin every pair whose identities are memoized for this request. A
        // dropped temporary allocation can never be reused as an existing key.
        let mut roots = Vec::new();
        while let Some((evidence, descend)) = pending.pop_front() {
            self.tick()?;
            if let Some(result) = self.empty_evidence(&evidence, &goal.target)? {
                return self.close_proof_goal(goal, result);
            }
            let heterogeneous = super::equality::heterogeneous_target(&evidence.type_).is_some();
            for (function, domain, body) in &negative {
                self.tick()?;
                if self.proof_types_match(&evidence.type_, domain)? {
                    let application = Typed {
                        value: Expr::app(function.clone(), evidence.value.clone()),
                        type_: self.substitute(body, &evidence.value)?,
                    };
                    if let Some(result) = self.empty_evidence(&application, &goal.target)? {
                        return self.close_proof_goal(goal, result);
                    }
                }
            }
            let Some(evidence) = ({
                let narrowed = self.homogeneous_equality_evidence(&evidence)?;
                if narrowed.is_none() {
                    // The pin's decide arm (Contradiction.lean:199): a closed
                    // hypothesis whose synthesized decision computes `false`
                    // is refuted through `of_decide_eq_false`, whatever its
                    // shape — `h : 2 < 1` is the measured divergence. Scoped
                    // to non-equality evidence so every equation keeps the
                    // existing constructor machinery byte-for-byte.
                    if let Some(result) = self.decided_false_evidence(&evidence, &goal.target)? {
                        return self.close_proof_goal(goal, result);
                    }
                }
                narrowed
            }) else {
                continue;
            };
            let type_ = evidence.type_.clone();
            let Some((_, alpha, left, right)) = equality_target(&type_) else {
                continue;
            };
            let alpha = self.whnf(&alpha)?;
            let left = self.whnf(&left)?;
            let right = self.whnf(&right)?;
            // The kind is part of the key: an `HEq` and an `Eq` between the same two
            // terms are refuted by different rules, so meeting one must not hide the other
            // (`have e := eq_of_heq h` shares `h`'s very allocations).
            if !seen.insert((
                left.allocation_identity(),
                right.allocation_identity(),
                heterogeneous,
                descend,
            )) {
                continue;
            }
            roots.push((left.clone(), right.clone()));
            // Two distinct nonzero numerals share the head `Nat.succ`, so the pin refutes
            // them only by `decide` (`of_decide_eq_false` + `absurd`), which an `HEq` never
            // reaches. Zero against a successor is a head clash and is handled below for
            // either kind. Fall back to `unequal_nat_literals` in seed dialects without
            // `of_decide_eq_false` / `absurd`.
            if !heterogeneous {
                if let (
                    ExprNode::Lit {
                        literal: Literal::Nat(a),
                    },
                    ExprNode::Lit {
                        literal: Literal::Nat(b),
                    },
                ) = (left.node(), right.node())
                    && a != b
                    && !a.limbs_le().is_empty()
                    && !b.limbs_le().is_empty()
                    && alpha == Expr::const_(Name::from_components(["Nat"]), Vec::new())
                    && let Some(result) = self.decided_false_evidence(&evidence, &goal.target)?
                {
                    return self.close_proof_goal(goal, result);
                }
                if let Some(result) =
                    self.unequal_nat_literals(&evidence, &alpha, &left, &right, &goal.target)?
                {
                    return self.close_proof_goal(goal, result);
                }
            }
            let Some(family) = self.reasoning_family(&alpha, true)? else {
                continue;
            };
            let Some(left) = self.equality_constructor(&left, &family)? else {
                continue;
            };
            let Some(right) = self.equality_constructor(&right, &family)? else {
                continue;
            };
            if left.name != right.name {
                if let Some(result) =
                    self.constructor_clash(&evidence, &family, &right.name, &goal.target)?
                {
                    return self.close_proof_goal(goal, result);
                }
            } else if descend {
                for index in 0..left.fields.len() {
                    self.tick()?;
                    if let Some(proof) =
                        self.constructor_field_equality(&evidence, &family, &left, &right, index)?
                    {
                        pending.push_back((proof, true));
                    }
                }
            }
        }
        Err(error(TacticError::NoContradiction))
    }

    /// Whether `contradiction` may inject into a same-constructor equation `ty`: only
    /// where the pin's `decide` branch would decide it. That needs a closed homogeneous
    /// equation with a `Decidable` instance. The instance query runs on a clone, so a
    /// missing instance costs its heartbeats and leaves no other state behind.
    /// Kernel inconclusives and registry faults are not failed instance queries.
    fn contradiction_may_descend(&mut self, ty: &Expr) -> Result<bool, NatDefinitionElabError> {
        let ty = self.instantiate(ty)?;
        if ty.has_fvar() || ty.has_expr_mvar() || ty.has_level_mvar() {
            return Ok(false);
        }
        if super::equality::heterogeneous_target(&ty).is_some() || equality_target(&ty).is_none() {
            return Ok(false);
        }
        let mut trial = self.clone();
        let decided = trial.decision_dictionary(&ty);
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        match decided {
            Ok(_) => Ok(true),
            Err(problem)
                if matches!(
                    &problem,
                    NatDefinitionElabError::Inference(SourceInferenceError::InvalidInstanceBinder)
                ) || super::backtrack::recoverable(&problem) =>
            {
                Ok(false)
            }
            Err(problem) => Err(problem),
        }
    }

    /// The pin's `contradiction` decide arm (vendored
    /// Lean/Meta/Tactic/Contradiction.lean:199): a hypothesis whose CLOSED type
    /// has a `Decidable` instance computing `false` is refuted through
    /// `of_decide_eq_false` and `absurd`, whatever the proposition's shape.
    /// Available only where the pinned constants exist (a real `Init`
    /// environment); the frozen seed dialect has neither, so the arm never
    /// fires there and the seed dialect is unchanged. A failed instance query
    /// or a `true` decision falls through to the ordinary refusal; kernel resource
    /// stops and registry faults keep their typed outcome (FL-INV-07). The probe
    /// runs on a clone so a failed query cannot leak instance state, and the
    /// dictionary in the real proof term is re-synthesized on `self`.
    fn decided_false_evidence(
        &mut self,
        evidence: &Typed,
        target: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let refute = Name::from_components(["of_decide_eq_false"]);
        let absurd = Name::from_components(["absurd"]);
        if !self.txn.env.contains(&refute) || !self.txn.env.contains(&absurd) {
            return Ok(None);
        }
        let ty = self.instantiate(&evidence.type_)?;
        if ty.has_fvar() || ty.has_expr_mvar() || ty.has_level_mvar() {
            return Ok(None);
        }
        let mut trial = self.clone();
        let decided = (|| -> Result<bool, NatDefinitionElabError> {
            let dictionary = trial.decision_dictionary(&ty)?;
            let computation = apps(trial.decide_constant(), [ty.clone(), dictionary]);
            trial.decision_computes_false(computation)
        })();
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        match decided {
            Ok(true) => {}
            Ok(false) => return Ok(None),
            Err(problem)
                if matches!(
                    &problem,
                    NatDefinitionElabError::Inference(SourceInferenceError::InvalidInstanceBinder)
                ) || super::backtrack::recoverable(&problem) =>
            {
                return Ok(None);
            }
            Err(problem) => return Err(problem),
        }
        let dictionary = self.decision_dictionary(&ty)?;
        let sort = self
            .known_type(target)?
            .ok_or_else(|| error(TacticError::ExpectedProposition))?;
        let sort = self.whnf(&sort)?;
        let ExprNode::Sort { level } = sort.node() else {
            return Ok(None);
        };
        let level = level.clone();
        // Mirrors `decide_proof_goal`'s construction in the `false` direction:
        // the kernel justifies `Eq.refl Bool Bool.false` at `decide p = false`
        // by evaluating the decision, exactly as the `true` case is justified.
        let reflexive = apps(
            constant("Eq.refl", vec![Level::one()]),
            [constant("Bool", vec![]), constant("Bool.false", vec![])],
        );
        let negation = apps(
            Expr::const_(refute, vec![]),
            [ty.clone(), dictionary, reflexive],
        );
        Ok(Some(apps(
            Expr::const_(absurd, vec![level]),
            [ty, target.clone(), evidence.value.clone(), negation],
        )))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_env::constants::{AxiomVal, ConstantInfo, ConstantVal};

    fn name(text: &str) -> Name {
        Name::from_components(text.split('.'))
    }

    fn term(text: &str) -> Expr {
        Expr::const_(name(text), Vec::new())
    }

    /// Small explicit signatures exercise the real instance search and kernel
    /// conversion. The opaque decision cannot reduce to Bool.false; no proof
    /// is manufactured or admitted by this fixture.
    fn decision_fixture() -> (Environment, Typed) {
        let prop = Expr::sort(Level::zero());
        let type_ = Expr::sort(Level::one());
        let decidable = Expr::forall_e(name("p"), prop.clone(), type_.clone(), BinderInfo::Default);
        let decide = Expr::forall_e(
            name("p"),
            prop.clone(),
            Expr::forall_e(
                name("inst"),
                Expr::app(term("Decidable"), Expr::bvar(0).unwrap()),
                term("Bool"),
                BinderInfo::InstImplicit,
            ),
            BinderInfo::Implicit,
        );
        let mut env = Environment::new();
        for (label, signature) in [
            ("P", prop.clone()),
            ("Bool", type_),
            ("Bool.false", term("Bool")),
            ("Decidable", decidable),
            ("dictionary", Expr::app(term("Decidable"), term("P"))),
            ("decide", decide),
            ("hypothesis", term("P")),
            // Only their availability is queried in these unsuccessful probes.
            ("of_decide_eq_false", prop.clone()),
            ("absurd", prop),
        ] {
            env = env
                .add_decl(ConstantInfo::Axiom(AxiomVal {
                    base: ConstantVal {
                        name: name(label),
                        level_params: Vec::new(),
                        type_: signature,
                    },
                    is_unsafe: false,
                }))
                .unwrap();
        }
        (
            env,
            Typed {
                value: term("hypothesis"),
                type_: term("P"),
            },
        )
    }

    #[test]
    fn contradiction_decision_probes_preserve_ordinary_failure_and_state() {
        let (env, evidence) = decision_fixture();
        let mut context = Context::new(&env, Budget::for_stack_bytes(2 * 1024 * 1024));
        let equation = equality::equation(
            Level::one(),
            term("Bool"),
            term("Bool.false"),
            term("Bool.false"),
        );
        // Seed grammars without a registered Decidable class still permit
        // contradiction's other branches, just as a missing dictionary does.
        assert!(!context.contradiction_may_descend(&equation).unwrap());
        assert!(context.instance_goals.is_empty());
        assert!(context.txn.mvars.assignments().is_empty());

        let env = crate::instances::register_class(&env, &name("Decidable")).unwrap();
        let mut context = Context::new(&env, Budget::for_stack_bytes(2 * 1024 * 1024));
        assert!(
            context
                .decided_false_evidence(&evidence, &term("P"))
                .unwrap()
                .is_none()
        );
        assert!(context.instance_goals.is_empty());
        assert!(context.txn.mvars.assignments().is_empty());

        let env = crate::instances::register_instance(&env, &name("dictionary"), 1000).unwrap();
        let mut context = Context::new(&env, Budget::for_stack_bytes(2 * 1024 * 1024));
        assert!(
            context
                .decided_false_evidence(&evidence, &term("P"))
                .unwrap()
                .is_none()
        );
        assert!(context.instance_goals.is_empty());
        assert!(context.txn.mvars.assignments().is_empty());
        assert!(context.txn.budget.heartbeats_consumed > 0);
    }

    #[test]
    fn contradiction_decision_keeps_kernel_exhaustion_inconclusive() {
        let (env, evidence) = decision_fixture();
        let env = crate::instances::register_class(&env, &name("Decidable")).unwrap();
        let env = crate::instances::register_instance(&env, &name("dictionary"), 1000).unwrap();
        let mut context = Context::new(&env, Budget::for_stack_bytes(2 * 1024 * 1024));
        context.kernel = context.kernel.narrowed(0, context.kernel.depth);
        let problem = context
            .decided_false_evidence(&evidence, &term("P"))
            .unwrap_err();
        assert!(matches!(
            problem,
            NatDefinitionElabError::Inference(SourceInferenceError::TypeObligation(outcome))
                if matches!(*outcome, Outcome::Inconclusive(_))
        ));
        assert!(context.instance_goals.is_empty());
        assert!(context.txn.mvars.assignments().is_empty());
        assert!(context.txn.budget.heartbeats_consumed > 0);
    }

    #[test]
    fn contradiction_probes_do_not_treat_a_broken_registry_as_no_instance() {
        let (env, evidence) = decision_fixture();
        let env = crate::instances::register_class(&env, &name("Decidable")).unwrap();
        let env = env
            .push_extension_entry(
                &Name::from_components(["FrankenLean", "sourceInstances", "v1"]),
                Vec::new(),
            )
            .unwrap();
        let mut context = Context::new(&env, Budget::for_stack_bytes(2 * 1024 * 1024));
        let equation = equality::equation(
            Level::one(),
            term("Bool"),
            term("Bool.false"),
            term("Bool.false"),
        );
        for problem in [
            context.contradiction_may_descend(&equation).unwrap_err(),
            context
                .decided_false_evidence(&evidence, &term("P"))
                .unwrap_err(),
        ] {
            assert!(matches!(
                problem,
                NatDefinitionElabError::Inference(SourceInferenceError::InstanceRegistry(
                    crate::instances::InstanceRegistryError::Malformed
                ))
            ));
        }
        assert!(context.instance_goals.is_empty());
        assert!(context.txn.mvars.assignments().is_empty());
    }
}
