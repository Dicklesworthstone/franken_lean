//! Compiler prerequisites of source function entry signatures.
//!
//! The pinned compiler projects proofs and type formers to lcErased and
//! abstract runtime carriers to lcAny (LCNF/Types.lean, MonoTypes.lean).
//! Arity reduction keeps functions with no used parameters callable with an
//! lcVoid dummy.
//! ToImpureType visits direct carriers through hasTrivialImpureStructure?,
//! which reads their declarations. Function-valued parameters are closures:
//! their nested domains/results do not require those marker declarations.
//!
//! This bounded check inspects admitted types and lambda spines. It does
//! not evaluate definition bodies or replace the ordinary runtime compiler.
//! Source checking still admits valid logical definitions without codegen.

use super::*;
use std::collections::BTreeSet;

use fln_elab::inductive::auxiliaries::is_runtime_builtin_type;

struct TrivialStructureField {
    ctor_type: Expr,
    ctor_level_params: Vec<Name>,
    num_params: usize,
    field_index: usize,
}

/// The field actually carried across a source ABI. Only the first field is
/// exposed here so its type cannot refer to preceding constructor fields.
pub(crate) struct SourceField {
    pub(crate) family: Name,
    pub(crate) constructor: Name,
    pub(crate) parameters: usize,
    pub(crate) fields: usize,
    pub(crate) ty: Expr,
}

#[derive(Clone, Copy)]
enum Marker {
    Any,
    Erased,
    Void,
}

impl Marker {
    fn name(self) -> Name {
        name(match self {
            Self::Any => "lcAny",
            Self::Erased => "lcErased",
            Self::Void => "lcVoid",
        })
    }
}

/// Positioned Lean-door diagnostic emitted after an inductive or definition
/// has been admitted into the environment (`tx8x`), mirroring Lean's
/// post-`addDecl` auxiliary construction (`CtorIdx`/`CtorElim`) and LCNF
/// lowering (`ToMono.lean`) checks without rolling back the admitted constant.
pub(crate) struct PreludeDiagnostic {
    pub(crate) at_decl_name: bool,
    pub(crate) tag: &'static str,
    pub(crate) message: String,
    pub(crate) missing_constant: Option<Name>,
}

/// Check post-admission `ctorIdx`/`ctorElim` and `Nat` LCNF lowering
/// prerequisites in partial `prelude` worlds (`fln-prelude-world-missing-pieces-tx8x`).
///
/// Module files additionally check computational uses of meta declarations.
/// Legacy files have no phase separation. Neither check executes a body.
pub(crate) fn check_prelude_constructions(
    environment: &Environment,
    file_base: &Environment,
    phases: Option<&super::ImportPhases>,
    admission: &DeclarationBatchAdmission,
    limits: IngressLimits,
    scope: &fln_elab::source::scope::SourceScope,
    gen_ctor_idx: bool,
) -> Result<(Vec<usize>, Vec<PreludeDiagnostic>), EngineExecutionError> {
    let noncomputable_section = scope.noncomputable_section;
    let (mut noncomputable, mut diagnostics) =
        super::phases::source::check(environment, file_base, phases, admission, limits, scope)?;
    let nat_name = name("Nat");
    if !environment.contains(&nat_name) {
        return Ok((noncomputable, diagnostics));
    }
    let has_cond = environment.contains(&name("cond"));
    let has_nat_dec_eq = environment.contains(&name("Nat.decEq"));
    let has_nat_add = environment.contains(&name("Nat.add"));
    let has_get_obj_tag_nat = environment.contains(&name("getObjTagNat"));
    let has_punit = environment.contains(&name("PUnit"));
    if has_cond && has_nat_dec_eq && has_nat_add && has_get_obj_tag_nat && has_punit {
        return Ok((noncomputable, diagnostics));
    }

    let mut preparation = Preparation::new(environment, limits);
    preparation.compiler_signature_type_aliases = true;
    let auxiliaries = preparation
        .compiler_aux_recursors()
        .map_err(EngineExecutionError::Ingress)?;
    let logical_helpers = if has_nat_add && has_nat_dec_eq {
        BTreeSet::new()
    } else {
        preparation
            .uncompiled_prelude_helpers(admission, &auxiliaries)
            .map_err(EngineExecutionError::Ingress)?
    };
    let uncompiled_structure_helpers = preparation
        .uncompiled_structure_helpers(
            admission
                .admissions
                .iter()
                .filter_map(|admitted| match &admitted.declaration {
                    Declaration::Inductive(block) => Some(block.types.iter()),
                    _ => None,
                })
                .flatten(),
        )
        .map_err(EngineExecutionError::Ingress)?;
    let admitted_ctor_idxs: BTreeSet<Name> = admission
        .admissions
        .iter()
        .filter_map(|admitted| match &admitted.declaration {
            Declaration::Defn(definition)
                if matches!(
                    definition.base.name.leaf_view(),
                    fln_core::name::LeafView::Str("ctorIdx")
                ) =>
            {
                Some(definition.base.name.clone())
            }
            _ => None,
        })
        .collect();

    for (index, admitted) in admission.admissions.iter().enumerate() {
        match &admitted.declaration {
            Declaration::Inductive(block) => {
                for inductive in &block.types {
                    if preparation
                        .type_parameter_sort(&inductive.base.type_)
                        .map_err(EngineExecutionError::Ingress)?
                        .is_some_and(|level| level.is_zero())
                    {
                        continue;
                    }
                    let ctor_idx_name = Name::str(inductive.base.name.clone(), "ctorIdx");
                    let cases_on_name = Name::str(inductive.base.name.clone(), "casesOn");
                    if gen_ctor_idx && !environment.contains(&ctor_idx_name) {
                        if !environment.contains(&cases_on_name) {
                            diagnostics.push(PreludeDiagnostic {
                                at_decl_name: false,
                                tag: "error",
                                message: format!(
                                    "failed to construct `T.ctorIdx` for `{}`:\n  Unknown constant `{}`",
                                    inductive.base.name.to_display_string(),
                                    cases_on_name.to_display_string(),
                                ),
                                missing_constant: None,
                            });
                        }
                        continue;
                    }
                    if admitted_ctor_idxs.contains(&ctor_idx_name) && inductive.ctors.len() != 1 {
                        if inductive.ctors.len() > 1 && !has_cond {
                            diagnostics.push(PreludeDiagnostic {
                                at_decl_name: false,
                                tag: "error(lean.unknownIdentifier)",
                                message: "Unknown constant `cond`".to_owned(),
                                missing_constant: Some(name("cond")),
                            });
                        }
                        if inductive.base.name == nat_name {
                            if !has_nat_dec_eq {
                                diagnostics.push(PreludeDiagnostic {
                                    at_decl_name: false,
                                    tag: "error(lean.unknownIdentifier)",
                                    message: "Unknown constant `Nat.decEq`".to_owned(),
                                    missing_constant: Some(name("Nat.decEq")),
                                });
                            }
                        } else if !is_runtime_builtin_type(&inductive.base.name)
                            && !has_get_obj_tag_nat
                        {
                            diagnostics.push(PreludeDiagnostic {
                                at_decl_name: false,
                                tag: "error",
                                message: "(kernel) unknown constant 'getObjTagNat'".to_owned(),
                                missing_constant: None,
                            });
                        }
                    }
                }
            }
            Declaration::Defn(definition) if !has_nat_add || !has_nat_dec_eq => {
                if admitted_ctor_idxs.contains(&definition.base.name)
                    || auxiliaries.contains(&definition.base.name)
                    || logical_helpers.contains(&definition.base.name)
                    || uncompiled_structure_helpers.contains(&definition.base.name)
                    || preparation
                        .is_noncomputable_name(&definition.base.name)
                        .map_err(EngineExecutionError::Ingress)?
                    || preparation
                        .compiler_irrelevant_type(&definition.base.type_)
                        .map_err(EngineExecutionError::Ingress)?
                    || preparation
                        .compiler_macro_inline(&definition.base.name)
                        .map_err(EngineExecutionError::Ingress)?
                    || preparation
                        .implementations()
                        .map_err(EngineExecutionError::Ingress)?
                        .get(&definition.base.name)
                        .is_some()
                {
                    continue;
                }
                if let Some(missing) = preparation
                    .missing_nat_lowering_constant(&definition.value, has_nat_add, has_nat_dec_eq)
                    .map_err(EngineExecutionError::Ingress)?
                {
                    if noncomputable_section {
                        reserve(&mut noncomputable, limits.max_nodes)
                            .map_err(EngineExecutionError::Ingress)?;
                        noncomputable.push(index);
                    } else {
                        diagnostics.push(PreludeDiagnostic {
                            at_decl_name: true,
                            tag: "error(lean.unknownIdentifier)",
                            message: format!("Unknown constant `{}`", missing.to_display_string()),
                            missing_constant: Some(missing),
                        });
                    }
                }
            }
            _ => {}
        }
    }
    Ok((noncomputable, diagnostics))
}

pub(crate) fn check(
    environment: &Environment,
    admission: &DeclarationBatchAdmission,
    limits: IngressLimits,
    noncomputable_section: bool,
) -> Result<Vec<usize>, EngineExecutionError> {
    // Ordinary imported Prelude worlds already provide all three declarations.
    // Read this command's immutable world, never a global name/grammar cache.
    if [Marker::Any, Marker::Erased, Marker::Void]
        .into_iter()
        .all(|marker| environment.contains(&marker.name()))
    {
        return Ok(Vec::new());
    }
    let mut noncomputable = Vec::new();
    let mut preparation = Preparation::new(environment, limits);
    // LCNF/Types.lean normalizes types with transparency `all`, including
    // unsafe aliases. Fix the mode before any inference or memoized query;
    // this preparation never compiles or evaluates executable values.
    preparation.compiler_signature_type_aliases = true;
    let auxiliaries = preparation
        .compiler_aux_recursors()
        .map_err(EngineExecutionError::Ingress)?;
    let families = admission
        .admissions
        .iter()
        .flat_map(|admitted| match &admitted.declaration {
            Declaration::Inductive(block) => block.types.as_slice(),
            _ => &[],
        });
    let uncompiled_structure_helpers = preparation
        .uncompiled_structure_helpers(families)
        .map_err(EngineExecutionError::Ingress)?;
    for (index, admitted) in admission.admissions.iter().enumerate() {
        if let Declaration::Inductive(block) = &admitted.declaration {
            // `compileInductives` runs unconditionally in `PassManager.run`
            // before `shouldGenerateCode`, including in a noncomputable
            // section. Only non-predicates need constructor layouts.
            if let Some(marker) = preparation
                .missing_inductive_compiler_constant(block)
                .map_err(EngineExecutionError::Ingress)?
            {
                return Err(EngineExecutionError::MissingCompilerConstant {
                    name: marker.name(),
                });
            }
            continue;
        }
        let (base, value) = match &admitted.declaration {
            Declaration::Defn(definition) => (&definition.base, Some(&definition.value)),
            Declaration::Opaque(definition) => (&definition.base, Some(&definition.value)),
            Declaration::Axiom(axiom)
                if preparation
                    .has_extern_attribute(&axiom.base.name)
                    .map_err(EngineExecutionError::Ingress)? =>
            {
                (&axiom.base, None)
            }
            _ => continue,
        };
        // The pin does not compile generated recOn/casesOn wrappers when
        // introducing their inductive, nor structure field projections, flat
        // constructors, or default helpers (`Meta/Structure.lean:104-113`,
        // `Elab/Structure.lean:1240,1385`). Copied non-subobject parent
        // projections (`Elab/Structure.lean:1429`) are still compiled.
        if auxiliaries.contains(&base.name) || uncompiled_structure_helpers.contains(&base.name) {
            continue;
        }
        if let Some(marker) = preparation
            .missing_compiler_signature_constant(base, value)
            .map_err(EngineExecutionError::Ingress)?
        {
            if noncomputable_section {
                // Only this established compiler failure is suppressible.
                // Metadata errors and resource stops above remain errors.
                reserve(&mut noncomputable, limits.max_nodes)
                    .map_err(EngineExecutionError::Ingress)?;
                noncomputable.push(index);
            } else {
                return Err(EngineExecutionError::MissingCompilerConstant {
                    name: marker.name(),
                });
            }
        }
    }
    Ok(noncomputable)
}

impl Preparation<'_> {
    /// BRecOn.lean and NoConfusion.lean add logical definitions without
    /// invoking compileDecl. Only a helper of a recursor tagged in this
    /// command qualifies. An ordinary later definition can also end in .go.
    fn uncompiled_prelude_helpers(
        &mut self,
        admission: &DeclarationBatchAdmission,
        auxiliaries: &fln_elab::aux_recursors::AuxRecursors,
    ) -> Result<BTreeSet<Name>, IngressError> {
        use fln_elab::aux_recursors::{AuxRecursorError, AuxRecursors};
        use fln_elab::source::matcher::journal;

        let mut helpers = BTreeSet::new();
        let mut has_matchers = false;
        let mut has_inductive = false;
        for row in &admission.admissions {
            self.tick()?;
            match &row.declaration {
                Declaration::Inductive(_) => has_inductive = true,
                Declaration::Defn(def) => {
                    if auxiliaries.contains(&def.base.name) {
                        helpers.insert(Name::str(def.base.name.clone(), "go"));
                    }
                    has_matchers |= journal::matcher_shaped(&def.base.name);
                }
                _ => {}
            }
        }
        if has_inductive {
            self.tick_table()?;
            let names =
                AuxRecursors::read_no_confusion(self.environment).map_err(|error| match error {
                    AuxRecursorError::Limit => IngressError::MetadataResourceExhausted {
                        kind: "native no-confusion journal capacity",
                    },
                    _ => unsupported("malformed native no-confusion journal"),
                })?;
            helpers.extend(names.iter().cloned());
        }
        if has_matchers {
            // Match.lean's mkMatcherAuxDefinition registers every matcher
            // but calls compileDecl only with bootstrap.genMatcherCode.
            self.tick_table()?;
            for row in journal::read(self.environment).map_err(|error| match error {
                fln_elab::NatDefinitionElabError::Inference(
                    fln_elab::source::SourceInferenceError::ResourceLimit,
                ) => IngressError::MetadataResourceExhausted {
                    kind: "native matcher journal capacity",
                },
                _ => unsupported("malformed native matcher journal"),
            })? {
                if !row.compile {
                    helpers.insert(row.matcher);
                }
            }
        }
        Ok(helpers)
    }

    /// Whether an already admitted declaration has no computational result at
    /// the pin's `shouldGenerateCode` boundary. Use a fresh type-only query so
    /// compiler transparency cannot change an executable preparation's caches.
    /// The returned work is charged to the caller's compilation budget even
    /// when the declaration needs no executable entry.
    pub(crate) fn computationally_irrelevant_header(
        environment: &Environment,
        type_: &Expr,
        limits: IngressLimits,
    ) -> Result<(bool, usize), IngressError> {
        let mut preparation = Preparation::new(environment, limits);
        preparation.compiler_signature_type_aliases = true;
        let irrelevant = preparation.compiler_irrelevant_type(type_)?;
        Ok((irrelevant, preparation.visited))
    }

    /// Walk computationally relevant value positions of a definition body to
    /// detect LCNF `ToMono.lean` `Nat` lowerings (`Nat.succ` -> `Nat.add` at
    /// `ToMono.lean:318-321` and `Nat.casesOn` -> `Nat.decEq` at
    /// `ToMono.lean:148`) when those lowering helpers are absent in a partial
    /// `prelude` world.
    fn missing_nat_lowering_constant(
        &mut self,
        value: &Expr,
        has_nat_add: bool,
        has_nat_dec_eq: bool,
    ) -> Result<Option<Name>, IngressError> {
        enum WalkFrame {
            Visit(Expr),
            PushLocal(Expr),
            PopLocal,
        }

        let nat_succ = name("Nat.succ");
        let nat_cases_on = name("Nat.casesOn");
        let mut context: Vec<Expr> = Vec::new();
        let mut stack = vec![WalkFrame::Visit(value.clone())];
        while let Some(frame) = stack.pop() {
            self.tick()?;
            let expr = match frame {
                WalkFrame::PushLocal(binder_type) => {
                    self.proof_context_depth(context.len().saturating_add(1))?;
                    reserve(&mut context, self.limits.max_context_depth)?;
                    context.push(binder_type);
                    continue;
                }
                WalkFrame::PopLocal => {
                    context.pop();
                    continue;
                }
                WalkFrame::Visit(expr) => expr,
            };
            match expr.node() {
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                    reserve(&mut stack, self.limits.max_nodes)?;
                    stack.push(WalkFrame::Visit(expr.clone()));
                }
                ExprNode::Lam {
                    binder_type, body, ..
                } => {
                    reserve(&mut stack, self.limits.max_nodes)?;
                    stack.push(WalkFrame::PopLocal);
                    reserve(&mut stack, self.limits.max_nodes)?;
                    stack.push(WalkFrame::Visit(body.clone()));
                    reserve(&mut stack, self.limits.max_nodes)?;
                    stack.push(WalkFrame::PushLocal(binder_type.clone()));
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    let relevant_value = !self.compiler_irrelevant_type_in(type_, &context)?;
                    reserve(&mut stack, self.limits.max_nodes)?;
                    stack.push(WalkFrame::PopLocal);
                    reserve(&mut stack, self.limits.max_nodes)?;
                    stack.push(WalkFrame::Visit(body.clone()));
                    reserve(&mut stack, self.limits.max_nodes)?;
                    stack.push(WalkFrame::PushLocal(type_.clone()));
                    if relevant_value {
                        reserve(&mut stack, self.limits.max_nodes)?;
                        stack.push(WalkFrame::Visit(value.clone()));
                    }
                }
                ExprNode::Const {
                    name: constant,
                    levels,
                } => {
                    if !has_nat_add && constant == &nat_succ {
                        return Ok(Some(name("Nat.add")));
                    }
                    if !has_nat_dec_eq
                        && constant == &nat_cases_on
                        && !levels.first().is_some_and(Level::is_always_zero)
                    {
                        return Ok(Some(name("Nat.decEq")));
                    }
                }
                ExprNode::App { .. } => {
                    let mut head = &expr;
                    let mut args = Vec::new();
                    loop {
                        self.tick()?;
                        match head.node() {
                            ExprNode::App { f, a } => {
                                args.push(a);
                                head = f;
                            }
                            ExprNode::MData { expr, .. } => {
                                head = expr;
                            }
                            _ => break,
                        }
                    }
                    args.reverse();
                    match head.node() {
                        ExprNode::Const {
                            name: constant,
                            levels,
                        } => {
                            if let Some(info) = self.environment.find(constant) {
                                let const_val = info.constant_val();
                                let const_type = const_val.type_.clone();
                                let level_params = const_val.level_params.clone();
                                let mut current_ty =
                                    self.universe_instance(&const_type, &level_params, levels)?;
                                if self.compiler_irrelevant_type_in(&current_ty, &context)? {
                                    continue;
                                }
                                let mut relevant_args = Vec::new();
                                let mut all_typed = true;
                                for arg in &args {
                                    self.tick()?;
                                    let normal = self.type_head(&current_ty)?;
                                    if let ExprNode::ForallE {
                                        binder_type, body, ..
                                    } = normal.node()
                                    {
                                        if !self
                                            .compiler_irrelevant_type_in(binder_type, &context)?
                                        {
                                            relevant_args.push((*arg).clone());
                                        }
                                        current_ty = self.substitution(body, arg)?;
                                    } else {
                                        all_typed = false;
                                        relevant_args.push((*arg).clone());
                                    }
                                }
                                if all_typed
                                    && self.compiler_irrelevant_type_in(&current_ty, &context)?
                                {
                                    continue;
                                }
                                if !has_nat_add && constant == &nat_succ {
                                    return Ok(Some(name("Nat.add")));
                                }
                                if !has_nat_dec_eq && constant == &nat_cases_on {
                                    return Ok(Some(name("Nat.decEq")));
                                }
                                for arg in relevant_args.into_iter().rev() {
                                    reserve(&mut stack, self.limits.max_nodes)?;
                                    stack.push(WalkFrame::Visit(arg));
                                }
                                continue;
                            }
                            if !has_nat_add && constant == &nat_succ {
                                return Ok(Some(name("Nat.add")));
                            }
                            if !has_nat_dec_eq
                                && constant == &nat_cases_on
                                && !levels.first().is_some_and(Level::is_always_zero)
                            {
                                return Ok(Some(name("Nat.decEq")));
                            }
                        }
                        ExprNode::BVar { idx } => {
                            if let Ok(bvar_idx) = usize::try_from(*idx)
                                && bvar_idx < context.len()
                                && let Ok(shift) = u32::try_from(bvar_idx + 1)
                            {
                                let raw_ty = context[context.len() - 1 - bvar_idx].clone();
                                let mut current_ty = self.lift(&raw_ty, shift)?;
                                if self.compiler_irrelevant_type_in(&current_ty, &context)? {
                                    continue;
                                }
                                let mut relevant_args = Vec::new();
                                let mut all_typed = true;
                                for arg in &args {
                                    self.tick()?;
                                    let normal = self.type_head(&current_ty)?;
                                    if let ExprNode::ForallE {
                                        binder_type, body, ..
                                    } = normal.node()
                                    {
                                        if !self
                                            .compiler_irrelevant_type_in(binder_type, &context)?
                                        {
                                            relevant_args.push((*arg).clone());
                                        }
                                        current_ty = self.substitution(body, arg)?;
                                    } else {
                                        all_typed = false;
                                        relevant_args.push((*arg).clone());
                                    }
                                }
                                if all_typed
                                    && self.compiler_irrelevant_type_in(&current_ty, &context)?
                                {
                                    continue;
                                }
                                for arg in relevant_args.into_iter().rev() {
                                    reserve(&mut stack, self.limits.max_nodes)?;
                                    stack.push(WalkFrame::Visit(arg));
                                }
                                continue;
                            }
                        }
                        ExprNode::Lam { .. } => {
                            let mut lam_body = head;
                            let mut lam_binders = Vec::new();
                            let mut relevant_args = Vec::new();
                            let mut consumed = 0usize;
                            while consumed < args.len()
                                && let ExprNode::Lam {
                                    binder_type, body, ..
                                } = lam_body.node()
                            {
                                self.tick()?;
                                if !self.compiler_irrelevant_type_in(binder_type, &context)? {
                                    relevant_args.push(args[consumed].clone());
                                }
                                self.proof_context_depth(context.len().saturating_add(1))?;
                                reserve(&mut context, self.limits.max_context_depth)?;
                                context.push(binder_type.clone());
                                lam_binders.push(binder_type.clone());
                                lam_body = body;
                                consumed += 1;
                            }
                            let outer_len = context.len() - consumed;
                            context.truncate(outer_len);
                            for _ in 0..consumed {
                                reserve(&mut stack, self.limits.max_nodes)?;
                                stack.push(WalkFrame::PopLocal);
                            }
                            reserve(&mut stack, self.limits.max_nodes)?;
                            stack.push(WalkFrame::Visit(lam_body.clone()));
                            for binder_type in lam_binders.into_iter().rev() {
                                reserve(&mut stack, self.limits.max_nodes)?;
                                stack.push(WalkFrame::PushLocal(binder_type));
                            }
                            for arg in args[consumed..].iter().rev() {
                                reserve(&mut stack, self.limits.max_nodes)?;
                                stack.push(WalkFrame::Visit((*arg).clone()));
                            }
                            for arg in relevant_args.into_iter().rev() {
                                reserve(&mut stack, self.limits.max_nodes)?;
                                stack.push(WalkFrame::Visit(arg));
                            }
                            continue;
                        }
                        _ => {}
                    }
                    for arg in args.into_iter().rev() {
                        reserve(&mut stack, self.limits.max_nodes)?;
                        stack.push(WalkFrame::Visit((*arg).clone()));
                    }
                    reserve(&mut stack, self.limits.max_nodes)?;
                    stack.push(WalkFrame::Visit(head.clone()));
                }
                ExprNode::BVar { .. }
                | ExprNode::FVar { .. }
                | ExprNode::MVar { .. }
                | ExprNode::Sort { .. }
                | ExprNode::ForallE { .. }
                | ExprNode::Lit { .. } => {}
            }
        }
        Ok(None)
    }

    fn compiler_irrelevant_type(&mut self, type_: &Expr) -> Result<bool, IngressError> {
        self.compiler_irrelevant_type_in(type_, &[])
    }

    fn compiler_irrelevant_type_in(
        &mut self,
        type_: &Expr,
        context: &[Expr],
    ) -> Result<bool, IngressError> {
        Ok(self.type_parameter(type_)? || self.proposition_type(type_, context)?)
    }

    /// Share the source checker's scheduling rule with the artifact compiler.
    /// Only structures owned by this module may contribute generated helpers.
    pub(crate) fn module_structure_helpers(
        environment: &Environment,
        constants: &[ConstantInfo],
        limits: IngressLimits,
    ) -> Result<(BTreeSet<Name>, usize), IngressError> {
        let mut preparation = Preparation::new(environment, limits);
        let families = constants.iter().filter_map(|constant| match constant {
            ConstantInfo::Induct(family) => Some(family),
            _ => None,
        });
        let helpers = preparation.uncompiled_structure_helpers(families)?;
        Ok((helpers, preparation.visited))
    }

    pub(super) fn uncompiled_structure_helpers<'b>(
        &mut self,
        families: impl Iterator<Item = &'b fln_env::constants::InductiveVal>,
    ) -> Result<BTreeSet<Name>, IngressError> {
        let mut helpers = BTreeSet::new();
        let mut families = families.peekable();
        if families.peek().is_none() {
            return Ok(helpers);
        }
        let structures = fln_elab::records::imported::ImportedStructures::read(self.environment)
            .map_err(|error| match error {
                fln_elab::records::RecordError::ResourceLimit => {
                    IngressError::MetadataResourceExhausted {
                        kind: "native imported-structures journal capacity",
                    }
                }
                _ => unsupported("malformed native imported-structures journal"),
            })?;
        let defaults = fln_elab::records::defaults::RecordDefaults::read(self.environment)
            .map_err(|error| match error {
                fln_elab::records::RecordError::ResourceLimit => {
                    IngressError::MetadataResourceExhausted {
                        kind: "native record-defaults journal capacity",
                    }
                }
                _ => unsupported("malformed native record-defaults journal"),
            })?;
        for inductive in families {
            self.tick()?;
            let Some(entry) = structures.get(&inductive.base.name) else {
                continue;
            };
            // Flat and inherited defaults are absent from the physical-prefix
            // registry. Only the checked record command can identify them.
            for helper in structures.generated_defaults(&inductive.base.name) {
                self.tick()?;
                helpers.insert(helper.clone());
            }
            for (field_idx, field) in entry.fields.iter().enumerate() {
                self.tick()?;
                helpers.insert(field.projection.clone());
                if let Ok(index) = u32::try_from(field_idx)
                    && let Some(default_helper) = defaults.helper(&inductive.base.name, index)
                {
                    helpers.insert(default_helper.clone());
                }
            }
            if let Some(ctor) = inductive.ctors.first() {
                helpers.insert(Name::str(ctor.clone(), "_flat_ctor"));
            }
        }
        Ok(helpers)
    }

    fn missing_inductive_compiler_constant(
        &mut self,
        block: &fln_kernel::InductiveBlock,
    ) -> Result<Option<Marker>, IngressError> {
        for inductive in &block.types {
            // v4.36 LCNF/ToImpureType.lean, compileInductives: the pin
            // caches every constructor's mono type, but calls setCtorLayout
            // only for a family whose result sort is not Prop. Check each
            // admitted telescope separately, including in mutual blocks.
            if self
                .type_parameter_sort(&inductive.base.type_)?
                .is_some_and(|level| level.is_zero())
            {
                continue;
            }
            for ctor_name in &inductive.ctors {
                let Some(ConstantInfo::Ctor(ctor)) = self.environment.find(ctor_name) else {
                    continue;
                };
                let mut context = Vec::new();
                let mut current = ctor.base.type_.clone();
                let total_binders = (ctor.num_params as usize)
                    .checked_add(ctor.num_fields as usize)
                    .ok_or_else(|| unsupported("constructor binder count overflow"))?;
                for binder_index in 0..total_binders {
                    self.tick()?;
                    let normal = self.type_head(&current)?;
                    let ExprNode::ForallE {
                        binder_type, body, ..
                    } = normal.node()
                    else {
                        break;
                    };
                    if binder_index >= ctor.num_params as usize
                        && let Some(marker) = self
                            .compiler_carrier_marker(binder_type, &context, 0)?
                            .filter(|marker| !self.environment.contains(&marker.name()))
                    {
                        return Ok(Some(marker));
                    }
                    self.proof_context_depth(context.len().saturating_add(1))?;
                    reserve(&mut context, self.limits.max_context_depth)?;
                    context.push(binder_type.clone());
                    current = body.clone();
                }
            }
        }
        Ok(None)
    }

    fn missing_compiler_signature_constant(
        &mut self,
        base: &fln_env::constants::ConstantVal,
        value: Option<&Expr>,
    ) -> Result<Option<Marker>, IngressError> {
        // shouldGenerateCode does not compile proofs/type formers. The
        // original telescope is retained so local proposition carriers are
        // classified by their checked types, rather than identifier spelling.
        if self.is_noncomputable_name(&base.name)? || self.compiler_irrelevant_type(&base.type_)? {
            return Ok(None);
        }
        let external = self.has_extern_attribute(&base.name)?;
        if !external
            && (self.compiler_macro_inline(&base.name)?
                || self.implementations()?.get(&base.name).is_some())
        {
            return Ok(None);
        }
        let mut context = Vec::new();
        let mut current = base.type_.clone();
        let mut parameter_missing = None;
        let mut relevant = Vec::new();
        loop {
            self.tick()?;
            let normal = self.type_head(&current)?;
            match normal.node() {
                ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    let marker = self.compiler_carrier_marker(binder_type, &context, 0)?;
                    // An unboxed field can itself have an erased carrier. Only
                    // a proof or type parameter is known unused from its domain.
                    let erased = matches!(marker, Some(Marker::Erased))
                        && self.compiler_irrelevant_type_in(binder_type, &context)?;
                    reserve(&mut relevant, self.limits.max_context_depth)?;
                    relevant.push(!erased);
                    if parameter_missing.is_none() {
                        parameter_missing =
                            marker.filter(|marker| !self.environment.contains(&marker.name()));
                    }
                    self.proof_context_depth(context.len().saturating_add(1))?;
                    reserve(&mut context, self.limits.max_context_depth)?;
                    context.push(binder_type.clone());
                    current = body.clone();
                }
                _ => {
                    // ReduceArity.lean emits the reduced entry before its
                    // wrapper. It keeps a dummy argument when no parameters
                    // remain, but leaves actual constants and externs alone.
                    if !external
                        && !context.is_empty()
                        && !self.environment.contains(&Marker::Void.name())
                        && self.entry_uses_no_parameter(value, &relevant)?
                    {
                        return Ok(Some(Marker::Void));
                    }
                    let result_missing = self
                        .compiler_carrier_marker(&normal, &context, 0)?
                        .filter(|marker| !self.environment.contains(&marker.name()));
                    // The polymorphic identity's reduced entry needs lcAny
                    // before its wrapper's erased parameter. Concrete-return
                    // entries retain the first missing parameter prerequisite.
                    return Ok(if external {
                        // Externs have their declared parameter array directly,
                        // without a reduced native entry preceding a wrapper.
                        parameter_missing.or(result_missing)
                    } else {
                        result_missing.or(parameter_missing)
                    });
                }
            }
        }
    }

    /// Whether the reduced entry keeps none of its parameters.
    ///
    /// ReduceArity.lean reads mono code: `macroInline` has already unfolded
    /// calls over their unevaluated arguments, dead local values are gone, and
    /// types and proofs are erased. A parameter mentioned only in one of those
    /// places is therefore unused. Later simplification can only remove more
    /// uses, so a body found unused here is unused in the pin as well.
    ///
    /// A shorter lambda spine may return a function which uses its remaining
    /// arguments. Do not infer non-use in that case.
    fn entry_uses_no_parameter(
        &mut self,
        value: Option<&Expr>,
        relevant: &[bool],
    ) -> Result<bool, IngressError> {
        if !relevant.contains(&true) {
            return Ok(true);
        }
        let Some(mut current) = value else {
            return Ok(false);
        };
        for _ in relevant {
            self.tick()?;
            while let ExprNode::MData { expr, .. } = current.node() {
                self.tick()?;
                current = expr;
            }
            let ExprNode::Lam { body, .. } = current.node() else {
                return Ok(false);
            };
            current = body;
        }
        // Each term is visited once per binder depth.
        let mut visited = HashSet::new();
        let mut stack = vec![(current.clone(), 0_u32)];
        while let Some((expr, depth)) = stack.pop() {
            self.tick()?;
            if expr.loose_bvar_range() <= depth || !visited.insert((expr.clone(), depth)) {
                continue;
            }
            let below = depth
                .checked_add(1)
                .ok_or_else(|| unsupported("compiler body binder depth"))?;
            reserve(&mut stack, self.limits.max_nodes)?;
            match expr.node() {
                ExprNode::BVar { idx } => {
                    // The last parameter is the innermost binder.
                    let from_last = (idx - depth) as usize;
                    if relevant
                        .iter()
                        .rev()
                        .nth(from_last)
                        .copied()
                        .unwrap_or(true)
                    {
                        return Ok(false);
                    }
                }
                ExprNode::App { .. } => {
                    let (head, args) = self.spine(&expr)?;
                    if let Some(inlined) = self.macro_inline(&head, &args)? {
                        stack.push((inlined, depth));
                        continue;
                    }
                    stack.push((head, depth));
                    for arg in args {
                        reserve(&mut stack, self.limits.max_nodes)?;
                        stack.push((arg, depth));
                    }
                }
                ExprNode::Lam { body, .. } => stack.push((body.clone(), below)),
                ExprNode::LetE { value, body, .. } => {
                    stack.push((body.clone(), below));
                    if body.has_loose_bvar(0) {
                        reserve(&mut stack, self.limits.max_nodes)?;
                        stack.push((value.clone(), depth));
                    }
                }
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                    stack.push((expr.clone(), depth));
                }
                ExprNode::ForallE { .. }
                | ExprNode::Sort { .. }
                | ExprNode::Const { .. }
                | ExprNode::FVar { .. }
                | ExprNode::MVar { .. }
                | ExprNode::Lit { .. } => {}
            }
        }
        Ok(true)
    }

    fn trivial_structure_relevant_field(
        &mut self,
        inductive: &fln_env::constants::InductiveVal,
    ) -> Result<Option<TrivialStructureField>, IngressError> {
        if is_runtime_builtin_type(&inductive.base.name)
            || inductive.is_unsafe
            || inductive.is_rec
            || inductive.ctors.len() != 1
        {
            return Ok(None);
        }
        if matches!(
            self.type_parameter_sort(&inductive.base.type_)?,
            Some(level) if level == fln_core::level::Level::zero()
        ) {
            return Ok(None);
        }
        let Some(ConstantInfo::Ctor(ctor)) = self.environment.find(&inductive.ctors[0]) else {
            return Ok(None);
        };
        let ctor_type = ctor.base.type_.clone();
        let ctor_level_params = ctor.base.level_params.clone();
        let num_params = ctor.num_params as usize;
        let mut context = Vec::new();
        let mut current = ctor_type.clone();
        let mut relevant: Option<usize> = None;
        let total_binders = num_params
            .checked_add(ctor.num_fields as usize)
            .ok_or_else(|| unsupported("constructor binder count overflow"))?;
        for binder_index in 0..total_binders {
            self.tick()?;
            let normal = self.type_head(&current)?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = normal.node()
            else {
                return Ok(None);
            };
            if binder_index >= num_params {
                let irrelevant = self.type_parameter(binder_type)?
                    || self.proposition_type(binder_type, &context)?;
                if !irrelevant {
                    if relevant.is_some() {
                        return Ok(None);
                    }
                    relevant = Some(binder_index - num_params);
                }
            }
            self.proof_context_depth(context.len().saturating_add(1))?;
            reserve(&mut context, self.limits.max_context_depth)?;
            context.push(binder_type.clone());
            current = body.clone();
        }
        Ok(relevant.map(|field_index| TrivialStructureField {
            ctor_type,
            ctor_level_params,
            num_params,
            field_index,
        }))
    }

    fn instantiated_trivial_field(
        &mut self,
        field: &TrivialStructureField,
        levels: &[fln_core::level::Level],
        args: &[Expr],
        context: &mut Vec<Expr>,
    ) -> Result<Option<Expr>, IngressError> {
        let Some(parameters) = args.get(..field.num_params) else {
            return Ok(None);
        };
        let mut ty = self.universe_instance(&field.ctor_type, &field.ctor_level_params, levels)?;
        for arg in parameters {
            self.tick()?;
            let head = self.type_head(&ty)?;
            let ExprNode::ForallE { body, .. } = head.node() else {
                return Ok(None);
            };
            ty = self.substitution(body, arg)?;
        }
        for step in 0..=field.field_index {
            self.tick()?;
            let head = self.type_head(&ty)?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = head.node()
            else {
                return Ok(None);
            };
            if step == field.field_index {
                return Ok(Some(binder_type.clone()));
            }
            self.proof_context_depth(context.len().saturating_add(1))?;
            reserve(context, self.limits.max_context_depth)?;
            context.push(binder_type.clone());
            ty = body.clone();
        }
        Ok(None)
    }

    /// Snapshot the work charged across a sequence of related field and
    /// projection queries, including a partially matched calling convention.
    pub(crate) fn compiler_work(&self) -> usize {
        self.visited
    }

    /// A closure may pass a sum through without ever inspecting its layout.
    /// A nullary constructor and a constructor with a live field suffice to
    /// establish the tagged-or-object representation. This conveys no right
    /// to read, synthesize, or change any of the payloads (including caches).
    pub(crate) fn source_mixed_sum(&mut self, ty: &Expr) -> Result<bool, IngressError> {
        let normal = self.type_head(ty)?;
        let ExprNode::Const { name, levels } = normal.node() else {
            return Ok(false);
        };
        let Some(ConstantInfo::Induct(family)) = self.environment.find(name) else {
            return Ok(false);
        };
        if !levels.is_empty()
            || family.is_unsafe
            || is_runtime_builtin_type(name)
            || !matches!(family.base.type_.node(), ExprNode::Sort { level } if level.is_never_zero())
        {
            return Ok(false);
        }
        let mut tag = false;
        let mut object = false;
        for constructor in &family.ctors {
            self.tick()?;
            let Some(ConstantInfo::Ctor(c)) = self.environment.find(constructor) else {
                return Ok(false);
            };
            if c.num_fields == 0 {
                tag = true;
            } else if let ExprNode::ForallE { binder_type, .. } = c.base.type_.node()
                && !self.compiler_irrelevant_type(binder_type)?
            {
                object = true;
            }
            if tag && object {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Check value indices before erasing a trivial wrapper. An index can
    /// contain literals built by a reducible constructor factory. Follow
    /// the checked factory body and inspect every argument, even unused ones.
    pub(crate) fn source_inert_index(&mut self, index: &Expr) -> Result<bool, IngressError> {
        let mut pending = vec![index.clone()];
        while let Some(term) = pending.pop() {
            let (head, args) = self.spine(&term)?;
            match head.node() {
                ExprNode::BVar { .. } | ExprNode::Lit { .. } | ExprNode::Sort { .. }
                    if args.is_empty() =>
                {
                    continue;
                }
                ExprNode::Const { name, .. } => match self.environment.find(name) {
                    Some(ConstantInfo::Induct(_)) => continue,
                    Some(ConstantInfo::Ctor(ctor))
                        if !ctor.is_unsafe
                            && args.len()
                                == ctor.num_params as usize + ctor.num_fields as usize => {}
                    Some(ConstantInfo::Defn(def)) if self.type_parameter(&def.base.type_)? => {
                        continue;
                    }
                    Some(ConstantInfo::Defn(_)) if args.len() == 1 => {
                        let Some(value) = self.projection_body(&head)? else {
                            return Ok(false);
                        };
                        let ExprNode::Lam { body, .. } = value.node() else {
                            return Ok(false);
                        };
                        let (ctor, _) = self.spine(body)?;
                        if !matches!(ctor.node(), ExprNode::Const { name, .. }
                            if matches!(self.environment.find(name), Some(ConstantInfo::Ctor(_))))
                        {
                            return Ok(false);
                        }
                        reserve(&mut pending, self.limits.max_nodes)?;
                        pending.push(body.clone());
                    }
                    _ => return Ok(false),
                },
                _ => return Ok(false),
            }
            for arg in args {
                reserve(&mut pending, self.limits.max_nodes)?;
                pending.push(arg);
            }
        }
        Ok(true)
    }

    pub(crate) fn source_field(
        &mut self,
        ty: &Expr,
    ) -> Result<(Option<SourceField>, usize), IngressError> {
        let before = self.visited;
        let (head, args) = self.spine(ty)?;
        let result = if let ExprNode::Const { name, levels } = head.node()
            && let Some(ConstantInfo::Induct(family)) = self.environment.find(name)
            && family.num_indices == 0
            && args.len() == family.num_params as usize
            && let [ctor] = family.ctors.as_slice()
            && let Some(ConstantInfo::Ctor(c)) = self.environment.find(ctor)
            && !c.is_unsafe
            && c.num_params == family.num_params
            && let Some(field) = self.trivial_structure_relevant_field(family)?
            && field.field_index == 0
            && let Some(instantiated) =
                self.instantiated_trivial_field(&field, levels, &args, &mut Vec::new())?
            && self.computed_family_for_type(name)?.is_none()
        {
            Some(SourceField {
                family: name.clone(),
                constructor: ctor.clone(),
                parameters: args.len(),
                fields: c.num_fields as usize,
                // The codomain of a dependent callback may beta-reduce
                // under its binder after substituting a constant family.
                ty: self.normalize_type(&instantiated)?,
            })
        } else {
            None
        };
        Ok((result, self.visited - before))
    }

    /// Accept only the admitted executable body, including through aliases.
    pub(crate) fn projection_body(&mut self, head: &Expr) -> Result<Option<Expr>, IngressError> {
        self.tick()?;
        if let ExprNode::Const { name, levels } = head.node()
            && let Some(ConstantInfo::Defn(def)) = self.environment.find(name)
            && def.safety == DefinitionSafety::Safe
            && def.base.level_params.len() == levels.len()
            && !self.has_implementation(name)?
            && !self.has_extern_attribute(name)?
            && !self.is_noncomputable_name(name)?
        {
            Ok(Some(def.value.clone()))
        } else {
            Ok(None)
        }
    }

    /// A projection name is insufficient evidence for eliminating a call.
    /// Check the entire body and recover its real family and field index.
    pub(crate) fn source_projection(
        &mut self,
        head: &Expr,
        arity: usize,
    ) -> Result<Option<(Name, u64)>, IngressError> {
        let Some(mut body) = self.projection_body(head)? else {
            return Ok(None);
        };
        if matches!(body.node(), ExprNode::Const { .. }) {
            let Some(target) = self.projection_body(&body)? else {
                return Ok(None);
            };
            body = target;
        }
        for _ in 0..arity {
            self.tick()?;
            let ExprNode::Lam { body: next, .. } = body.node() else {
                return Ok(None);
            };
            body = next.clone();
        }
        if let ExprNode::Proj {
            struct_name,
            idx,
            expr,
        } = body.node()
            && matches!(expr.node(), ExprNode::BVar { idx: 0 })
            && let Some(ConstantInfo::Induct(family)) = self.environment.find(struct_name)
            && family.num_params as usize + 1 == arity
            && family.num_indices == 0
            && !family.is_unsafe
            && !family.is_rec
            && self.computed_family_for_type(struct_name)?.is_none()
        {
            return Ok(Some((struct_name.clone(), *idx)));
        }
        Ok(None)
    }

    /// Erasing the carrier alone does not license discarding a computation.
    /// Require a checked, saturated constructor whose sole field itself is
    /// a proof or type former after substitution. There is then no executable
    /// argument left to evaluate, even when the field is a function.
    pub(crate) fn erased_constructor_entry(
        &mut self,
        ty: &Expr,
        value: &Expr,
    ) -> Result<(bool, usize), IngressError> {
        let before = self.visited;
        let (field, _) = self.source_field(ty)?;
        let (constructor, values) = self.spine(value)?;
        let erased = matches!(field, Some(field)
            if field.fields == 1
                && values.len() == field.parameters.saturating_add(1)
                && matches!(constructor.node(), ExprNode::Const { name, .. } if *name == field.constructor)
                && self.compiler_irrelevant_type(&field.ty)?);
        Ok((erased, self.visited - before))
    }

    fn compiler_carrier_marker(
        &mut self,
        type_: &Expr,
        context: &[Expr],
        unbox_depth: usize,
    ) -> Result<Option<Marker>, IngressError> {
        const MAX_UNBOX_DEPTH: usize = 32;
        if self.type_parameter(type_)? || self.proposition_type(type_, context)? {
            return Ok(Some(Marker::Erased));
        }
        let normal = self.type_head(type_)?;
        if matches!(normal.node(), ExprNode::ForallE { .. }) {
            // ToImpureType maps an arrow to a closure representation without
            // inspecting the runtime representation of its arguments.
            return Ok(None);
        }
        let (head, args) = self.spine(&normal)?;
        if let ExprNode::Const { name, levels } = head.node()
            && let Some(ConstantInfo::Induct(inductive)) = self.environment.find(name)
        {
            // ToImpureType unboxes trivial single-constructor single-relevant-field
            // structures (`LCNF/ToImpureType.lean:152-158`), so `Wrap Type` inspects
            // its unboxed field type (`Type` -> `lcErased`).
            if unbox_depth < MAX_UNBOX_DEPTH
                && let Some(trivial) = self.trivial_structure_relevant_field(inductive)?
            {
                let mut field_context = context.to_vec();
                if let Some(field_type) =
                    self.instantiated_trivial_field(&trivial, levels, &args, &mut field_context)?
                {
                    return self.compiler_carrier_marker(
                        &field_type,
                        &field_context,
                        unbox_depth + 1,
                    );
                }
            }
            return Ok(None);
        }
        // A local type variable, abstract type axiom, stuck type projection,
        // or a type-family application has lost its dependency in mono code.
        Ok(Some(Marker::Any))
    }

    pub(super) fn compiler_aux_recursors(
        &mut self,
    ) -> Result<fln_elab::aux_recursors::AuxRecursors, IngressError> {
        self.tick_table()?;
        fln_elab::aux_recursors::AuxRecursors::read(self.environment).map_err(|error| match error {
            fln_elab::aux_recursors::AuxRecursorError::Limit => {
                IngressError::MetadataResourceExhausted {
                    kind: "native auxiliary-recursor journal capacity",
                }
            }
            _ => unsupported("malformed native auxiliary-recursor journal"),
        })
    }

    pub(super) fn compiler_macro_inline(
        &mut self,
        declaration: &Name,
    ) -> Result<bool, IngressError> {
        if self.macro_inline.is_none() {
            use fln_elab::macro_inline::{Kind, MacroInlineError, read_kind_arc};
            self.tick_table()?;
            // A failed read never populates the cache, and never means "nothing is tagged".
            let names = read_kind_arc(self.environment, Kind::MacroInline).map_err(|error| {
                if matches!(error, MacroInlineError::Limit) {
                    IngressError::MetadataResourceExhausted {
                        kind: "native macro_inline journal capacity",
                    }
                } else {
                    unsupported("malformed native macro_inline journal")
                }
            })?;
            self.macro_inline = Some(names);
        }
        Ok(self
            .macro_inline
            .as_ref()
            .is_some_and(|names| names.contains(declaration)))
    }

    /// The charge for reading one of the environment's attribute tables. They are read once for
    /// all programs and have limits of their own; a program pays for what it looks up. If it paid
    /// for the rows, what it may do would depend on how much is imported beside what it uses.
    pub(super) fn tick_table(&mut self) -> Result<(), IngressError> {
        self.tick()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::level::Level;
    use fln_env::constants::{ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints};

    #[test]
    fn what_is_shared_in_memory_does_not_change_what_a_scan_for_parameters_costs() {
        let environment = Environment::new();
        let constant = |label| Expr::const_(name(label), Vec::new());
        // The scan enters what mentions a parameter; the first one here has no use at run time.
        let part = || Expr::app(constant("f"), Expr::bvar(1).unwrap());
        let pair = |a, b| Expr::app(Expr::app(constant("pair"), a), b);
        let shared = pair(part(), part());
        let costs = [
            pair(shared.clone(), shared),
            pair(pair(part(), part()), pair(part(), part())),
        ]
        .map(|body| {
            let binder = |body| Expr::lam(name("x"), constant("Nat"), body, BinderInfo::Default);
            let value = binder(binder(body));
            let mut preparation = Preparation::new(&environment, IngressLimits::default());
            assert!(
                preparation
                    .entry_uses_no_parameter(Some(&value), &[false, true])
                    .unwrap()
            );
            preparation.visited
        });
        assert_eq!(costs[0], costs[1]);
    }

    #[test]
    fn attributes_of_declarations_that_a_program_does_not_use_cost_it_nothing() {
        let axiom = |environment: &Environment, label: &str| {
            environment
                .add_decl(ConstantInfo::Axiom(fln_env::constants::AxiomVal {
                    base: ConstantVal {
                        name: name(label),
                        level_params: Vec::new(),
                        type_: Expr::sort(Level::one()),
                    },
                    is_unsafe: false,
                }))
                .unwrap()
        };
        let tag = |environment: &Environment, label: &str| {
            let environment = axiom(environment, label);
            let label = name(label);
            let environment =
                fln_elab::externs::register(&environment, &label, Vec::new()).unwrap();
            let environment =
                fln_elab::implemented_by::register(&environment, &label, &name("other")).unwrap();
            fln_elab::noncomputable::register(&environment, &label).unwrap()
        };
        let costs = [1usize, 200].map(|others| {
            let mut environment = axiom(&axiom(&Environment::new(), "other"), "plain");
            environment = tag(&environment, "used");
            for index in 0..others {
                environment = tag(
                    &environment,
                    &format!("a long name that no program mentions{index}"),
                );
            }
            let mut preparation = Preparation::new(&environment, IngressLimits::default());
            for (label, tagged) in [("used", true), ("plain", false)] {
                let label = name(label);
                assert_eq!(preparation.has_extern_attribute(&label).unwrap(), tagged);
                assert_eq!(preparation.has_implementation(&label).unwrap(), tagged);
                assert_eq!(preparation.is_noncomputable_name(&label).unwrap(), tagged);
                assert!(!preparation.compiler_macro_inline(&label).unwrap());
            }
            preparation.visited
        });
        assert_eq!(costs[0], costs[1]);
    }

    #[test]
    fn compiler_type_transparency_is_isolated_and_resource_bounded() {
        let proposition = Expr::sort(Level::zero());
        let mut environment = Environment::new();
        for (label, safety, value) in [
            ("UnsafeAlias", DefinitionSafety::Unsafe, proposition.clone()),
            (
                "PartialAlias",
                DefinitionSafety::Partial,
                proposition.clone(),
            ),
            (
                "RecursiveAlias",
                DefinitionSafety::Unsafe,
                Expr::const_(name("RecursiveAlias"), Vec::new()),
            ),
        ] {
            environment = environment
                .add_decl(ConstantInfo::Defn(DefinitionVal {
                    base: ConstantVal {
                        name: name(label),
                        level_params: Vec::new(),
                        type_: Expr::sort(Level::one()),
                    },
                    value,
                    hints: ReducibilityHints::Opaque,
                    safety,
                    all: Vec::new(),
                }))
                .unwrap();
        }
        let alias = Expr::const_(name("UnsafeAlias"), Vec::new());
        let partial = Expr::const_(name("PartialAlias"), Vec::new());
        let mut ordinary = Preparation::new(&environment, IngressLimits::default());
        assert_eq!(ordinary.type_head(&alias).unwrap(), alias);
        let mut signature = Preparation::new(&environment, IngressLimits::default());
        signature.compiler_signature_type_aliases = true;
        assert_eq!(signature.type_head(&alias).unwrap(), proposition);
        assert_eq!(signature.type_head(&partial).unwrap(), partial);
        // Neither the admitted world nor an existing ordinary memo table was
        // changed by the more transparent signature query.
        assert_eq!(ordinary.type_head(&alias).unwrap(), alias);
        assert_eq!(
            Preparation::new(&environment, IngressLimits::default())
                .type_head(&alias)
                .unwrap(),
            alias,
        );

        let mut bounded = Preparation::new(
            &environment,
            IngressLimits {
                max_nodes: 64,
                ..IngressLimits::default()
            },
        );
        bounded.compiler_signature_type_aliases = true;
        assert!(matches!(
            bounded.type_head(&Expr::const_(name("RecursiveAlias"), Vec::new())),
            Err(IngressError::ResourceLimit {
                resource: IngressResource::Nodes,
                ..
            }),
        ));
    }
}
