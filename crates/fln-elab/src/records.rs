//! Candidate generation for nonrecursive records and classes.
//!
//! This module owns no admission authority. The generated block (including its
//! proposed eliminator) and each projection must pass the ordinary kernel and
//! the caller's independent-checker policy before any successor is exposed.
pub mod defaults;
pub mod imported;
pub mod inheritance;
pub(crate) mod projection;

/// Recover the static datatype prefix of an admitted, generated field projection.
/// This is an untrusted descriptor, not compilation or declaration authority.
/// Callers must separately preserve explicit implementations, externs and init
/// effects before using it to erase arguments. Ordinary lookalikes return None.
pub fn generated_projection_parameters<E>(
    environment: &fln_env::environment::Environment,
    definition: &fln_env::constants::DefinitionVal,
    tick: impl FnMut() -> Result<(), E>,
) -> Result<Option<usize>, E> {
    projection::generated_projection(environment, definition, tick)
        .map(|projection| projection.map(|projection| projection.parameters))
}

use crate::lctx::LocalDecl;
use fln_core::expr::{BinderInfo, Expr, ExprNode, FVarId};
use fln_core::level::Level;
use fln_core::name::{LeafView, Name};
use fln_env::constants::{
    ConstantVal, ConstructorVal, DefinitionSafety, DefinitionVal, InductiveVal, RecursorRule,
    RecursorVal, ReducibilityHints, TheoremVal,
};
use fln_kernel::{Declaration, InductiveBlock};
use std::collections::{HashMap, HashSet};

/// Written field label to parameter updates. Closing a section preserves
/// local identity even when it shifts binder positions.
pub(crate) type ProjectionBinderOverrides = HashMap<Name, HashMap<FVarId, BinderInfo>>;

/// Field domains refer to parameters and earlier fields by their local IDs.
/// Universe parameters belong to the record, not to its eliminator.
#[derive(Debug, Clone)]
pub struct RecordSpec {
    pub name: Name,
    pub level_params: Vec<Name>,
    pub parameters: Vec<LocalDecl>,
    pub fields: Vec<LocalDecl>,
    pub result_level: Level,
    pub is_class: bool,
}

#[derive(Debug, Clone, Copy)]
pub struct RecordBudget {
    pub max_binders: usize,
    pub max_nodes: usize,
}
impl Default for RecordBudget {
    fn default() -> Self {
        Self {
            max_binders: 256,
            max_nodes: 100_000,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecordError {
    InvalidName,
    DuplicateField,
    /// Two default value overrides for the same inherited field in one structure.
    DuplicateDefaultValue(Name),
    InvalidTelescope,
    UnsupportedSort,
    NonProofField,
    ResourceLimit,
    /// Two parents share a field at types that are not definitionally equal.
    ParentFieldMismatch,
}
impl std::fmt::Display for RecordError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Self::DuplicateDefaultValue(name) = self {
            return write!(
                f,
                "A default value for field `{}` has already been set for this structure",
                name.to_display_string()
            );
        }
        f.write_str(match self {
            Self::InvalidName => "record or field has an invalid or reserved name",
            Self::DuplicateField => "duplicate record field",
            Self::DuplicateDefaultValue(_) => unreachable!("handled above"),
            Self::InvalidTelescope => {
                "record field escapes its preceding telescope or remains unresolved"
            }
            Self::UnsupportedSort => {
                "record generation requires Prop or a determined Type-valued result sort"
            }
            Self::NonProofField => "a field of a Prop-valued record must be a proof",
            Self::ResourceLimit => "record generation resource limit reached",
            Self::ParentFieldMismatch => {
                "Field type mismatch: a field two parents share has different types"
            }
        })
    }
}
impl std::error::Error for RecordError {}

pub(crate) struct Builder {
    pub(crate) remaining: usize,
}
impl Builder {
    pub(crate) fn tick(&mut self) -> Result<(), RecordError> {
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or(RecordError::ResourceLimit)?;
        Ok(())
    }
    pub(crate) fn scan(
        &mut self,
        expr: &Expr,
        allowed: &HashSet<FVarId>,
        record: &Name,
    ) -> Result<(), RecordError> {
        if expr.has_loose_bvars() || expr.has_expr_mvar() || expr.has_level_mvar() {
            return Err(RecordError::InvalidTelescope);
        }
        let mut work = vec![expr];
        let mut seen = HashSet::new();
        while let Some(term) = work.pop() {
            if !seen.insert(term.allocation_identity()) {
                continue;
            }
            self.tick()?;
            match term.node() {
                ExprNode::FVar { id } if !allowed.contains(id) => {
                    return Err(RecordError::InvalidTelescope);
                }
                ExprNode::Const { name, .. } if name == record => {
                    return Err(RecordError::InvalidTelescope);
                }
                ExprNode::App { f, a } => {
                    work.push(a);
                    work.push(f);
                }
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    work.push(body);
                    work.push(binder_type);
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    work.push(body);
                    work.push(value);
                    work.push(type_);
                }
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => work.push(expr),
                _ => {}
            }
        }
        Ok(())
    }
    pub(crate) fn close(
        &mut self,
        locals: &[LocalDecl],
        mut body: Expr,
        lambda: bool,
        implicit: bool,
    ) -> Result<Expr, RecordError> {
        for local in locals.iter().rev() {
            self.tick()?;
            body = body
                .abstract_fvar(&local.id, 0)
                .map_err(|_| RecordError::InvalidTelescope)?;
            let style = if implicit && local.binder_info == BinderInfo::Default {
                BinderInfo::Implicit
            } else {
                local.binder_info
            };
            body = if lambda {
                Expr::lam(local.user_name.clone(), local.type_.clone(), body, style)
            } else {
                Expr::forall_e(local.user_name.clone(), local.type_.clone(), body, style)
            };
        }
        Ok(body)
    }

    /// The pin's mkProjections resets constructor parameter annotations before
    /// inferring each projection separately. Only outParam (not semiOutParam)
    /// retains the constructor's implicit annotation. Class dictionary parameters
    /// become ordinary implicits so selection happens through the self instance.
    fn projection_parameters(parameters: &[LocalDecl], is_class: bool) -> Vec<LocalDecl> {
        parameters
            .iter()
            .map(|local| {
                let mut local = local.clone();
                let out_param = matches!(local.type_.node(), ExprNode::App { f, .. }
                    if matches!(f.node(), ExprNode::Const { name, .. }
                        if name.parent().is_anonymous()
                            && matches!(name.leaf_view(), LeafView::Str("outParam"))));
                local.binder_info = match local.binder_info {
                    BinderInfo::InstImplicit if !is_class => BinderInfo::InstImplicit,
                    BinderInfo::InstImplicit => BinderInfo::Implicit,
                    BinderInfo::Default if out_param => BinderInfo::Implicit,
                    info if out_param => info,
                    _ => BinderInfo::Default,
                };
                local
            })
            .collect()
    }

    /// Whether a parameter can be recovered from an explicit argument or the
    /// result, including transitively through implicit arguments. This is the
    /// pin's hasLooseBVarInExplicitDomain with considerRange=true, walked with
    /// an explicit stack and the record budget instead of host recursion.
    fn inferable_parameter(&mut self, body: &Expr) -> Result<bool, RecordError> {
        let mut work = vec![(body, 0u32)];
        let mut seen = HashSet::new();
        while let Some((term, index)) = work.pop() {
            self.tick()?;
            if !seen.insert((term.allocation_identity(), index)) {
                continue;
            }
            match term.node() {
                ExprNode::ForallE {
                    binder_type,
                    body,
                    binder_info,
                    ..
                } => {
                    if binder_type.has_loose_bvar(index) {
                        if *binder_info == BinderInfo::Default {
                            return Ok(true);
                        }
                        work.push((body, 0));
                    }
                    work.push((
                        body,
                        index.checked_add(1).ok_or(RecordError::ResourceLimit)?,
                    ));
                }
                _ if term.has_loose_bvar(index) => return Ok(true),
                _ => {}
            }
        }
        Ok(false)
    }

    fn infer_projection_type(&mut self, type_: Expr, count: usize) -> Result<Expr, RecordError> {
        let mut parameters = Vec::with_capacity(count);
        let mut result = type_;
        for _ in 0..count {
            self.tick()?;
            let ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } = result.node()
            else {
                return Err(RecordError::InvalidTelescope);
            };
            parameters.push((binder_name.clone(), binder_type.clone(), *binder_info));
            result = body.clone();
        }
        // Inner annotations must be inferred first: they decide whether an
        // outer parameter occurs in an explicit, rather than implicit, domain.
        for (name, domain, mut info) in parameters.into_iter().rev() {
            self.tick()?;
            if info == BinderInfo::Default && self.inferable_parameter(&result)? {
                info = BinderInfo::Implicit;
            }
            result = Expr::forall_e(name, domain, result, info);
        }
        Ok(result)
    }

    /// Match the kernel's consumeTypeAnnotations rule on generated telescope
    /// locals. Keep source class/constructor annotations intact: instance search
    /// reads them from the class declaration, not from its eliminator.
    pub(crate) fn recursor_type(&mut self, type_: &Expr) -> Result<Expr, RecordError> {
        let mut type_ = type_.clone();
        loop {
            self.tick()?;
            let mut head = &type_;
            let mut arguments = Vec::new();
            while let ExprNode::App { f, a } = head.node() {
                self.tick()?;
                arguments.push(a);
                head = f;
            }
            let ExprNode::Const { name, .. } = head.node() else {
                break;
            };
            if !name.parent().is_anonymous() {
                break;
            }
            let recognized = match name.leaf_view() {
                LeafView::Str("outParam" | "semiOutParam") => arguments.len() == 1,
                LeafView::Str("optParam" | "autoParam") => arguments.len() == 2,
                _ => false,
            };
            if !recognized {
                break;
            }
            // The spine was collected in reverse application order.
            type_ = (*arguments
                .last()
                .expect("recognized annotation has arguments"))
            .clone();
        }
        Ok(type_)
    }

    pub(crate) fn recursor_locals(
        &mut self,
        locals: &[LocalDecl],
    ) -> Result<Vec<LocalDecl>, RecordError> {
        let mut normalized = Vec::with_capacity(locals.len());
        for local in locals {
            let mut local = local.clone();
            local.type_ = self.recursor_type(&local.type_)?;
            normalized.push(local);
        }
        Ok(normalized)
    }
}
pub(crate) fn fresh(
    used: &mut HashSet<FVarId>,
    user_name: &str,
    type_: Expr,
    style: BinderInfo,
) -> LocalDecl {
    let mut ordinal = 0;
    let id = loop {
        let id = FVarId(Name::num(Name::from_components(["_fln_record"]), ordinal));
        if used.insert(id.clone()) {
            break id;
        }
        ordinal += 1;
    };
    LocalDecl {
        id,
        user_name: Name::from_components([user_name]),
        type_,
        value: None,
        binder_info: style,
        index: 0,
    }
}
pub(crate) fn fv(local: &LocalDecl) -> Expr {
    Expr::fvar(local.id.clone())
}
pub(crate) fn app(head: Expr, arguments: impl IntoIterator<Item = Expr>) -> Expr {
    arguments.into_iter().fold(head, Expr::app)
}

/// Generate one block followed by its projections, in field order. Parameters
/// become implicit constructor arguments; projection parameters are inferred from
/// each field's type and receiver. Class projections take an instance-implicit
/// receiver. Source inheritance/defaults are separate
/// elaboration features, not silently simulated by this builder.
pub fn record_declarations(
    spec: &RecordSpec,
    budget: RecordBudget,
) -> Result<Vec<Declaration>, RecordError> {
    record_declarations_with_constructor(spec, &Name::from_components(["mk"]), budget)
}

/// Generate a record using the constructor name written after its header.
/// The name is a suffix relative to the record, as in the pin's `expandCtor`;
/// qualified suffixes retain every component in the recursor's minor binder.
/// The ordinary builder above retains the default `mk` API for callers that
/// do not elaborate an explicit source constructor.
pub fn record_declarations_with_constructor(
    spec: &RecordSpec,
    constructor_name: &Name,
    budget: RecordBudget,
) -> Result<Vec<Declaration>, RecordError> {
    if spec.name.is_anonymous() || constructor_name.is_anonymous() {
        return Err(RecordError::InvalidName);
    }
    if spec.parameters.len().saturating_add(spec.fields.len()) > budget.max_binders
        || spec.level_params.len() > budget.max_binders
    {
        return Err(RecordError::ResourceLimit);
    }
    let projections: Vec<_> = spec
        .fields
        .iter()
        .map(|field| spec.name.append_core(&field.user_name))
        .collect();
    record_declarations_with_member_names(
        spec,
        &spec.name.append_core(constructor_name),
        &projections,
        &ProjectionBinderOverrides::new(),
        budget,
    )
}

/// Source visibility can give a constructor or projection a private name outside
/// the family's namespace. These identities affect only generated candidates;
/// the complete block and every projection still require ordinary admission.
pub(crate) fn record_declarations_with_member_names(
    spec: &RecordSpec,
    constructor_name: &Name,
    projection_names: &[Name],
    overrides: &ProjectionBinderOverrides,
    budget: RecordBudget,
) -> Result<Vec<Declaration>, RecordError> {
    let ctor = constructor_name.clone();
    let rec = Name::str(spec.name.clone(), "rec");
    if spec.name.is_anonymous() || ctor.is_anonymous() || ctor == spec.name || ctor == rec {
        return Err(RecordError::InvalidName);
    }
    if spec.parameters.len().saturating_add(spec.fields.len()) > budget.max_binders
        || spec.level_params.len() > budget.max_binders
    {
        return Err(RecordError::ResourceLimit);
    }
    if projection_names.len() != spec.fields.len() {
        return Err(RecordError::InvalidTelescope);
    }
    let proposition = spec.result_level.normalize_fixpoint().is_zero();
    if spec.result_level.has_mvar() || (!proposition && !spec.result_level.is_never_zero()) {
        return Err(RecordError::UnsupportedSort);
    }
    let mut builder = Builder {
        remaining: budget.max_nodes,
    };
    let mut used = HashSet::new();
    let mut labels = HashSet::new();
    let mut members = HashSet::from([spec.name.clone(), ctor.clone(), rec.clone()]);
    for (field, name) in spec.fields.iter().zip(projection_names) {
        builder.tick()?;
        let LeafView::Str(label) = field.user_name.leaf_view() else {
            return Err(RecordError::InvalidName);
        };
        if !field.user_name.parent().is_anonymous() || label.is_empty() {
            return Err(RecordError::InvalidName);
        }
        // Two identical source labels normally generate identical projections.
        // Diagnose the duplicate before checking generated member collisions.
        if !labels.insert(&field.user_name) {
            return Err(RecordError::DuplicateField);
        }
        if name.is_anonymous() || !members.insert(name.clone()) {
            return Err(RecordError::InvalidName);
        }
    }
    for local in spec.parameters.iter().chain(&spec.fields) {
        builder.tick()?;
        if local.is_let() || used.contains(&local.id) {
            return Err(RecordError::InvalidTelescope);
        }
        builder.scan(&local.type_, &used, &spec.name)?;
        used.insert(local.id.clone());
    }
    let params = u32::try_from(spec.parameters.len()).map_err(|_| RecordError::ResourceLimit)?;
    let fields = u32::try_from(spec.fields.len()).map_err(|_| RecordError::ResourceLimit)?;
    let levels: Vec<_> = spec
        .level_params
        .iter()
        .cloned()
        .map(Level::param)
        .collect();
    // This is the kernel's fresh elimination-universe naming convention.
    let mut elim = Name::from_components(["u"]);
    let mut ordinal = 1;
    while spec.level_params.contains(&elim) {
        builder.tick()?;
        elim = Name::from_components([format!("u_{ordinal}").as_str()]);
        ordinal += 1;
    }
    let rec_parameters = builder.recursor_locals(&spec.parameters)?;
    let rec_fields = builder.recursor_locals(&spec.fields)?;
    let record_type = app(
        Expr::const_(spec.name.clone(), levels.clone()),
        spec.parameters.iter().map(fv),
    );
    let constructor = app(
        Expr::const_(ctor.clone(), levels.clone()),
        spec.parameters.iter().chain(&spec.fields).map(fv),
    );
    let major = fresh(&mut used, "t", record_type.clone(), BinderInfo::Default);
    let motive_type = builder.close(
        std::slice::from_ref(&major),
        Expr::sort(Level::param(elim.clone())),
        false,
        false,
    )?;
    let motive = fresh(&mut used, "motive", motive_type, BinderInfo::Default);
    let minor_type = builder.close(
        &rec_fields,
        Expr::app(fv(&motive), constructor),
        false,
        false,
    )?;
    let mut minor = fresh(&mut used, "mk", minor_type, BinderInfo::Default);
    // kernel/inductive.cpp replaces a matching family prefix with anonymous.
    // A private constructor of a public family has no such prefix.
    let mut suffix = Vec::new();
    let mut cursor = ctor.clone();
    while !cursor.is_anonymous() && cursor != spec.name {
        builder.tick()?;
        suffix.push(cursor.clone());
        cursor = cursor.parent();
    }
    minor.user_name = if cursor == spec.name {
        let mut name = Name::anonymous();
        for part in suffix.into_iter().rev() {
            name = match part.leaf_view() {
                LeafView::Str(component) => Name::str(name, component),
                LeafView::Num(component) => Name::num(name, component),
                LeafView::Anonymous => return Err(RecordError::InvalidName),
            };
        }
        name
    } else {
        ctor.clone()
    };
    let rec_type = builder.close(
        std::slice::from_ref(&major),
        Expr::app(fv(&motive), fv(&major)),
        false,
        false,
    )?;
    let rec_type = builder.close(std::slice::from_ref(&minor), rec_type, false, false)?;
    let rec_type = builder.close(std::slice::from_ref(&motive), rec_type, false, true)?;
    let rec_type = builder.close(&rec_parameters, rec_type, false, true)?;
    let rhs = app(fv(&minor), rec_fields.iter().map(fv));
    let rhs = builder.close(&rec_fields, rhs, true, false)?;
    let rhs = builder.close(std::slice::from_ref(&minor), rhs, true, false)?;
    let rhs = builder.close(std::slice::from_ref(&motive), rhs, true, false)?;
    let rhs = builder.close(&rec_parameters, rhs, true, false)?;
    let ctor_type = builder.close(&spec.fields, record_type.clone(), false, false)?;
    let ctor_type = builder.close(&spec.parameters, ctor_type, false, true)?;
    let mut rec_levels = vec![elim];
    rec_levels.extend(spec.level_params.iter().cloned());
    let mut declarations = vec![Declaration::Inductive(InductiveBlock {
        types: vec![InductiveVal {
            base: ConstantVal {
                name: spec.name.clone(),
                level_params: spec.level_params.clone(),
                type_: builder.close(
                    &spec.parameters,
                    Expr::sort(spec.result_level.clone()),
                    false,
                    false,
                )?,
            },
            num_params: params,
            num_indices: 0,
            all: vec![spec.name.clone()],
            ctors: vec![ctor.clone()],
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }],
        ctors: vec![ConstructorVal {
            base: ConstantVal {
                name: ctor.clone(),
                level_params: spec.level_params.clone(),
                type_: ctor_type,
            },
            induct: spec.name.clone(),
            cidx: 0,
            num_params: params,
            num_fields: fields,
            is_unsafe: false,
        }],
        recursors: vec![RecursorVal {
            base: ConstantVal {
                name: rec,
                level_params: rec_levels,
                type_: rec_type,
            },
            all: vec![spec.name.clone()],
            num_params: params,
            num_indices: 0,
            num_motives: 1,
            num_minors: 1,
            rules: vec![RecursorRule {
                ctor,
                nfields: fields,
                rhs,
            }],
            // A proof-only singleton admits large elimination. Both checkers
            // reconstruct that condition from the constructor's actual fields;
            // source elaboration checks their sorts before proposing this block.
            // Only the field-free predicate has the pin's K-target flag.
            k: proposition && spec.fields.is_empty(),
            is_unsafe: false,
        }],
    })];
    let receiver = fresh(
        &mut used,
        "self",
        record_type,
        if spec.is_class {
            BinderInfo::InstImplicit
        } else {
            BinderInfo::Default
        },
    );
    let projection_parameters = Builder::projection_parameters(&spec.parameters, spec.is_class);
    for (index, field) in spec.fields.iter().enumerate() {
        builder.tick()?;
        let mut domain = builder.recursor_type(&field.type_)?;
        // As in the pin's mkProjections, later domains retain named projections
        // of the same receiver. Raw Expr::proj belongs in the projection body:
        // putting it here loses the named type expression that instance
        // synthesis must preserve (for example, OfNat package.carrier).
        for (prior_field, projection_name) in
            spec.fields[..index].iter().zip(&projection_names[..index])
        {
            builder.tick()?;
            let mut projection = Expr::const_(projection_name.clone(), levels.clone());
            for parameter in &spec.parameters {
                builder.tick()?;
                projection = Expr::app(projection, fv(parameter));
            }
            builder.tick()?;
            projection = Expr::app(projection, fv(&receiver));
            domain = domain
                .abstract_fvar(&prior_field.id, 0)
                .map_err(|_| RecordError::InvalidTelescope)?;
            domain = domain
                .subst_loose(0, &[projection])
                .map_err(|_| RecordError::InvalidTelescope)?;
        }
        let type_ = builder.close(std::slice::from_ref(&receiver), domain, false, false)?;
        let type_ = builder.close(&projection_parameters, type_, false, false)?;
        let mut type_ = builder.infer_projection_type(type_, projection_parameters.len())?;
        if let Some(updates) = overrides.get(&field.user_name) {
            // mkProjections applies these only to the inferred type. Applying
            // them earlier would change inference for other parameters.
            let mut telescope = Vec::with_capacity(projection_parameters.len());
            for parameter in &projection_parameters {
                builder.tick()?;
                let ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    binder_info,
                    body,
                } = type_.node()
                else {
                    return Err(RecordError::InvalidTelescope);
                };
                let info = updates.get(&parameter.id).copied().unwrap_or(*binder_info);
                telescope.push((binder_name.clone(), binder_type.clone(), info));
                type_ = body.clone();
            }
            for (name, domain, info) in telescope.into_iter().rev() {
                builder.tick()?;
                type_ = Expr::forall_e(name, domain, type_, info);
            }
        }
        let value = Expr::proj(spec.name.clone(), index as u64, fv(&receiver));
        let value = builder.close(std::slice::from_ref(&receiver), value, true, false)?;
        // mkProjections' lambda uses the reset local telescope; inferImplicit
        // changes the declaration type only, not the value's binder metadata.
        let value = builder.close(&projection_parameters, value, true, false)?;
        let name = projection_names[index].clone();
        let base = ConstantVal {
            name: name.clone(),
            level_params: spec.level_params.clone(),
            type_,
        };
        declarations.push(if proposition {
            // mkProjections emits theorems for proof fields. An invalid data
            // field cannot obtain a projection through this candidate API:
            // theorem checking and the projection leak check both still apply.
            Declaration::Thm(TheoremVal {
                base,
                value,
                all: vec![name],
            })
        } else {
            Declaration::Defn(DefinitionVal {
                base,
                value,
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: vec![name],
            })
        });
    }
    Ok(declarations)
}

/// Reduction of a projection after its major's application spine is in WHNF.
/// `arguments` is reverse application order, as used by both elaborator machines.
/// Only an admitted, saturated constructor of the requested one-constructor
/// family can reduce; malformed fields never get an arbitrary argument.
pub(crate) fn constructor_field(
    environment: &fln_env::environment::Environment,
    structure: &Name,
    index: u64,
    head: &Expr,
    arguments: &[Expr],
) -> Option<Expr> {
    use fln_env::constants::ConstantInfo;
    let ConstantInfo::Induct(family) = environment.find(structure)? else {
        return None;
    };
    if family.is_unsafe || family.num_indices != 0 || family.ctors.len() != 1 {
        return None;
    }
    let ExprNode::Const { name, levels } = head.node() else {
        return None;
    };
    if &family.ctors[0] != name {
        return None;
    }
    let ConstantInfo::Ctor(constructor) = environment.find(name)? else {
        return None;
    };
    if constructor.is_unsafe
        || &constructor.induct != structure
        || constructor.num_params != family.num_params
        || levels.len() != constructor.base.level_params.len()
        || index >= u64::from(constructor.num_fields)
    {
        return None;
    }
    let arity =
        usize::try_from(u64::from(constructor.num_params) + u64::from(constructor.num_fields))
            .ok()?;
    if arguments.len() != arity {
        return None;
    }
    let position = usize::try_from(u64::from(constructor.num_params) + index).ok()?;
    arguments.get(arity.checked_sub(position + 1)?).cloned()
}

#[cfg(test)]
mod annotation_tests {
    use super::*;

    fn unwrap(type_: Expr, remaining: usize) -> Result<Expr, RecordError> {
        let mut used = HashSet::new();
        let local = fresh(&mut used, "x", type_, BinderInfo::Default);
        let normalized = Builder { remaining }.recursor_locals(&[local])?;
        Ok(normalized[0].type_.clone())
    }

    #[test]
    fn recursor_annotations_have_exact_root_names_and_arities() {
        let sort = Expr::sort(Level::one());
        for name in ["outParam", "semiOutParam", "optParam", "autoParam"] {
            let head = Expr::const_(Name::from_components([name]), vec![]);
            assert_eq!(unwrap(head.clone(), 100).unwrap(), head);
            let one = Expr::app(head, sort.clone());
            let is_unary = matches!(name, "outParam" | "semiOutParam");
            assert_eq!(
                unwrap(one.clone(), 100).unwrap(),
                if is_unary { sort.clone() } else { one.clone() }
            );
            let two = Expr::app(one, sort.clone());
            assert_eq!(
                unwrap(two.clone(), 100).unwrap(),
                if is_unary { two.clone() } else { sort.clone() }
            );
            let three = Expr::app(two, sort.clone());
            assert_eq!(unwrap(three.clone(), 100).unwrap(), three);
            let foreign = Expr::app(
                Expr::const_(Name::from_components(["User", name]), vec![]),
                sort.clone(),
            );
            assert_eq!(unwrap(foreign.clone(), 100).unwrap(), foreign);
        }
    }

    #[test]
    fn outer_annotation_chains_are_bounded_and_do_not_rewrite_nested_types() {
        let sort = Expr::sort(Level::one());
        let annotation = Expr::const_(Name::from_components(["outParam"]), vec![]);
        let mut chain = sort.clone();
        for _ in 0..64 {
            chain = Expr::app(annotation.clone(), chain);
        }
        assert_eq!(unwrap(chain.clone(), 1000).unwrap(), sort);
        assert_eq!(unwrap(chain, 4), Err(RecordError::ResourceLimit));
        let nested = Expr::forall_e(
            Name::anonymous(),
            Expr::app(annotation, sort.clone()),
            sort,
            BinderInfo::Default,
        );
        assert_eq!(unwrap(nested.clone(), 100).unwrap(), nested);
    }

    #[test]
    fn projection_inference_charges_implicit_telescope_traversal() {
        let mut body = Expr::bvar(256).unwrap();
        for _ in 0..256 {
            body = Expr::forall_e(
                Name::anonymous(),
                Expr::sort(Level::one()),
                body,
                BinderInfo::Implicit,
            );
        }
        assert_eq!(
            Builder { remaining: 32 }.inferable_parameter(&body),
            Err(RecordError::ResourceLimit)
        );
        assert_eq!(
            Builder { remaining: 257 }.inferable_parameter(&body),
            Ok(true)
        );
    }
}
