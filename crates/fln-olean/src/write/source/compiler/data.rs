//! Cross-module compiler caches for the checked closed-data ABI.
//!
//! The pin's `LCNF.compileInductives` fills five MapDeclarationExtensions.
//! Their readers deliberately have no fallback for an imported inductive or
//! constructor. A function signature alone therefore cannot make a freshly
//! written data type usable by a downstream compiler.
//!
//! This projection follows `MonoTypes.lean`, `Irrelevant.lean` and
//! `ToImpureType.lean` for monomorphic Type0 families whose relevant fields
//! are exactly Nat/String/Bool or a direct recursive occurrence of the family.
//! Nonrecursive single-field wrappers use their underlying field's carrier and
//! persist both trivial-structure caches. Erased fields, wider scalars, annotated
//! field domains, aliases, dependencies and mutual families are excluded.
//! The metadata path additionally covers Nat, String, uniform parameters and
//! wrappers with provably erased fields. It also projects dictionaries over
//! unary type constructors, including their methods and checked parents. Ordinary
//! records and sums can also contain nondependent callbacks over builtin data,
//! type parameters and nested function arguments. Saturated applications of
//! nontrivial families with uniform type parameters retain their projected
//! carrier and recursively converted mono arguments. These do not authorize FIR lowering.
//! Object fields precede Bool scalar bytes; each group preserves source order.
//! The layout records are extracted from `ToImpureType.lean` and `Irrelevant.lean`.
//! A separate metadata-only projection covers computed implementations with
//! fixed-width unsigned caches and fields retaining their logical family type.
//! It does not widen the ordinary runtime signature/constructor ABI classifier.

use super::*;
use fln_core::expr::BinderInfo;
use fln_env::constants::{DefinitionSafety, InductiveVal, ReducibilityHints};

mod words;

/// A projected data interface. Its fields are private so callers cannot attach
/// an arbitrary layout to an admitted declaration. Construction checks the
/// exact supported shape; it does not itself admit the supplied constants.
#[derive(Debug, Clone)]
pub struct CompilerData {
    name: Name,
    carrier: IrType,
    recursive: bool,
    trivial: Option<TrivialField>,
    constructors: Vec<DataConstructor>,
}

#[derive(Debug, Clone)]
struct TrivialField {
    parameters: u32,
    index: usize,
    mono_type: Expr,
}

#[derive(Debug, Clone)]
struct DataConstructor {
    name: Name,
    mono_type: Expr,
    fields: Vec<IrType>,
}

#[derive(Clone, Copy)]
enum DataProfile<'a> {
    Runtime,
    /// Metadata-only projection for `.olean` compiler caches (`ctorLayoutExt`,
    /// `impureTypeExt`, `monoTypeExt`, `trivialStructureInfoExt`). Extends
    /// `Runtime` with fields whose types are other closed monomorphic inductives
    /// or saturated nontrivial families with uniform type parameters, without
    /// widening FIR lowering.
    Metadata,
    Computed {
        logical: &'a Name,
        carrier: Option<&'a IrType>,
    },
}

fn scalar_size(ty: &IrType) -> Option<u64> {
    match ty {
        IrType::UInt8 => Some(1),
        IrType::UInt16 => Some(2),
        IrType::UInt32 => Some(4),
        IrType::UInt64 => Some(8),
        _ => None,
    }
}

fn without_metadata<'a, E>(
    mut value: &'a Expr,
    charge: &mut impl FnMut(usize) -> Result<(), E>,
) -> Result<&'a Expr, E> {
    while let ExprNode::MData { expr, .. } = value.node() {
        charge(1)?;
        value = expr;
    }
    Ok(value)
}

// These types use runtime representations that their logical constructor
// telescopes do not completely describe. Keep the exact builtin list from
// LCNF/Util.lean; Lean.Name additionally stores Prelude's computed hash field.
fn runtime_special_family(name: &Name) -> bool {
    [
        "String",
        "UInt8",
        "UInt16",
        "UInt32",
        "UInt64",
        "USize",
        "Float",
        "Float32",
        "Thunk",
        "Task",
        "Array",
        "ByteArray",
        "FloatArray",
        "Nat",
        "Int",
        "Lean.Name",
    ]
    .into_iter()
    .any(|builtin| name == &Name::from_components(builtin.split('.')))
}

/// A uniform occurrence applies the family to exactly its own parameters,
/// in declaration order, underneath the preceding field binders. The same
/// check applies to recursive domains and to the final constructor result.
fn family_application<E>(
    mut ty: &Expr,
    family: &InductiveVal,
    fields: u32,
    charge: &mut impl FnMut(usize) -> Result<(), E>,
) -> Result<bool, E> {
    for offset in 0..family.num_params {
        charge(1)?;
        let ExprNode::App { f, a } = ty.node() else {
            return Ok(false);
        };
        if !matches!(a.node(), ExprNode::BVar { idx } if Some(*idx) == fields.checked_add(offset)) {
            return Ok(false);
        }
        ty = f;
    }
    let ExprNode::Const { name, levels } = ty.node() else {
        return Ok(false);
    };
    charge(levels.len())?;
    Ok(name == &family.base.name
        && levels.len() == family.base.level_params.len()
        && levels
            .iter()
            .zip(&family.base.level_params)
            .all(|(level, param)| matches!(level.view(), LevelView::Param(n) if n == param)))
}

/// A direct application is a proof's type only when the entire spine
/// consumes a telescope ending in Prop. In particular, an argument of a
/// predicate is not itself proof-irrelevant. Do not guess through reduction.
fn proof_domain<'a, E>(
    mut ty: &Expr,
    domains: &[&Expr],
    fields: usize,
    find: &mut impl FnMut(&Name) -> Option<&'a ConstantInfo>,
    charge: &mut impl FnMut(usize) -> Result<(), E>,
) -> Result<bool, E> {
    let mut arguments = 0usize;
    while let ExprNode::App { f, .. } = ty.node() {
        charge(1)?;
        arguments += 1;
        ty = f;
    }
    let mut signature = match ty.node() {
        ExprNode::BVar { idx } => {
            let Some(offset) = (*idx as usize).checked_sub(fields) else {
                return Ok(false);
            };
            let Some(domain) = domains.iter().rev().nth(offset) else {
                return Ok(false);
            };
            *domain
        }
        ExprNode::Const { name, levels } => {
            charge(1)?;
            let Some(info) = find(name) else {
                return Ok(false);
            };
            let base = info.constant_val();
            if base.name != *name || base.level_params.len() != levels.len() {
                return Ok(false);
            }
            &base.type_
        }
        _ => return Ok(false),
    };
    for _ in 0..arguments {
        charge(1)?;
        let ExprNode::ForallE { body, .. } = signature.node() else {
            return Ok(false);
        };
        signature = body;
    }
    Ok(matches!(signature.node(), ExprNode::Sort { level } if level.is_zero()))
}

fn type_sort(ty: &Expr) -> bool {
    matches!(ty.node(), ExprNode::Sort { level } if level.is_never_zero())
}

fn unary_constructor(ty: &Expr) -> bool {
    matches!(ty.node(), ExprNode::ForallE { binder_type, body, .. }
        if type_sort(binder_type) && type_sort(body))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum MethodBinder {
    Type,
    Unary,
    Value,
}

// outParam and semiOutParam influence instance search. They disappear
// during type reduction only if the checked definition is the identity.
fn parameter_kind<'a>(
    mut ty: &Expr,
    find: &mut impl FnMut(&Name) -> Option<&'a ConstantInfo>,
) -> MethodBinder {
    if let ExprNode::App { f, a } = ty.node()
        && let ExprNode::Const { name, levels } = f.node()
        && levels.len() == 1
        && (name == &Name::from_components(["outParam"])
            || name == &Name::from_components(["semiOutParam"]))
        && let Some(ConstantInfo::Defn(def)) = find(name)
        && def.base.name == *name
        && def.safety == DefinitionSafety::Safe
        && let [u] = def.base.level_params.as_slice()
        && let ExprNode::Lam {
            binder_type, body, ..
        } = def.value.node()
        && matches!(binder_type.node(), ExprNode::Sort { level }
            if matches!(level.view(), LevelView::Param(n) if n == u))
        && matches!(body.node(), ExprNode::BVar { idx: 0 })
    {
        ty = a;
    }
    if type_sort(ty) {
        MethodBinder::Type
    } else if unary_constructor(ty) {
        MethodBinder::Unary
    } else {
        MethodBinder::Value
    }
}

// The Unit abbreviation in thunk arguments reduces to PUnit.{1}. Check
// both declarations before dropping the universe from the mono type.
fn unit_mono<'a>(
    name: &Name,
    find: &mut impl FnMut(&Name) -> Option<&'a ConstantInfo>,
) -> Option<Expr> {
    if name != &Name::from_components(["Unit"]) {
        return None;
    }
    let ConstantInfo::Defn(alias) = find(name)? else {
        return None;
    };
    let ExprNode::Const {
        name: target,
        levels,
    } = alias.value.node()
    else {
        return None;
    };
    if alias.base.name != *name
        || !alias.base.level_params.is_empty()
        || alias.safety != DefinitionSafety::Safe
        || alias.hints != ReducibilityHints::Abbrev
        || !matches!(alias.base.type_.node(), ExprNode::Sort { level } if *level == Level::one())
        || target != &Name::from_components(["PUnit"])
        || levels.as_slice() != [Level::one()]
    {
        return None;
    }
    let ConstantInfo::Induct(unit) = find(target)? else {
        return None;
    };
    let ctor_name = Name::str(target.clone(), "unit");
    (unit.base.name == *target
        && unit.ctors.as_slice() == std::slice::from_ref(&ctor_name)
        && sort_singleton(unit, find))
    .then(|| Expr::const_(target.clone(), vec![]))
}

// A universe-polymorphic singleton such as PUnit : Sort u compiles to
// a single tag. Sort u alone does not imply a runtime representation.
fn sort_singleton<'a>(
    family: &InductiveVal,
    find: &mut impl FnMut(&Name) -> Option<&'a ConstantInfo>,
) -> bool {
    let ([param], [ctor]) = (family.base.level_params.as_slice(), family.ctors.as_slice()) else {
        return false;
    };
    !family.is_unsafe
        && !family.is_rec
        && family.num_params == 0
        && family.num_indices == 0
        && family.num_nested == 0
        && family.all.as_slice() == std::slice::from_ref(&family.base.name)
        && matches!(family.base.type_.node(), ExprNode::Sort { level }
            if matches!(level.view(), LevelView::Param(n) if n == param))
        && matches!(find(ctor), Some(ConstantInfo::Ctor(c))
            if c.induct == family.base.name && c.base.name == *ctor && c.num_fields == 0
                && c.num_params == 0 && c.cidx == 0 && !c.is_unsafe
                && c.base.level_params == family.base.level_params
                && matches!(c.base.type_.node(), ExprNode::Const { name, levels }
                    if *name == family.base.name && matches!(levels.as_slice(), [u]
                        if matches!(u.view(), LevelView::Param(n) if n == param))))
}

/// A saturated family application preserves its name and recursively converts
/// its type arguments in MonoTypes.toMonoType.visitApp. Only use a checked,
/// nontrivial family whose carrier is independent of those arguments. A
/// generic trivial wrapper needs specialization of its relevant field, which
/// the erased generic projection cannot recover. Value parameters, indices,
/// special runtime families and nested recursive occurrences remain outside
/// this profile.
fn applied_data_mono<'a, E>(
    ty: &Expr,
    scope: &mut Vec<MethodBinder>,
    depth: usize,
    find: &mut impl FnMut(&Name) -> Option<&'a ConstantInfo>,
    charge: &mut impl FnMut(usize) -> Result<(), E>,
    visited: &mut std::collections::BTreeSet<Name>,
) -> Result<Option<(IrType, Expr)>, E> {
    charge(1)?;
    if depth >= 64 {
        return Ok(None);
    }
    let mut head = ty;
    let mut arguments = Vec::new();
    while let ExprNode::App { f, a } = head.node() {
        charge(1)?;
        arguments.push(a);
        head = f;
    }
    let ExprNode::Const { name, levels } = head.node() else {
        return Ok(None);
    };
    charge(levels.len() + 1)?;
    let Some(ConstantInfo::Induct(family)) = find(name) else {
        return Ok(None);
    };
    if family.base.name != *name
        || arguments.is_empty()
        || arguments.len() != family.num_params as usize
        || levels.len() != family.base.level_params.len()
    {
        return Ok(None);
    }
    let mut signature = &family.base.type_;
    for _ in &arguments {
        charge(1)?;
        let ExprNode::ForallE {
            binder_type, body, ..
        } = signature.node()
        else {
            return Ok(None);
        };
        if !type_sort(binder_type) {
            return Ok(None);
        }
        signature = body;
    }
    let Some(data) = CompilerData::project(family, find, charge, DataProfile::Metadata, visited)?
    else {
        return Ok(None);
    };
    if data.trivial.is_some()
        || !matches!(
            data.carrier,
            IrType::Object | IrType::TObject | IrType::UInt8
        )
    {
        return Ok(None);
    }
    let mut mono = Expr::const_(name.clone(), vec![]);
    for argument in arguments.into_iter().rev() {
        let Some(argument) = method_mono(argument, scope, depth + 1, find, charge, visited)? else {
            return Ok(None);
        };
        mono = Expr::app(mono, argument);
    }
    Ok(Some((data.carrier, mono)))
}

/// MonoTypes.toMonoType substitutes lcAny under each method binder. Only
/// type variables and saturated applications of a family parameter may be
/// erased this way. Track value binders too so a reference to an earlier
/// field or a dependent value never masquerades as a type parameter.
fn method_mono<'a, E>(
    ty: &Expr,
    scope: &mut Vec<MethodBinder>,
    depth: usize,
    find: &mut impl FnMut(&Name) -> Option<&'a ConstantInfo>,
    charge: &mut impl FnMut(usize) -> Result<(), E>,
    visited: &mut std::collections::BTreeSet<Name>,
) -> Result<Option<Expr>, E> {
    charge(1)?;
    if depth >= 64 {
        return Ok(None);
    }
    match ty.node() {
        ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let is_type = type_sort(binder_type);
            let domain = if is_type {
                Expr::const_(Name::from_components(["lcErased"]), vec![])
            } else {
                let Some(domain) =
                    method_mono(binder_type, scope, depth + 1, find, charge, visited)?
                else {
                    return Ok(None);
                };
                domain
            };
            scope.push(if is_type {
                MethodBinder::Type
            } else {
                MethodBinder::Value
            });
            let result = method_mono(body, scope, depth + 1, find, charge, visited);
            scope.pop();
            let result = result?;
            Ok(result.map(|body| Expr::forall_e(binder_name.clone(), domain, body, *binder_info)))
        }
        ExprNode::BVar { idx }
            if scope.iter().rev().nth(*idx as usize) == Some(&MethodBinder::Type) =>
        {
            Ok(Some(Expr::const_(Name::from_components(["lcAny"]), vec![])))
        }
        ExprNode::App { f, .. }
            if matches!(f.node(), ExprNode::BVar { idx }
            if scope.iter().rev().nth(*idx as usize) == Some(&MethodBinder::Unary)) =>
        {
            Ok(Some(Expr::const_(Name::from_components(["lcAny"]), vec![])))
        }
        ExprNode::App { .. } => {
            Ok(applied_data_mono(ty, scope, depth, find, charge, visited)?.map(|(_, mono)| mono))
        }
        ExprNode::Const { name, levels } if levels.is_empty() => {
            // These builtin carriers survive mono-type conversion unchanged.
            // A scalar returned by a callback is not stored inline in the
            // enclosing constructor: the field itself is still a closure.
            if [
                "Nat", "String", "Bool", "Int", "UInt8", "UInt16", "UInt32", "UInt64", "USize",
                "Float", "Float32",
            ]
            .into_iter()
            .any(|builtin| name == &Name::from_components([builtin]))
            {
                return Ok(Some(ty.clone()));
            }
            Ok(unit_mono(name, find))
        }
        _ => Ok(None),
    }
}

fn is_opt_param(definition: &fln_env::constants::DefinitionVal) -> bool {
    let [u] = definition.base.level_params.as_slice() else {
        return false;
    };
    let ExprNode::Lam {
        binder_type, body, ..
    } = definition.value.node()
    else {
        return false;
    };
    if !matches!(binder_type.node(), ExprNode::Sort { level }
        if matches!(level.view(), LevelView::Param(n) if n == u))
    {
        return false;
    }
    let ExprNode::Lam {
        binder_type, body, ..
    } = body.node()
    else {
        return false;
    };
    matches!(binder_type.node(), ExprNode::BVar { idx: 0 })
        && matches!(body.node(), ExprNode::BVar { idx: 1 })
}

/// The metadata projection can unfold a closed, one-step type abbreviation
/// or remove the default value of a checked optParam. The latter must really
/// return its first argument. Leave every other application to the ordinary
/// family/field checks, including borrowed annotations and dependent types.
fn metadata_domain<'a, E>(
    ty: &Expr,
    find: &mut impl FnMut(&Name) -> Option<&'a ConstantInfo>,
    charge: &mut impl FnMut(usize) -> Result<(), E>,
) -> Result<Expr, E> {
    charge(1)?;
    match ty.node() {
        ExprNode::Const { name, levels }
            if levels.is_empty()
                && let Some(ConstantInfo::Defn(alias)) = find(name)
                && alias.base.name == *name
                && alias.base.level_params.is_empty()
                && alias.safety == DefinitionSafety::Safe
                && alias.hints == ReducibilityHints::Abbrev
                && matches!(alias.base.type_.node(), ExprNode::Sort { level } if *level == Level::one())
                && matches!(alias.value.node(), ExprNode::Const { levels, .. } if levels.is_empty()) =>
        {
            Ok(alias.value.clone())
        }
        ExprNode::App { f, .. }
            if let ExprNode::App { f, a } = f.node()
                && let ExprNode::Const { name, levels } = f.node()
                && name == &Name::from_components(["optParam"])
                && levels.len() == 1
                && let Some(ConstantInfo::Defn(opt)) = find(name)
                && opt.base.name == *name
                && opt.safety == DefinitionSafety::Safe
                && is_opt_param(opt) =>
        {
            Ok(a.clone())
        }
        _ => Ok(ty.clone()),
    }
}

/// String has a primitive runtime representation. Check its logical input
/// and the proof's dependency here. The regular telescope walk also checks
/// the validity predicate's arity and Prop result and the constructor result.
fn string_fields<'a>(ty: &Expr, find: &mut impl FnMut(&Name) -> Option<&'a ConstantInfo>) -> bool {
    let ExprNode::ForallE {
        binder_type, body, ..
    } = ty.node()
    else {
        return false;
    };
    let bytes = Name::from_components(["ByteArray"]);
    if !matches!(binder_type.node(), ExprNode::Const { name, levels }
        if *name == bytes && levels.is_empty())
        || !matches!(find(&bytes), Some(ConstantInfo::Induct(ind))
            if ind.base.name == bytes && ind.base.level_params.is_empty()
                && ind.num_params == 0 && ind.num_indices == 0 && !ind.is_unsafe
                && matches!(ind.base.type_.node(), ExprNode::Sort { level } if *level == Level::one()))
    {
        return false;
    }
    let ExprNode::ForallE { binder_type, .. } = body.node() else {
        return false;
    };
    matches!(binder_type.node(), ExprNode::App { f, a }
        if matches!(f.node(), ExprNode::Const { name, levels }
            if levels.is_empty() && name == &Name::str(bytes, "IsValidUTF8"))
            && matches!(a.node(), ExprNode::BVar { idx: 0 }))
}

impl CompilerData {
    /// The declaration owning these compiler caches.
    pub fn name(&self) -> &Name {
        &self.name
    }

    /// Whether constructors contain direct occurrences of their own family.
    pub fn is_recursive(&self) -> bool {
        self.recursive
    }

    /// The pin's source-facing carrier for this checked layout.
    pub fn carrier(&self) -> &IrType {
        &self.carrier
    }

    /// The sole relevant field when the pin erases this constructor wrapper.
    /// Its persisted constructor layout still describes the source field;
    /// consumers must distinguish that cache from the actual value carrier.
    pub fn unboxed_field(&self) -> Option<&IrType> {
        let trivial = self.trivial.as_ref()?;
        self.constructors.first()?.fields.get(trivial.index)
    }

    /// Canonical constructor order and its field carriers in source order.
    /// Consumers can reserve these layouts without another shape classifier;
    /// Unsigned fields occupy packed scalar bytes, not object slots.
    pub fn constructors(&self) -> impl ExactSizeIterator<Item = (&Name, &[IrType])> {
        self.constructors
            .iter()
            .map(|constructor| (&constructor.name, constructor.fields.as_slice()))
    }

    /// Project one module-owned inductive from an already checked environment.
    /// The lookup must resolve its actual constructor declarations; the caller
    /// charges this traversal to its source/admission budget. Unsupported
    /// layouts return `None` instead of claiming that the pin compiled them.
    pub fn from_inductive<'a, E>(
        inductive: &InductiveVal,
        mut find: impl FnMut(&Name) -> Option<&'a ConstantInfo>,
        mut charge: impl FnMut(usize) -> Result<(), E>,
    ) -> Result<Option<Self>, E> {
        let mut visited = std::collections::BTreeSet::new();
        Self::project(
            inductive,
            &mut find,
            &mut charge,
            DataProfile::Runtime,
            &mut visited,
        )
    }

    /// Project `.olean` compiler caches (`ctorLayoutExt`, `impureTypeExt`,
    /// `monoTypeExt`, `trivialStructureInfoExt`) for a checked inductive,
    /// including structures and sums whose fields are other closed monomorphic
    /// inductives. Also handles Nat and uniform families built from direct
    /// type-parameter fields, recursive calls, and trivial wrappers with
    /// checked proof fields, together with nondependent callback fields. Does
    /// not widen FIR lowering (`from_inductive`).
    pub fn from_inductive_metadata<'a, E>(
        inductive: &InductiveVal,
        mut find: impl FnMut(&Name) -> Option<&'a ConstantInfo>,
        mut charge: impl FnMut(usize) -> Result<(), E>,
    ) -> Result<Option<Self>, E> {
        let mut visited = std::collections::BTreeSet::new();
        Self::project(
            inductive,
            &mut find,
            &mut charge,
            DataProfile::Metadata,
            &mut visited,
        )
    }

    /// Project compiler metadata for a checked computed-field family or its
    /// generated implementation. The caller must separately validate the
    /// complete computed-field declaration and attribute inventory before
    /// publishing an artifact. This method proves only the constructor layout.
    ///
    /// A computed implementation retains its original logical field types.
    /// Resolve those fields through the complete logical family's carrier;
    /// never infer a heap layout from the `_impl` spelling alone. Wider unsigned
    /// fields are supported here without authorizing their use by native FIR.
    pub fn from_computed_inductive<'a, E>(
        inductive: &InductiveVal,
        logical: &InductiveVal,
        mut find: impl FnMut(&Name) -> Option<&'a ConstantInfo>,
        mut charge: impl FnMut(usize) -> Result<(), E>,
    ) -> Result<Option<Self>, E> {
        charge(1)?;
        if logical.ctors.len() < 2 {
            return Ok(None);
        }
        let mut visited = std::collections::BTreeSet::new();
        let Some(logical_data) = Self::project(
            logical,
            &mut find,
            &mut charge,
            DataProfile::Computed {
                logical: &logical.base.name,
                carrier: None,
            },
            &mut visited,
        )?
        else {
            return Ok(None);
        };
        if inductive.base.name == logical.base.name {
            return Ok((inductive == logical).then_some(logical_data));
        }
        if inductive.base.name != Name::str(logical.base.name.clone(), "_impl")
            || inductive.is_rec
            || inductive.ctors.len() != logical.ctors.len()
        {
            return Ok(None);
        }
        for (implementation, original) in inductive.ctors.iter().zip(&logical.ctors) {
            charge(1)?;
            if implementation != &Name::str(original.clone(), "_impl") {
                return Ok(None);
            }
        }
        visited.clear();
        Self::project(
            inductive,
            &mut find,
            &mut charge,
            DataProfile::Computed {
                logical: &logical.base.name,
                carrier: Some(&logical_data.carrier),
            },
            &mut visited,
        )
    }

    /// Capture both logical and implementation interfaces before a public
    /// projection hides implementation bodies. The ordinary runtime ABI
    /// classifier remains unchanged; all computed scalar widths are retained.
    pub fn from_computed_family<'a, E>(
        logical: &InductiveVal,
        implementation: &InductiveVal,
        mut find: impl FnMut(&Name) -> Option<&'a ConstantInfo>,
        mut charge: impl FnMut(usize) -> Result<(), E>,
    ) -> Result<Option<[Self; 2]>, E> {
        charge(1)?;
        if implementation.base.name != Name::str(logical.base.name.clone(), "_impl") {
            return Ok(None);
        }
        let Some(original) =
            Self::from_computed_inductive(logical, logical, &mut find, &mut charge)?
        else {
            return Ok(None);
        };
        let Some(physical) =
            Self::from_computed_inductive(implementation, logical, &mut find, &mut charge)?
        else {
            return Ok(None);
        };
        Ok(Some([original, physical]))
    }

    /// Validate an admitted structural UIntN/BitVec/Fin carrier before a
    /// native source module publishes packed word fields. The caller also
    /// reduces the actual finite bound and relation with its checked reducer.
    /// Metadata-only readers may inspect pin layouts without granting any
    /// executable or cast authority from those layouts.
    pub fn validate_unsigned_word_model<'a, E>(
        width: u32,
        mut find: impl FnMut(&Name) -> Option<&'a ConstantInfo>,
        mut charge: impl FnMut(usize) -> Result<(), E>,
    ) -> Result<bool, E> {
        words::unsigned_word_matches(width, &mut find, &mut charge)
    }

    fn project<'a, E>(
        inductive: &InductiveVal,
        find: &mut impl FnMut(&Name) -> Option<&'a ConstantInfo>,
        charge: &mut impl FnMut(usize) -> Result<(), E>,
        profile: DataProfile<'_>,
        visited: &mut std::collections::BTreeSet<Name>,
    ) -> Result<Option<Self>, E> {
        const MAX_NESTED_INDUCTIVE_DEPTH: usize = 64;
        charge(1)?;
        let name = &inductive.base.name;
        if visited.len() >= MAX_NESTED_INDUCTIVE_DEPTH || !visited.insert(name.clone()) {
            return Ok(None);
        }
        let result = Self::project_inner(inductive, find, charge, profile, visited);
        visited.remove(name);
        result
    }

    fn project_inner<'a, E>(
        inductive: &InductiveVal,
        find: &mut impl FnMut(&Name) -> Option<&'a ConstantInfo>,
        charge: &mut impl FnMut(usize) -> Result<(), E>,
        profile: DataProfile<'_>,
        visited: &mut std::collections::BTreeSet<Name>,
    ) -> Result<Option<Self>, E> {
        let name = &inductive.base.name;
        let computed_name = matches!(profile, DataProfile::Computed { logical, .. }
            if name == logical && name == &Name::from_components(["Lean", "Name"]));
        let metadata = matches!(profile, DataProfile::Metadata);
        let nat = metadata && name == &Name::from_components(["Nat"]);
        let string = metadata && name == &Name::from_components(["String"]);
        let parametric = metadata && inductive.num_params != 0;
        let singleton = metadata && sort_singleton(inductive, find);
        if name.is_anonymous()
            || (runtime_special_family(name) && !computed_name && !nat && !string)
            || (string
                && (parametric
                    || inductive.is_rec
                    || inductive.ctors.as_slice() != [Name::str(name.clone(), "ofByteArray")]))
            || (!parametric
                && !singleton
                && (!inductive.base.level_params.is_empty() || inductive.num_params != 0))
            || inductive.num_indices != 0
            || inductive.num_nested != 0
            || inductive.is_unsafe
            || inductive.all.as_slice() != std::slice::from_ref(name)
            || inductive.ctors.is_empty()
            || inductive.ctors.len() > usize::from(fln_rt::abi::TAG_MAX_CTOR_TAG) + 1
        {
            return Ok(None);
        }
        // Uniform type parameters erase. For a trivial wrapper we can also
        // project predicates and Nat parameters since the result is the
        // relevant field itself, not a dependent family application.
        let mut result = without_metadata(&inductive.base.type_, charge)?;
        let mut domains = Vec::new();
        let mut scope = Vec::new();
        let mut wrapper_only = false;
        let mut mono_family = Expr::const_(name.clone(), Vec::new());
        for _ in 0..inductive.num_params {
            charge(1)?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = result.node()
            else {
                return Ok(None);
            };
            let kind = parameter_kind(binder_type, find);
            scope.push(kind);
            if kind == MethodBinder::Value {
                wrapper_only = true;
                let mut range = binder_type;
                while let ExprNode::ForallE { body, .. } = range.node() {
                    charge(1)?;
                    range = body;
                }
                if !matches!(binder_type.node(), ExprNode::Sort { .. })
                    && !matches!(binder_type.node(), ExprNode::Const { name, levels }
                        if levels.is_empty() && name == &Name::from_components(["Nat"]))
                    && !matches!(range.node(), ExprNode::Sort { level } if level.is_zero())
                {
                    return Ok(None);
                }
            }
            domains.push(binder_type);
            mono_family = Expr::app(
                mono_family,
                Expr::const_(Name::from_components(["lcAny"]), vec![]),
            );
            result = body;
        }
        let dictionary = parametric && !wrapper_only;
        let ExprNode::Sort { level } = result.node() else {
            return Ok(None);
        };
        // A closed record with a polymorphic callback can live above Type 0.
        // Its universe erases in metadata; the runtime ABI stays monomorphic.
        if !(singleton || level == &Level::one() || (metadata && level.is_never_zero())) {
            return Ok(None);
        }
        charge(inductive.ctors.len())?;
        let mut constructors = Vec::with_capacity(inductive.ctors.len());
        let mut recursive_fields = Vec::new();
        let mut trivial = None;
        for (index, ctor_name) in inductive.ctors.iter().enumerate() {
            charge(1)?;
            scope.truncate(domains.len());
            let Some(ConstantInfo::Ctor(ctor)) = find(ctor_name) else {
                return Ok(None);
            };
            if ctor.base.name != *ctor_name
                || ctor.induct != *name
                || ctor.cidx as usize != index
                || ctor.num_params != inductive.num_params
                || ctor.is_unsafe
                || ctor.base.level_params != inductive.base.level_params
                // The internal all-boxed representation and lean_alloc_ctor
                // require num_objs <= LEAN_MAX_CTOR_NUM_OBJS. Keep this total
                // source-field bound even for packed public layouts, including
                // callbacks without a constructor instruction for FIR to check.
                || ctor.num_fields as usize > fln_rt::abi::MAX_CTOR_NUM_OBJS
            {
                return Ok(None);
            }
            charge(ctor.num_fields as usize)?;
            let mut fields = Vec::with_capacity(ctor.num_fields as usize);
            let mut binders: Vec<(Name, Expr, BinderInfo)> =
                Vec::with_capacity(ctor.num_fields as usize);
            let mut ty = &ctor.base.type_;
            if string {
                charge(1)?;
                if ctor.num_fields != 2 || !string_fields(ty, find) {
                    return Ok(None);
                }
            }
            for domain in &domains {
                charge(1)?;
                let ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    binder_info,
                    body,
                } = ty.node()
                else {
                    return Ok(None);
                };
                if binder_type != *domain {
                    return Ok(None);
                }
                binders.push((
                    binder_name.clone(),
                    if matches!(domain.node(), ExprNode::Const { .. }) {
                        binder_type.clone()
                    } else {
                        Expr::const_(Name::from_components(["lcErased"]), vec![])
                    },
                    *binder_info,
                ));
                ty = body;
            }
            loop {
                charge(1)?;
                ty = without_metadata(ty, charge)?;
                let ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } = ty.node()
                else {
                    break;
                };
                // toLCNFType.visitForall can retain a `borrowed` annotation.
                // Its mono type is not the plain constant inferred by stripping
                // metadata. Keep annotated domains outside this exact profile.
                let normalized;
                let field_type = if metadata {
                    normalized = metadata_domain(binder_type, find, charge)?;
                    &normalized
                } else {
                    binder_type
                };
                let (field, mono_field_type) = match field_type.node() {
                    _ if string && fields.is_empty() => (IrType::Object, field_type.clone()),
                    _ if inductive.is_rec
                        && family_application(
                            field_type,
                            inductive,
                            fields.len() as u32,
                            charge,
                        )? =>
                    {
                        // compileInductives computes the complete family carrier
                        // before its constructor layouts. Resolve this slot once
                        // all constructors have established whether nullary tags
                        // coexist with heap objects.
                        recursive_fields.push((index, fields.len()));
                        (IrType::Object, mono_family.clone())
                    }
                    _ if metadata
                        && proof_domain(field_type, &domains, fields.len(), find, charge)? =>
                    {
                        (
                            IrType::Erased,
                            Expr::const_(Name::from_components(["lcErased"]), vec![]),
                        )
                    }
                    ExprNode::ForallE { .. } if metadata => {
                        let Some(mono) =
                            method_mono(field_type, &mut scope, 0, find, charge, visited)?
                        else {
                            return Ok(None);
                        };
                        // ToImpureType.isAnyProducingType looks through all
                        // arrows. A function returning Bool is always boxed.
                        let mut result = &mono;
                        while let ExprNode::ForallE { body, .. } = result.node() {
                            charge(1)?;
                            result = body;
                        }
                        let any = matches!(result.node(), ExprNode::Const { name, .. }
                            if name == &Name::from_components(["lcAny"]));
                        (if any { IrType::TObject } else { IrType::Object }, mono)
                    }
                    ExprNode::App { f, .. }
                        if dictionary
                            && matches!(f.node(), ExprNode::BVar { idx }
                            if scope.iter().rev().nth(*idx as usize) == Some(&MethodBinder::Unary)) =>
                    {
                        (
                            IrType::TObject,
                            Expr::const_(Name::from_components(["lcAny"]), vec![]),
                        )
                    }
                    ExprNode::App { f, a }
                        if dictionary
                            && let ExprNode::Const { name, levels } = f.node()
                            && matches!(a.node(), ExprNode::BVar { idx }
                            if scope.iter().rev().nth(*idx as usize) == Some(&MethodBinder::Unary)) =>
                    {
                        // A checked parent applied to one of our parameters.
                        // Its sole relevant field, if any, replaces the
                        // entire parent in the mono type and in the layout.
                        charge(1)?;
                        let Some(ConstantInfo::Induct(parent)) = find(name) else {
                            return Ok(None);
                        };
                        if parent.base.name != *name
                            || parent.base.level_params.len() != levels.len()
                            || parent.num_params != 1
                            || !matches!(parent.base.type_.node(), ExprNode::ForallE { binder_type, .. }
                                if unary_constructor(binder_type))
                        {
                            return Ok(None);
                        }
                        let Some(data) = Self::project(parent, find, charge, profile, visited)?
                        else {
                            return Ok(None);
                        };
                        if !matches!(data.carrier, IrType::Object | IrType::TObject) {
                            return Ok(None);
                        }
                        let mono = data.trivial.map_or_else(
                            || {
                                Expr::app(
                                    Expr::const_(name.clone(), vec![]),
                                    Expr::const_(Name::from_components(["lcAny"]), vec![]),
                                )
                            },
                            |field| field.mono_type,
                        );
                        (data.carrier, mono)
                    }
                    ExprNode::App { .. } if metadata => {
                        let Some(field) =
                            applied_data_mono(field_type, &mut scope, 0, find, charge, visited)?
                        else {
                            return Ok(None);
                        };
                        field
                    }
                    ExprNode::BVar { idx }
                        if let Some(offset) = (*idx as usize).checked_sub(fields.len())
                            && let Some(domain) = domains.iter().rev().nth(offset)
                            && matches!(domain.node(), ExprNode::Sort { level } if !level.is_zero()) =>
                    {
                        (
                            IrType::TObject,
                            Expr::const_(Name::from_components(["lcAny"]), vec![]),
                        )
                    }
                    ExprNode::Const { name, levels }
                        if levels.is_empty() && name == &Name::from_components(["Nat"]) =>
                    {
                        (IrType::TObject, field_type.clone())
                    }
                    ExprNode::Const { name, levels }
                        if levels.is_empty() && name == &Name::from_components(["String"]) =>
                    {
                        (IrType::Object, field_type.clone())
                    }
                    ExprNode::Const { name, levels }
                        if levels.is_empty() && name == &Name::from_components(["Bool"]) =>
                    {
                        (IrType::UInt8, field_type.clone())
                    }
                    ExprNode::Const {
                        name: field_name,
                        levels,
                    } if levels.is_empty() && metadata && !parametric => {
                        let Some(ConstantInfo::Induct(field_inductive)) = find(field_name) else {
                            return Ok(None);
                        };
                        if field_inductive.base.name != *field_name {
                            return Ok(None);
                        }
                        // Fields use the logical Name carrier. Its computed
                        // hash belongs to the physical implementation only.
                        let nested = if field_name == &Name::from_components(["Lean", "Name"]) {
                            DataProfile::Computed {
                                logical: field_name,
                                carrier: None,
                            }
                        } else {
                            profile
                        };
                        let Some(field_data) =
                            Self::project(field_inductive, find, charge, nested, visited)?
                        else {
                            return Ok(None);
                        };
                        if !matches!(
                            field_data.carrier,
                            IrType::Object | IrType::TObject | IrType::UInt8
                        ) {
                            return Ok(None);
                        }
                        let mono_ty = field_data
                            .trivial
                            .map(|field| field.mono_type)
                            .unwrap_or_else(|| field_type.clone());
                        (field_data.carrier, mono_ty)
                    }
                    ExprNode::Const {
                        name: field_name,
                        levels,
                    } if levels.is_empty() && matches!(profile, DataProfile::Computed { .. }) => {
                        let carrier = match field_name {
                            name if name == &Name::from_components(["UInt8"]) => IrType::UInt8,
                            name if name == &Name::from_components(["UInt16"]) => IrType::UInt16,
                            name if name == &Name::from_components(["UInt32"]) => IrType::UInt32,
                            name if name == &Name::from_components(["UInt64"]) => IrType::UInt64,
                            name => {
                                let DataProfile::Computed {
                                    logical,
                                    carrier: Some(carrier),
                                } = profile
                                else {
                                    return Ok(None);
                                };
                                if name != logical {
                                    return Ok(None);
                                }
                                carrier.clone()
                            }
                        };
                        (carrier, field_type.clone())
                    }
                    _ => return Ok(None),
                };
                if fields.len() >= ctor.num_fields as usize {
                    return Ok(None);
                }
                fields.push(field);
                scope.push(MethodBinder::Value);
                binders.push((binder_name.clone(), mono_field_type, *binder_info));
                ty = body;
            }
            if fields.len() != ctor.num_fields as usize
                || !family_application(ty, inductive, ctor.num_fields, charge)?
            {
                return Ok(None);
            }
            // MonoTypes.toMonoType recursively removes a trivial wrapper
            // from the constructor result as well as from its uses. Recursive
            // singletons are not trivial structures and keep the family result.
            // String retains its own carrier despite the erased proof.
            if !string && !inductive.is_rec && inductive.ctors.len() == 1 {
                let mut relevant = fields
                    .iter()
                    .enumerate()
                    .filter(|(_, f)| **f != IrType::Erased);
                if let Some((index, _)) = relevant.next()
                    && relevant.next().is_none()
                {
                    trivial = Some(TrivialField {
                        parameters: inductive.num_params,
                        index,
                        mono_type: binders[domains.len() + index].1.clone(),
                    });
                }
            }
            if wrapper_only && trivial.is_none() {
                return Ok(None);
            }
            let result_type = trivial
                .as_ref()
                .map_or_else(|| mono_family.clone(), |field| field.mono_type.clone());
            let mono_type = binders
                .into_iter()
                .rev()
                .fold(result_type, |body, (name, ty, info)| {
                    Expr::forall_e(name, ty, body, info)
                });
            constructors.push(DataConstructor {
                name: ctor_name.clone(),
                mono_type,
                fields,
            });
        }
        if inductive.is_rec != !recursive_fields.is_empty() {
            return Ok(None);
        }
        // Nat's logical zero/succ layout has a boxed-or-immediate carrier.
        // Only persist this exact shape. Native Nat execution remains special.
        if nat
            && (parametric
                || constructors.len() != 2
                || constructors[0].name != Name::str(name.clone(), "zero")
                || constructors[1].name != Name::str(name.clone(), "succ")
                || !constructors[0].fields.is_empty()
                || constructors[1].fields.len() != 1
                || recursive_fields != [(1, 0)])
        {
            return Ok(None);
        }
        let nullary = constructors
            .iter()
            .filter(|ctor| ctor.fields.iter().all(|field| *field == IrType::Erased))
            .count();
        let carrier = if let Some(field) = &trivial {
            constructors[0].fields[field.index].clone()
        } else if nullary == constructors.len() {
            if constructors.len() == 1 {
                IrType::Tagged
            } else {
                IrType::UInt8
            }
        } else if nullary == 0 {
            IrType::Object
        } else {
            IrType::TObject
        };
        for (constructor, field) in recursive_fields {
            charge(1)?;
            constructors[constructor].fields[field] = carrier.clone();
        }
        Ok(Some(Self {
            name: name.clone(),
            carrier,
            recursive: inductive.is_rec,
            trivial,
            constructors,
        }))
    }
}

fn private_extension(module: &str, leaf: &str) -> Name {
    let owner = Name::num(
        Name::from_components(["_private", "Lean", "Compiler", "LCNF", module]),
        0,
    );
    ["Lean", "Compiler", "LCNF", leaf]
        .into_iter()
        .fold(owner, Name::str)
}

// `decl_name%` in mkMapDeclarationExtension retains numeric private-name
// components. These are the actual initializer names in the pinned generated
// MonoTypes.c/ToImpureType.c, not their unqualified source spellings.
fn extension_names() -> [Name; 5] {
    [
        private_extension("MonoTypes", "trivialStructureInfoExt"),
        private_extension("ToImpureType", "impureTrivialStructureInfoExt"),
        Name::from_components(["Lean", "Compiler", "LCNF", "monoTypeExt"]),
        private_extension("ToImpureType", "impureTypeExt"),
        private_extension("ToImpureType", "ctorLayoutExt"),
    ]
}

impl Encoder {
    fn compiler_data_trivial(&mut self, row: &CompilerData) -> WResult<Obj> {
        let Some(trivial) = &row.trivial else {
            return Ok(Obj::mk_nat(layout::OPTION_NONE));
        };
        let mut fields = (0..ir::LCNF_TRIVIAL_STRUCTURE_INFO_POINTERS)
            .map(|_| Obj::mk_nat(0))
            .collect::<Vec<_>>();
        fields[ir::LCNF_TRIVIAL_STRUCTURE_INFO_CTOR_NAME] = self.name(&row.constructors[0].name)?;
        fields[ir::LCNF_TRIVIAL_STRUCTURE_INFO_NUM_PARAMS] =
            self.nat_u64(u64::from(trivial.parameters))?;
        fields[ir::LCNF_TRIVIAL_STRUCTURE_INFO_FIELD_IDX] = self.nat_u64(trivial.index as u64)?;
        let info = self.ctor(0, fields, &[])?;
        let mut fields = (0..layout::OPTION_SOME_POINTERS)
            .map(|_| Obj::mk_nat(0))
            .collect::<Vec<_>>();
        fields[layout::OPTION_SOME_VAL] = info;
        self.ctor(layout::OPTION_SOME, fields, &[])
    }

    fn compiler_data_map(&mut self, key: &Name, mut entries: Vec<(Name, Obj)>) -> WResult<Obj> {
        self.source_array_bound(entries.len())?;
        entries.sort_by(|left, right| left.0.quick_cmp(&right.0));
        if entries.iter().any(|entry| entry.0.is_anonymous())
            || entries.windows(2).any(|pair| pair[0].0 == pair[1].0)
        {
            return Err(WriteError::Contract {
                what: "anonymous or duplicate compiler data entry",
            });
        }
        let mut values = Vec::with_capacity(entries.len());
        for (name, value) in entries {
            let name = self.name(&name)?;
            values.push(self.ctor(0, vec![name, value], &[])?);
        }
        let name = self.name(key)?;
        let values = self.array(values)?;
        self.ctor(0, vec![name, values], &[])
    }

    pub(in crate::write::source) fn compiler_data_blocks(
        &mut self,
        data: &[CompilerData],
    ) -> WResult<Vec<Obj>> {
        if format::PIN_COMMIT != "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" {
            return Err(WriteError::Unsupported {
                what: "LCNF data layouts have not been audited for this pin",
            });
        }
        self.source_array_bound(data.len())?;
        let mut maps: [Vec<(Name, Obj)>; 5] = std::array::from_fn(|_| Vec::new());
        for row in data {
            maps[0].push((row.name.clone(), self.compiler_data_trivial(row)?));
            maps[1].push((row.name.clone(), self.compiler_data_trivial(row)?));
            maps[2].push((row.name.clone(), self.compiler_type(&IrType::Erased)?));
            // computeImpureType caches the inductive's relevant-constructor
            // shape, even for a trivial wrapper. toImpureType consults the
            // separate trivial cache to obtain its underlying public carrier.
            let cached_carrier = if row.unboxed_field().is_some() {
                &IrType::Object
            } else {
                &row.carrier
            };
            maps[3].push((row.name.clone(), self.compiler_type(cached_carrier)?));
            self.source_array_bound(row.constructors.len())?;
            for (index, ctor) in row.constructors.iter().enumerate() {
                maps[2].push((ctor.name.clone(), self.expression(&ctor.mono_type)?));
                self.source_array_bound(ctor.fields.len())?;
                let mut fields = Vec::with_capacity(ctor.fields.len());
                let mut objects = 0_u64;
                let mut scalar_bytes = 0_u64;
                let mut scalar_offsets = [0_u64; 4];
                // ToImpureType groups scalars by decreasing width, preserving
                // source order within each width. Object indices are assigned
                // independently; offsets within the scalar area start at zero.
                for width in [8_u64, 4, 2, 1] {
                    scalar_offsets[width.trailing_zeros() as usize] = scalar_bytes;
                    scalar_bytes += width
                        * ctor
                            .fields
                            .iter()
                            .filter(|ty| scalar_size(ty) == Some(width))
                            .count() as u64;
                }
                for ty in &ctor.fields {
                    let field = match ty {
                        IrType::Erased => Obj::mk_nat(usize::from(ir::LCNF_CTOR_FIELD_ERASED)),
                        IrType::Object | IrType::TObject => {
                            let mut slots = (0..ir::LCNF_CTOR_FIELD_OBJECT_POINTERS)
                                .map(|_| Obj::mk_nat(0))
                                .collect::<Vec<_>>();
                            slots[ir::LCNF_CTOR_FIELD_OBJECT_I] = self.nat_u64(objects)?;
                            slots[ir::LCNF_CTOR_FIELD_OBJECT_TYPE] = self.compiler_type(ty)?;
                            objects += 1;
                            self.ctor(ir::LCNF_CTOR_FIELD_OBJECT, slots, &[])?
                        }
                        IrType::UInt8 | IrType::UInt16 | IrType::UInt32 | IrType::UInt64 => {
                            let width = scalar_size(ty).ok_or(WriteError::Contract {
                                what: "unsupported checked scalar width",
                            })?;
                            let offset = &mut scalar_offsets[width.trailing_zeros() as usize];
                            let mut slots = (0..ir::LCNF_CTOR_FIELD_SCALAR_POINTERS)
                                .map(|_| Obj::mk_nat(0))
                                .collect::<Vec<_>>();
                            slots[ir::LCNF_CTOR_FIELD_SCALAR_SZ] = self.nat_u64(width)?;
                            slots[ir::LCNF_CTOR_FIELD_SCALAR_OFFSET] = self.nat_u64(*offset)?;
                            slots[ir::LCNF_CTOR_FIELD_SCALAR_TYPE] = self.compiler_type(ty)?;
                            *offset += width;
                            self.ctor(ir::LCNF_CTOR_FIELD_SCALAR, slots, &[])?
                        }
                        _ => {
                            return Err(WriteError::Contract {
                                what: "unsupported checked compiler data field",
                            });
                        }
                    };
                    fields.push(field);
                }
                let name = self.name(&ctor.name)?;
                let index = self.nat_u64(index as u64)?;
                let size = self.nat_u64(objects)?;
                // CtorInfo is shared with the independently extracted IR
                // contract: name, cidx, object count, usize count, scalar bytes.
                let mut info = (0..ir::CTOR_INFO_POINTERS)
                    .map(|_| Obj::mk_nat(0))
                    .collect::<Vec<_>>();
                info[ir::CTOR_INFO_NAME] = name;
                info[ir::CTOR_INFO_CIDX] = index;
                info[ir::CTOR_INFO_SIZE] = size;
                info[ir::CTOR_INFO_SSIZE] = self.nat_u64(scalar_bytes)?;
                let info = self.ctor(0, info, &[])?;
                let fields = self.array(fields)?;
                let mut slots = (0..ir::LCNF_CTOR_LAYOUT_POINTERS)
                    .map(|_| Obj::mk_nat(0))
                    .collect::<Vec<_>>();
                slots[ir::LCNF_CTOR_LAYOUT_CTOR_INFO] = info;
                slots[ir::LCNF_CTOR_LAYOUT_FIELD_INFO] = fields;
                let layout = self.ctor(0, slots, &[])?;
                maps[4].push((ctor.name.clone(), layout));
            }
        }
        extension_names()
            .into_iter()
            .zip(maps)
            .map(|(key, entries)| self.compiler_data_map(&key, entries))
            .collect()
    }
}

#[cfg(test)]
mod tests;
