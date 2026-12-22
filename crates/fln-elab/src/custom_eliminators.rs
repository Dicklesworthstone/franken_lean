//! Checked declarations selected by the pin's `Lean.Meta.customEliminatorExt`.
//!
//! Entries select admitted declarations for `cases` and `induction`; they carry
//! no proof authority. Every tactic use constructs an ordinary application and
//! is checked by both admission seats.
use crate::instances::{InstanceRegistryError, read_name, write_name};
use fln_core::{
    expr::{BinderInfo, Expr, ExprNode},
    name::Name,
};
use fln_env::constants::{ConstantInfo, DefinitionSafety, ReducibilityHints};
use fln_env::environment::Environment;
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, ExtensionState, MergeSemantics, PayloadProvenance,
};
use std::collections::{BTreeSet, HashSet};
use std::sync::Arc;

const MAGIC: &[u8] = b"FLNCUSTELIM\x01";
pub const MAX_ROWS: usize = 65_536;
const MAX_ENTRY_BYTES: usize = 65_536;
const MAX_SCOPE_BYTES: usize = 16 * 1024 * 1024;
const MAX_TARGETS: usize = 256;
const MAX_VALIDATION_STEPS: usize = 1_000_000;

/// Metadata for one explicit minor premise of an eliminator (`Lean.Meta.ElimAltInfo`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElimAltInfo {
    pub name: Name,
    pub binder_pos: usize,
    pub num_fields: usize,
    pub proves_motive: bool,
}

/// Extracted eliminator shape (`Lean.Meta.ElimInfo`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElimInfo {
    pub elim_name: Name,
    pub elim_type: Expr,
    pub num_binders: usize,
    pub motive_pos: usize,
    pub targets_pos: Vec<usize>,
    pub alts_info: Vec<ElimAltInfo>,
    pub num_complex_motive_args: usize,
}

/// One registered custom eliminator key/value pair (`Lean.Meta.CustomEliminator`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CustomEliminator {
    pub induction: bool,
    pub type_names: Vec<Name>,
    pub elim_name: Name,
}

/// One persistent custom eliminator row (`None` = global, `Some(ns)` = `scoped` in `ns`).
/// Local registrations live only in [`ActiveScopes`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CustomEliminatorEntry {
    pub eliminator: CustomEliminator,
    pub namespace: Option<Name>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CustomEliminatorError {
    Malformed,
    Limit,
    UnknownDeclaration(Name),
    InvalidEliminator(Name),
    UnsupportedEliminator(Name),
}

impl std::fmt::Display for CustomEliminatorError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Malformed => f.write_str("malformed native custom-eliminator journal"),
            Self::Limit => f.write_str("native custom-eliminator journal resource limit"),
            Self::UnknownDeclaration(name) => write!(
                f,
                "a custom-eliminator entry names {}, which is not admitted",
                name.to_display_string()
            ),
            Self::InvalidEliminator(name) => write!(
                f,
                "invalid custom eliminator declaration {}",
                name.to_display_string()
            ),
            Self::UnsupportedEliminator(name) => write!(
                f,
                "unsupported custom-eliminator type normalization for {}",
                name.to_display_string()
            ),
        }
    }
}
impl std::error::Error for CustomEliminatorError {}

fn codec(problem: InstanceRegistryError) -> CustomEliminatorError {
    match problem {
        InstanceRegistryError::Limit => CustomEliminatorError::Limit,
        _ => CustomEliminatorError::Malformed,
    }
}

pub fn journal_name() -> Name {
    Name::from_components(["FrankenLean", "customEliminator", "v1"])
}

fn descriptor() -> ExtensionDescriptor {
    ExtensionDescriptor {
        name: journal_name(),
        merge: MergeSemantics::AppendOrdered,
        checkpoint: CheckpointSemantics::FullJournal,
        provenance: PayloadProvenance::Understood,
    }
}

pub fn supports(candidate: &ExtensionDescriptor) -> bool {
    *candidate == descriptor()
}

fn spend(remaining: &mut usize) -> Result<(), CustomEliminatorError> {
    *remaining = remaining
        .checked_sub(1)
        .ok_or(CustomEliminatorError::Limit)?;
    Ok(())
}

fn scan(root: &Expr, remaining: &mut usize) -> Result<(), CustomEliminatorError> {
    let mut pending = vec![root];
    let mut seen = HashSet::new();
    while let Some(expr) = pending.pop() {
        spend(remaining)?;
        if !seen.insert(expr.allocation_identity()) {
            continue;
        }
        match expr.node() {
            ExprNode::App { f, a } => pending.extend([f, a]),
            ExprNode::ForallE {
                binder_type, body, ..
            }
            | ExprNode::Lam {
                binder_type, body, ..
            } => pending.extend([binder_type, body]),
            ExprNode::LetE {
                type_, value, body, ..
            } => pending.extend([type_, value, body]),
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => pending.push(expr),
            _ => {}
        }
    }
    Ok(())
}

fn header_whnf(
    env: &Environment,
    declaration: &Name,
    expression: &Expr,
    remaining: &mut usize,
) -> Result<Expr, CustomEliminatorError> {
    let mut head = expression.clone();
    let mut arguments = Vec::new();
    loop {
        spend(remaining)?;
        match head.node() {
            ExprNode::App { f, a } => {
                arguments.push(a.clone());
                head = f.clone();
            }
            ExprNode::MData { expr, .. } => head = expr.clone(),
            ExprNode::LetE { body, value, .. } => {
                scan(body, remaining)?;
                head = body
                    .subst_loose(0, std::slice::from_ref(value))
                    .map_err(|_| CustomEliminatorError::Limit)?;
            }
            ExprNode::Lam { body, .. } if !arguments.is_empty() => {
                scan(body, remaining)?;
                let argument = arguments.pop().ok_or(CustomEliminatorError::Malformed)?;
                head = body
                    .subst_loose(0, &[argument])
                    .map_err(|_| CustomEliminatorError::Limit)?;
            }
            ExprNode::Proj { .. } => {
                return Err(CustomEliminatorError::UnsupportedEliminator(
                    declaration.clone(),
                ));
            }
            ExprNode::Const { name, levels } => {
                let info = env
                    .find(name)
                    .ok_or_else(|| CustomEliminatorError::UnknownDeclaration(name.clone()))?;
                match info {
                    ConstantInfo::Rec(_)
                    | ConstantInfo::Quot(_)
                    | ConstantInfo::Opaque(_)
                    | ConstantInfo::Axiom(_) => {
                        return Err(CustomEliminatorError::UnsupportedEliminator(
                            declaration.clone(),
                        ));
                    }
                    ConstantInfo::Defn(definition) => {
                        let status = crate::reducibility::table(env)
                            .map_err(|error| match error {
                                crate::reducibility::ReducibilityError::Limit
                                | crate::reducibility::ReducibilityError::Instances(
                                    InstanceRegistryError::Limit,
                                ) => CustomEliminatorError::Limit,
                                _ => CustomEliminatorError::Malformed,
                            })?
                            .get(name);
                        if status == Some(crate::reducibility::Reducibility::Irreducible)
                            || (status.is_none() && definition.hints == ReducibilityHints::Opaque)
                            || definition.safety != DefinitionSafety::Safe
                            || env.contains(&Name::str(name.clone(), "_sunfold"))
                        {
                            return Err(CustomEliminatorError::UnsupportedEliminator(
                                declaration.clone(),
                            ));
                        }
                        if !arguments.is_empty()
                            && let Some(projection) = crate::records::projection::class_projection(
                                env,
                                definition,
                                || spend(remaining),
                            )?
                            && crate::instances::InstanceRegistry::read_arc(env)
                                .map_err(codec)?
                                .is_class(&projection.structure)
                        {
                            return Err(CustomEliminatorError::UnsupportedEliminator(
                                declaration.clone(),
                            ));
                        }
                        head = crate::universe::parameters::instantiate(
                            || spend(remaining),
                            || CustomEliminatorError::Malformed,
                            &definition.value,
                            &definition.base.level_params,
                            levels,
                        )?;
                    }
                    _ => break,
                }
            }
            _ => break,
        }
    }
    for argument in arguments.into_iter().rev() {
        spend(remaining)?;
        head = Expr::app(head, argument);
    }
    Ok(head)
}

type Binder = (Name, Expr, BinderInfo);

/// `forallTelescopeReducing`: expose all leading `ForallE` binders while keeping
/// the original conclusion unless WHNF actually exposes another `ForallE`.
fn telescope(
    env: &Environment,
    declaration: &Name,
    type_: &Expr,
    remaining: &mut usize,
) -> Result<(Vec<Binder>, Expr), CustomEliminatorError> {
    let mut binders = Vec::new();
    let mut current = type_.clone();
    loop {
        spend(remaining)?;
        if !matches!(current.node(), ExprNode::ForallE { .. }) {
            match header_whnf(env, declaration, &current, remaining) {
                Ok(reduced) if matches!(reduced.node(), ExprNode::ForallE { .. }) => {
                    current = reduced;
                }
                Ok(_) => return Ok((binders, current)),
                Err(CustomEliminatorError::UnsupportedEliminator(_)) => {
                    // An unreduced non-forall conclusion (e.g. a constant/axiom head)
                    // is kept as-is, matching `forallTelescopeReducing` (`whnfType := false`).
                    return Ok((binders, current));
                }
                Err(error) => return Err(error),
            }
        }
        let ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = current.node()
        else {
            unreachable!("telescope continuation has a forall");
        };
        binders.push((binder_name.clone(), binder_type.clone(), *binder_info));
        current = body.clone();
    }
}

fn app_spine<'a>(
    expr: &'a Expr,
    remaining: &mut usize,
) -> Result<(&'a Expr, Vec<&'a Expr>), CustomEliminatorError> {
    let mut head = expr;
    let mut args = Vec::new();
    loop {
        spend(remaining)?;
        match head.node() {
            ExprNode::App { f, a } => {
                args.push(a);
                head = f;
            }
            ExprNode::MData { expr: inner, .. } => head = inner,
            _ => break,
        }
    }
    args.reverse();
    Ok((head, args))
}

fn app_head<'a>(
    mut expr: &'a Expr,
    remaining: &mut usize,
) -> Result<&'a Expr, CustomEliminatorError> {
    loop {
        spend(remaining)?;
        match expr.node() {
            ExprNode::App { f, .. } => expr = f,
            ExprNode::MData { expr: inner, .. } => expr = inner,
            _ => return Ok(expr),
        }
    }
}

fn close(binders: &[Binder], mut result: Expr) -> Expr {
    for (name, domain, style) in binders.iter().rev() {
        result = Expr::forall_e(name.clone(), domain.clone(), result, *style);
    }
    result
}

/// Mirror `Lean.Meta.altArity`: walk leading `ForallE` and `LetE` binders and check
/// whether the conclusion's head is the motive binder (`motive_base_bvar + depth`).
fn alt_arity(
    motive_base_bvar: Option<usize>,
    alt_type: &Expr,
    remaining: &mut usize,
) -> Result<(usize, bool), CustomEliminatorError> {
    let mut current = alt_type;
    let mut depth = 0usize;
    loop {
        spend(remaining)?;
        match current.node() {
            ExprNode::ForallE { body, .. } | ExprNode::LetE { body, .. } => {
                depth = depth.checked_add(1).ok_or(CustomEliminatorError::Limit)?;
                current = body;
            }
            ExprNode::MData { expr, .. } => current = expr,
            _ => break,
        }
    }
    let head = app_head(current, remaining)?;
    let proves_motive = match (motive_base_bvar, head.node()) {
        (Some(base), ExprNode::BVar { idx }) => base
            .checked_add(depth)
            .is_some_and(|expected| *idx as usize == expected),
        _ => false,
    };
    Ok((depth, proves_motive))
}

/// Whether `expr` mentions free de Bruijn variable `target_bvar` (at outer depth 0).
fn expr_mentions_bvar(
    root: &Expr,
    target_bvar: usize,
    remaining: &mut usize,
) -> Result<bool, CustomEliminatorError> {
    let mut pending = vec![(root, 0usize)];
    let mut seen = HashSet::new();
    while let Some((expr, depth)) = pending.pop() {
        spend(remaining)?;
        if !seen.insert((expr.allocation_identity(), depth)) {
            continue;
        }
        match expr.node() {
            ExprNode::BVar { idx } => {
                if target_bvar
                    .checked_add(depth)
                    .is_some_and(|expected| *idx as usize == expected)
                {
                    return Ok(true);
                }
            }
            ExprNode::App { f, a } => {
                pending.push((f, depth));
                pending.push((a, depth));
            }
            ExprNode::ForallE {
                binder_type, body, ..
            }
            | ExprNode::Lam {
                binder_type, body, ..
            } => {
                let next = depth.checked_add(1).ok_or(CustomEliminatorError::Limit)?;
                pending.push((binder_type, depth));
                pending.push((body, next));
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                let next = depth.checked_add(1).ok_or(CustomEliminatorError::Limit)?;
                pending.push((type_, depth));
                pending.push((value, depth));
                pending.push((body, next));
            }
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                pending.push((expr, depth));
            }
            _ => {}
        }
    }
    Ok(false)
}

fn extract_with_binders(
    env: &Environment,
    elim_name: &Name,
    remaining: &mut usize,
) -> Result<(ElimInfo, Vec<Binder>), CustomEliminatorError> {
    if elim_name.is_anonymous() {
        return Err(CustomEliminatorError::Malformed);
    }
    let info = env
        .find(elim_name)
        .ok_or_else(|| CustomEliminatorError::UnknownDeclaration(elim_name.clone()))?;
    extract_type_with_binders(env, elim_name, &info.constant_val().type_, remaining)
}

fn extract_type_with_binders(
    env: &Environment,
    elim_name: &Name,
    raw_type: &Expr,
    remaining: &mut usize,
) -> Result<(ElimInfo, Vec<Binder>), CustomEliminatorError> {
    let invalid = || CustomEliminatorError::InvalidEliminator(elim_name.clone());
    scan(raw_type, remaining)?;
    let (mut binders, result) = telescope(env, elim_name, raw_type, remaining)?;
    let (motive_head, motive_args) = app_spine(&result, remaining)?;
    let ExprNode::BVar { idx: motive_idx } = motive_head.node() else {
        return Err(invalid());
    };
    if (*motive_idx as usize) >= binders.len() {
        return Err(invalid());
    }
    let motive_pos = binders.len() - 1 - (*motive_idx as usize);

    // Leading motive arguments that are telescope parameters (`motiveArgs.takeWhile (·.isFVar)`).
    let mut targets_pos = Vec::new();
    for arg in &motive_args {
        let mut inner = *arg;
        while let ExprNode::MData { expr, .. } = inner.node() {
            spend(remaining)?;
            inner = expr;
        }
        let ExprNode::BVar { idx } = inner.node() else {
            break;
        };
        if (*idx as usize) >= binders.len() {
            break;
        }
        if targets_pos.len() >= MAX_TARGETS {
            return Err(CustomEliminatorError::Limit);
        }
        targets_pos.push(binders.len() - 1 - (*idx as usize));
    }
    let num_complex_motive_args = motive_args.len() - targets_pos.len();

    // Verify motive type reduces to `motiveArgs.len()` binders returning a `Sort`.
    let (motive_binders, motive_result) =
        telescope(env, elim_name, &binders[motive_pos].1, remaining)?;
    if motive_binders.len() != motive_args.len()
        || !matches!(motive_result.node(), ExprNode::Sort { .. })
    {
        return Err(invalid());
    }
    binders[motive_pos].1 = close(&motive_binders, motive_result);

    // Extract explicit alternatives (`altsInfo`).
    let mut alts_info = Vec::new();
    for (i, (binder_name, binder_type, binder_info)) in binders.iter().enumerate() {
        spend(remaining)?;
        if i == motive_pos || targets_pos.contains(&i) {
            continue;
        }
        if *binder_info == BinderInfo::Default {
            let motive_base = (motive_pos < i).then(|| i - 1 - motive_pos);
            let (num_fields, proves_motive) = alt_arity(motive_base, binder_type, remaining)?;
            alts_info.push(ElimAltInfo {
                name: binder_name.clone(),
                binder_pos: i,
                num_fields,
                proves_motive,
            });
        }
    }

    let elim_type = close(&binders, result);
    let elim_info = ElimInfo {
        elim_name: elim_name.clone(),
        elim_type,
        num_binders: binders.len(),
        motive_pos,
        targets_pos,
        alts_info,
        num_complex_motive_args,
    };
    Ok((elim_info, binders))
}

/// Extract [`ElimInfo`] for any admitted declaration (mirrors `Lean.Meta.getElimInfo`).
pub fn extract_elim_info(
    env: &Environment,
    elim_name: &Name,
) -> Result<ElimInfo, CustomEliminatorError> {
    let mut remaining = MAX_VALIDATION_STEPS;
    let (info, _) = extract_with_binders(env, elim_name, &mut remaining)?;
    Ok(info)
}

/// Extract [`ElimInfo`] for an already partially-applied eliminator expression's
/// type (mirrors `Lean.Meta.getElimExprInfo`, `Lean/Meta/Tactic/ElimInfo.lean`).
pub fn extract_elim_info_from_type(
    env: &Environment,
    elim_name: &Name,
    elim_type: &Expr,
) -> Result<ElimInfo, CustomEliminatorError> {
    let mut remaining = MAX_VALIDATION_STEPS;
    let (info, _) = extract_type_with_binders(env, elim_name, elim_type, &mut remaining)?;
    Ok(info)
}

fn extract_custom_eliminator_bounded(
    env: &Environment,
    elim_name: &Name,
    induction: bool,
    remaining: &mut usize,
) -> Result<CustomEliminator, CustomEliminatorError> {
    let (elim_info, binders) = extract_with_binders(env, elim_name, remaining)?;
    let mut type_names = Vec::new();
    for (i, &target_pos) in elim_info.targets_pos.iter().enumerate() {
        let mut is_implicit_target = false;
        for &later_pos in &elim_info.targets_pos[i + 1..] {
            if target_pos < later_pos
                && expr_mentions_bvar(&binders[later_pos].1, later_pos - 1 - target_pos, remaining)?
            {
                is_implicit_target = true;
                break;
            }
        }
        if !is_implicit_target {
            // `xType.getAppFn` without unfolding aliases (`ElimInfo.lean:175`).
            let head = app_head(&binders[target_pos].1, remaining)?;
            let ExprNode::Const {
                name: type_name, ..
            } = head.node()
            else {
                return Err(CustomEliminatorError::InvalidEliminator(elim_name.clone()));
            };
            type_names.push(type_name.clone());
        }
    }
    Ok(CustomEliminator {
        induction,
        type_names,
        elim_name: elim_name.clone(),
    })
}

/// Compute and validate a [`CustomEliminator`] entry (mirrors `Lean.Meta.mkCustomEliminator`).
pub fn extract_custom_eliminator(
    env: &Environment,
    elim_name: &Name,
    induction: bool,
) -> Result<CustomEliminator, CustomEliminatorError> {
    let mut remaining = MAX_VALIDATION_STEPS;
    extract_custom_eliminator_bounded(env, elim_name, induction, &mut remaining)
}

fn validate_entry(
    env: &Environment,
    eliminator: &CustomEliminator,
    remaining: &mut usize,
) -> Result<(), CustomEliminatorError> {
    let expected = extract_custom_eliminator_bounded(
        env,
        &eliminator.elim_name,
        eliminator.induction,
        remaining,
    )?;
    if expected.type_names != eliminator.type_names {
        return Err(CustomEliminatorError::InvalidEliminator(
            eliminator.elim_name.clone(),
        ));
    }
    Ok(())
}

fn encode(entry: &CustomEliminatorEntry) -> Result<Vec<u8>, CustomEliminatorError> {
    if entry.eliminator.type_names.len() > MAX_TARGETS {
        return Err(CustomEliminatorError::Limit);
    }
    let mut payload = MAGIC.to_vec();
    match &entry.namespace {
        None => payload.push(0),
        Some(namespace) if !namespace.is_anonymous() => {
            payload.push(1);
            write_name(namespace, &mut payload).map_err(codec)?;
        }
        Some(_) => return Err(CustomEliminatorError::Malformed),
    }
    payload.push(u8::from(entry.eliminator.induction));
    write_name(&entry.eliminator.elim_name, &mut payload).map_err(codec)?;
    payload.extend(
        u32::try_from(entry.eliminator.type_names.len())
            .map_err(|_| CustomEliminatorError::Limit)?
            .to_le_bytes(),
    );
    for type_name in &entry.eliminator.type_names {
        write_name(type_name, &mut payload).map_err(codec)?;
    }
    if payload.len() > MAX_ENTRY_BYTES {
        return Err(CustomEliminatorError::Limit);
    }
    Ok(payload)
}

fn decode(payload: &[u8]) -> Result<CustomEliminatorEntry, CustomEliminatorError> {
    if payload.len() > MAX_ENTRY_BYTES {
        return Err(CustomEliminatorError::Limit);
    }
    let mut bytes = payload
        .strip_prefix(MAGIC)
        .ok_or(CustomEliminatorError::Malformed)?;
    let Some((&scope_kind, rest)) = bytes.split_first() else {
        return Err(CustomEliminatorError::Malformed);
    };
    bytes = rest;
    let namespace = match scope_kind {
        0 => None,
        1 => {
            let namespace = read_name(&mut bytes).map_err(codec)?;
            if namespace.is_anonymous() {
                return Err(CustomEliminatorError::Malformed);
            }
            Some(namespace)
        }
        _ => return Err(CustomEliminatorError::Malformed),
    };
    let Some((&induction_byte, rest)) = bytes.split_first() else {
        return Err(CustomEliminatorError::Malformed);
    };
    let induction = match induction_byte {
        0 => false,
        1 => true,
        _ => return Err(CustomEliminatorError::Malformed),
    };
    bytes = rest;
    let elim_name = read_name(&mut bytes).map_err(codec)?;
    if bytes.len() < 4 {
        return Err(CustomEliminatorError::Malformed);
    }
    let (count_bytes, rest) = bytes.split_at(4);
    let count = u32::from_le_bytes(
        count_bytes
            .try_into()
            .map_err(|_| CustomEliminatorError::Malformed)?,
    ) as usize;
    if count > MAX_TARGETS {
        return Err(CustomEliminatorError::Limit);
    }
    bytes = rest;
    let mut type_names = Vec::with_capacity(count);
    for _ in 0..count {
        type_names.push(read_name(&mut bytes).map_err(codec)?);
    }
    if !bytes.is_empty() {
        return Err(CustomEliminatorError::Malformed);
    }
    Ok(CustomEliminatorEntry {
        eliminator: CustomEliminator {
            induction,
            type_names,
            elim_name,
        },
        namespace,
    })
}

/// Append a checked custom-eliminator registration. Repeated/overriding rows are
/// retained in chronological order; last-registered wins during tactic lookup.
pub fn register(
    env: &Environment,
    entry: CustomEliminatorEntry,
) -> Result<Environment, CustomEliminatorError> {
    let mut remaining = MAX_VALIDATION_STEPS;
    validate_entry(env, &entry.eliminator, &mut remaining)?;
    read(env)?;
    let payload = encode(&entry)?;
    let env = match env.extension(&journal_name()) {
        Some(state) if state.len() >= MAX_ROWS => return Err(CustomEliminatorError::Limit),
        Some(_) => env.clone(),
        None => env
            .register_extension(descriptor())
            .map_err(|_| CustomEliminatorError::Malformed)?,
    };
    env.push_extension_entry(&journal_name(), payload)
        .map_err(|_| CustomEliminatorError::Malformed)
}

pub fn read(env: &Environment) -> Result<Vec<CustomEliminatorEntry>, CustomEliminatorError> {
    let Some(extension) = env.extension(&journal_name()) else {
        return Ok(Vec::new());
    };
    if extension.descriptor != descriptor() {
        return Err(CustomEliminatorError::Malformed);
    }
    if extension.len() > MAX_ROWS {
        return Err(CustomEliminatorError::Limit);
    }
    let mut entries = Vec::new();
    let mut remaining = MAX_VALIDATION_STEPS;
    for (entry, validation) in env.metadata_validation_entries(&journal_name()) {
        let entry = decode(&entry.payload)?;
        validate_entry(validation, &entry.eliminator, &mut remaining)?;
        entries.push(entry);
    }
    Ok(entries)
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ActivationKind {
    Namespace(Name),
    Local(CustomEliminator),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Activation {
    kind: ActivationKind,
    at: usize,
}

/// Lexical scope state anchored to the exact journal prefix observed at each activation.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ActiveScopes {
    activations: Arc<Vec<Activation>>,
    anchor: Option<ExtensionState>,
    bytes: usize,
}

impl ActiveScopes {
    pub fn is_active(&self, namespace: &Name) -> bool {
        self.activations.iter().any(
            |entry| matches!(&entry.kind, ActivationKind::Namespace(name) if name == namespace),
        )
    }

    pub fn activate(
        &mut self,
        env: &Environment,
        namespace: &Name,
    ) -> Result<(), CustomEliminatorError> {
        self.validate_prefix(env)?;
        read(env)?;
        if namespace.is_anonymous() || self.is_active(namespace) {
            return Ok(());
        }
        let mut encoded = Vec::new();
        write_name(namespace, &mut encoded).map_err(codec)?;
        self.push(
            env,
            ActivationKind::Namespace(namespace.clone()),
            encoded.len(),
        )
    }

    pub fn register_local(
        &mut self,
        env: &Environment,
        eliminator: CustomEliminator,
    ) -> Result<(), CustomEliminatorError> {
        self.validate_prefix(env)?;
        read(env)?;
        let mut remaining = MAX_VALIDATION_STEPS;
        validate_entry(env, &eliminator, &mut remaining)?;
        let payload = encode(&CustomEliminatorEntry {
            eliminator: eliminator.clone(),
            namespace: None,
        })?;
        self.push(env, ActivationKind::Local(eliminator), payload.len())
    }

    fn push(
        &mut self,
        env: &Environment,
        kind: ActivationKind,
        bytes: usize,
    ) -> Result<(), CustomEliminatorError> {
        let bytes = self
            .bytes
            .checked_add(bytes)
            .filter(|bytes| *bytes <= MAX_SCOPE_BYTES)
            .ok_or(CustomEliminatorError::Limit)?;
        if self.activations.len() >= MAX_ROWS {
            return Err(CustomEliminatorError::Limit);
        }
        let anchor = env.extension(&journal_name()).cloned();
        let at = anchor.as_ref().map_or(0, ExtensionState::len);
        Arc::make_mut(&mut self.activations).push(Activation { kind, at });
        self.anchor = anchor;
        self.bytes = bytes;
        Ok(())
    }

    fn validate_prefix(&self, env: &Environment) -> Result<(), CustomEliminatorError> {
        if let Some(anchor) = &self.anchor {
            let current = env
                .extension(&journal_name())
                .ok_or(CustomEliminatorError::Malformed)?;
            if current.descriptor != anchor.descriptor
                || current.len() < anchor.len()
                || !anchor.entries().zip(current.entries()).all(|(a, b)| a == b)
            {
                return Err(CustomEliminatorError::Malformed);
            }
        }
        Ok(())
    }
}

/// Active custom eliminators in exact chronological insertion order (last wins).
pub fn read_with_scopes(
    env: &Environment,
    scopes: &ActiveScopes,
) -> Result<Vec<CustomEliminator>, CustomEliminatorError> {
    scopes.validate_prefix(env)?;
    let entries = read(env)?;
    let mut active = BTreeSet::new();
    let mut visible: Vec<CustomEliminator> = Vec::new();
    let mut remaining = MAX_VALIDATION_STEPS;
    let mut activation = scopes.activations.iter().peekable();
    let push_if_present = |visible: &mut Vec<CustomEliminator>, elim: &CustomEliminator| {
        if env.contains(&elim.elim_name) {
            visible.push(elim.clone());
        }
    };
    for at in 0..=entries.len() {
        while activation
            .peek()
            .is_some_and(|activation| activation.at == at)
        {
            let item = activation.next().ok_or(CustomEliminatorError::Malformed)?;
            match &item.kind {
                ActivationKind::Namespace(namespace) => {
                    if active.insert(namespace.clone()) {
                        for entry in &entries[..at] {
                            if entry.namespace.as_ref() == Some(namespace) {
                                push_if_present(&mut visible, &entry.eliminator);
                            }
                        }
                    }
                }
                ActivationKind::Local(eliminator) => {
                    validate_entry(env, eliminator, &mut remaining)?;
                    push_if_present(&mut visible, eliminator);
                }
            }
        }
        if let Some(entry) = entries.get(at)
            && entry
                .namespace
                .as_ref()
                .is_none_or(|namespace| active.contains(namespace))
        {
            push_if_present(&mut visible, &entry.eliminator);
        }
    }
    if activation.next().is_some() {
        return Err(CustomEliminatorError::Malformed);
    }
    Ok(visible)
}

/// Look up the active custom eliminator for `(induction, target_type_names)` (last wins).
pub fn lookup(
    env: &Environment,
    scopes: &ActiveScopes,
    induction: bool,
    target_type_names: &[Name],
) -> Result<Option<Name>, CustomEliminatorError> {
    let entries = read_with_scopes(env, scopes)?;
    Ok(entries
        .into_iter()
        .rev()
        .find(|entry| entry.induction == induction && entry.type_names == target_type_names)
        .map(|entry| entry.elim_name))
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::level::Level;
    use fln_env::constants::{AxiomVal, ConstantVal, DefinitionVal};

    fn n(value: &str) -> Name {
        Name::from_components(value.split('.'))
    }
    fn c(value: &str) -> Expr {
        Expr::const_(n(value), Vec::new())
    }
    fn forall(name: &str, domain: Expr, body: Expr, info: BinderInfo) -> Expr {
        Expr::forall_e(n(name), domain, body, info)
    }
    fn axiom(env: Environment, label: &str, type_: Expr) -> Environment {
        env.add_decl(ConstantInfo::Axiom(AxiomVal {
            base: ConstantVal {
                name: n(label),
                level_params: Vec::new(),
                type_,
            },
            is_unsafe: false,
        }))
        .unwrap()
    }
    fn base_bit_env() -> Environment {
        let env = axiom(Environment::new(), "Bit", Expr::sort(Level::one()));
        let env = axiom(env, "Bit.zero", c("Bit"));
        let env = axiom(env, "Bit.one", c("Bit"));
        let env = axiom(env, "True", Expr::sort(Level::zero()));
        // {m : Bit -> Sort 1} (hi : m Bit.one) (lo : m Bit.zero) (b : Bit) : m b
        let elim_ty = forall(
            "m",
            forall("_", c("Bit"), Expr::sort(Level::one()), BinderInfo::Default),
            forall(
                "hi",
                Expr::app(Expr::bvar(0).unwrap(), c("Bit.one")),
                forall(
                    "lo",
                    Expr::app(Expr::bvar(1).unwrap(), c("Bit.zero")),
                    forall(
                        "b",
                        c("Bit"),
                        Expr::app(Expr::bvar(3).unwrap(), Expr::bvar(0).unwrap()),
                        BinderInfo::Default,
                    ),
                    BinderInfo::Default,
                ),
                BinderInfo::Default,
            ),
            BinderInfo::Implicit,
        );
        let env = axiom(env, "e1", elim_ty.clone());
        let env = axiom(env, "e2", elim_ty.clone());
        axiom(env, "e3", elim_ty)
    }

    #[test]
    fn extract_elim_info_reads_motive_targets_and_explicit_alternatives() {
        let env = base_bit_env();
        let info = extract_elim_info(&env, &n("e1")).unwrap();
        assert_eq!(info.motive_pos, 0);
        assert_eq!(info.targets_pos, vec![3]);
        assert_eq!(info.alts_info.len(), 2);
        assert_eq!(info.alts_info[0].name, n("hi"));
        assert_eq!(info.alts_info[0].binder_pos, 1);
        assert_eq!(info.alts_info[0].num_fields, 0);
        assert!(info.alts_info[0].proves_motive);
        assert_eq!(info.alts_info[1].name, n("lo"));
        assert_eq!(info.alts_info[1].binder_pos, 2);
        assert!(info.alts_info[1].proves_motive);

        let custom = extract_custom_eliminator(&env, &n("e1"), false).unwrap();
        assert_eq!(
            custom,
            CustomEliminator {
                induction: false,
                type_names: vec![n("Bit")],
                elim_name: n("e1"),
            }
        );
    }

    #[test]
    fn implicit_index_targets_are_omitted_from_custom_eliminator_key() {
        let env = axiom(Environment::new(), "Nat", Expr::sort(Level::one()));
        let env = axiom(
            env,
            "Vec",
            forall("_", c("Nat"), Expr::sort(Level::one()), BinderInfo::Default),
        );
        // {m : (n : Nat) -> Vec n -> Sort 1} (a : (n : Nat) -> (v : Vec n) -> m n v) {n : Nat} (v : Vec n) : m n v
        let motive_ty = forall(
            "n",
            c("Nat"),
            forall(
                "_",
                Expr::app(c("Vec"), Expr::bvar(0).unwrap()),
                Expr::sort(Level::one()),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        let alt_ty = forall(
            "n",
            c("Nat"),
            forall(
                "v",
                Expr::app(c("Vec"), Expr::bvar(0).unwrap()),
                Expr::app(
                    Expr::app(Expr::bvar(2).unwrap(), Expr::bvar(1).unwrap()),
                    Expr::bvar(0).unwrap(),
                ),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        let elim_ty = forall(
            "m",
            motive_ty,
            forall(
                "caseA",
                alt_ty,
                forall(
                    "n",
                    c("Nat"),
                    forall(
                        "v",
                        Expr::app(c("Vec"), Expr::bvar(0).unwrap()),
                        Expr::app(
                            Expr::app(Expr::bvar(3).unwrap(), Expr::bvar(1).unwrap()),
                            Expr::bvar(0).unwrap(),
                        ),
                        BinderInfo::Default,
                    ),
                    BinderInfo::Implicit,
                ),
                BinderInfo::Default,
            ),
            BinderInfo::Implicit,
        );
        let env = axiom(env, "vecElim", elim_ty);
        let custom = extract_custom_eliminator(&env, &n("vecElim"), true).unwrap();
        // `n` is depended on by `v : Vec n`, so only `Vec` enters the key.
        assert_eq!(custom.type_names, vec![n("Vec")]);
    }

    #[test]
    fn alias_target_preserves_unfolded_head_name() {
        let env = base_bit_env();
        let env = env
            .add_decl(ConstantInfo::Defn(DefinitionVal {
                base: ConstantVal {
                    name: n("BitAlias"),
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::one()),
                },
                value: c("Bit"),
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: vec![n("BitAlias")],
            }))
            .unwrap();
        let elim_ty = forall(
            "m",
            forall(
                "_",
                c("BitAlias"),
                Expr::sort(Level::one()),
                BinderInfo::Default,
            ),
            forall(
                "x",
                c("BitAlias"),
                Expr::app(Expr::bvar(1).unwrap(), Expr::bvar(0).unwrap()),
                BinderInfo::Default,
            ),
            BinderInfo::Implicit,
        );
        let env = axiom(env, "aliasElim", elim_ty);
        let custom = extract_custom_eliminator(&env, &n("aliasElim"), false).unwrap();
        assert_eq!(custom.type_names, vec![n("BitAlias")]);
    }

    #[test]
    fn invalid_shapes_are_refused() {
        let env = base_bit_env();
        let env = axiom(
            env,
            "notMotive",
            forall("b", c("Bit"), c("Bit"), BinderInfo::Default),
        );
        let env = axiom(
            env,
            "varTarget",
            forall(
                "A",
                Expr::sort(Level::one()),
                forall(
                    "m",
                    forall(
                        "_",
                        Expr::bvar(0).unwrap(),
                        Expr::sort(Level::one()),
                        BinderInfo::Default,
                    ),
                    forall(
                        "x",
                        Expr::bvar(1).unwrap(),
                        Expr::app(Expr::bvar(1).unwrap(), Expr::bvar(0).unwrap()),
                        BinderInfo::Default,
                    ),
                    BinderInfo::Implicit,
                ),
                BinderInfo::Implicit,
            ),
        );
        assert_eq!(
            extract_custom_eliminator(&env, &n("notMotive"), false),
            Err(CustomEliminatorError::InvalidEliminator(n("notMotive")))
        );
        assert_eq!(
            extract_custom_eliminator(&env, &n("varTarget"), false),
            Err(CustomEliminatorError::InvalidEliminator(n("varTarget")))
        );
    }

    #[test]
    fn lookup_honors_last_registered_and_scope_restoration() {
        let mut env = base_bit_env();
        let e1 = extract_custom_eliminator(&env, &n("e1"), false).unwrap();
        let e2 = extract_custom_eliminator(&env, &n("e2"), false).unwrap();
        let e3 = extract_custom_eliminator(&env, &n("e3"), false).unwrap();
        env = register(
            &env,
            CustomEliminatorEntry {
                eliminator: e1.clone(),
                namespace: None,
            },
        )
        .unwrap();
        env = register(
            &env,
            CustomEliminatorEntry {
                eliminator: e2.clone(),
                namespace: Some(n("S")),
            },
        )
        .unwrap();

        let mut scopes = ActiveScopes::default();
        assert_eq!(
            lookup(&env, &scopes, false, &[n("Bit")]).unwrap(),
            Some(n("e1"))
        );
        assert_eq!(lookup(&env, &scopes, true, &[n("Bit")]).unwrap(), None);

        let saved = scopes.clone();
        scopes.activate(&env, &n("S")).unwrap();
        assert_eq!(
            lookup(&env, &scopes, false, &[n("Bit")]).unwrap(),
            Some(n("e2"))
        );
        scopes.register_local(&env, e3).unwrap();
        assert_eq!(
            lookup(&env, &scopes, false, &[n("Bit")]).unwrap(),
            Some(n("e3"))
        );
        // Restoring scope removes local and scoped activation, exposing global e1 again.
        assert_eq!(
            lookup(&env, &saved, false, &[n("Bit")]).unwrap(),
            Some(n("e1"))
        );
    }
}
