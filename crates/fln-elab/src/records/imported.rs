//! Source and imported structure identities bound to admitted declarations.
//!
//! This journal retains the pin's physical fields and direct extends-clause
//! order. Source rows also identify generated defaults for compiler scheduling.
//! They do not admit constants or select default values. Source safety checks
//! govern whether an imported structure can be constructed.
use super::inheritance::{RecordParent, RecordParents};
use super::{RecordBudget, RecordError};
use crate::instances::{InstanceRegistryError, read_name, write_name};
use crate::journal_memo::JournalMemo;
use crate::ordered::OrdMap;
use fln_core::expr::{BinderInfo, Expr, ExprNode};
use fln_core::level::Level;
use fln_core::name::{LeafView, Name};
use fln_env::constants::{ConstantInfo, DefinitionSafety, InductiveVal, ReducibilityHints};
use fln_env::environment::Environment;
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

mod equality;
pub mod export;
pub use equality::same_interface;

const MAGIC: &[u8] = b"FLNRIMP\x01";
const WITH_DEFAULTS: &[u8] = b"FLNRIMP\x02";
const MAX_ROWS: usize = 16_384;
const MAX_BYTES: usize = 16 * 1024 * 1024;
const MAX_PAYLOAD: usize = 1024 * 1024;
const MAX_CELLS: usize = 65_536;
const MAX_NODES: usize = 1_000_000;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructureField {
    pub name: Name,
    pub projection: Name,
    pub subobject: Option<Name>,
    pub binder_info: BinderInfo,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructureParent {
    pub name: Name,
    pub subobject: bool,
    pub projection: Name,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructureEntry {
    pub name: Name,
    /// The actual constructor field order.
    pub fields: Vec<StructureField>,
    /// Direct parents in the original extends-clause order. A physical subobject
    /// can instead be an ancestor promoted by the pin's shared-field layout.
    pub parents: Vec<StructureParent>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ImportedStructures {
    entries: OrdMap<Name, Arc<StructureEntry>>,
    generated_defaults: OrdMap<Name, Vec<Name>>,
}

/// Every row, the parents they were checked against, and what they left of the cell limit.
#[derive(Clone)]
struct AllRows {
    registry: ImportedStructures,
    native: RecordParents,
    cells_left: usize,
}

impl Default for AllRows {
    fn default() -> Self {
        Self {
            registry: ImportedStructures::default(),
            native: RecordParents::default(),
            cells_left: MAX_CELLS,
        }
    }
}

thread_local! {
    /// The rows of visible structures, with the rows they are a view of.
    static VISIBLE: RefCell<JournalMemo<(ImportedStructures, ImportedStructures)>> =
        const { RefCell::new(JournalMemo::new()) };
    static ALL: RefCell<JournalMemo<AllRows>> = const { RefCell::new(JournalMemo::new()) };
}

/// What this thread has kept of the structures and their parents, for the threads that call the
/// result ([`crate::warm`]).
pub(crate) fn hand_over() -> crate::warm::Installer {
    let visible = VISIBLE.with_borrow(Clone::clone);
    let all = ALL.with_borrow(Clone::clone);
    let parents = super::inheritance::hand_over();
    Box::new(move || {
        VISIBLE.set(visible.clone());
        ALL.set(all.clone());
        parents();
    })
}

fn extension_name() -> Name {
    Name::from_components(["FrankenLean", "importedStructures", "v1"])
}

fn descriptor() -> ExtensionDescriptor {
    ExtensionDescriptor {
        name: extension_name(),
        merge: MergeSemantics::AppendOrdered,
        checkpoint: CheckpointSemantics::FullJournal,
        provenance: PayloadProvenance::Understood,
    }
}

fn codec_error(error: InstanceRegistryError) -> RecordError {
    if error == InstanceRegistryError::Limit {
        RecordError::ResourceLimit
    } else {
        RecordError::InvalidTelescope
    }
}

fn tick(remaining: &mut usize) -> Result<(), RecordError> {
    *remaining = remaining.checked_sub(1).ok_or(RecordError::ResourceLimit)?;
    Ok(())
}

fn family<'a>(env: &'a Environment, name: &Name) -> Result<&'a InductiveVal, RecordError> {
    let Some(ConstantInfo::Induct(family)) = env.find(name) else {
        return Err(RecordError::InvalidTelescope);
    };
    if family.num_indices != 0 || family.ctors.len() != 1 {
        return Err(RecordError::InvalidTelescope);
    }
    Ok(family)
}

fn record_head<'a>(mut expr: &'a Expr, remaining: &mut usize) -> Result<&'a Name, RecordError> {
    loop {
        tick(remaining)?;
        match expr.node() {
            ExprNode::App { f, .. } => expr = f,
            ExprNode::Const { name, .. } => return Ok(name),
            _ => return Err(RecordError::InvalidTelescope),
        }
    }
}

/// An admitted generated projection has the child's parameters followed by one
/// receiver. Its value and type must expose those same domains. Safe proof
/// fields use theorem declarations, as in the pin's `Meta.mkProjections`.
/// Binder styles may differ because implicit type parameters are inferred
/// independently; declaration kind and the complete body remain authoritative.
fn projection_body<'a>(
    env: &'a Environment,
    child: &InductiveVal,
    projection: &Name,
    remaining: &mut usize,
) -> Result<(&'a Expr, &'a Expr), RecordError> {
    tick(remaining)?;
    let (base, mut value) = match env.find(projection) {
        Some(ConstantInfo::Defn(definition))
            if definition.safety != DefinitionSafety::Partial
                && (definition.safety == DefinitionSafety::Safe || child.is_unsafe) =>
        {
            (&definition.base, &definition.value)
        }
        Some(ConstantInfo::Thm(theorem)) => (&theorem.base, &theorem.value),
        _ => return Err(RecordError::InvalidTelescope),
    };
    if base.level_params != child.base.level_params {
        return Err(RecordError::InvalidTelescope);
    }
    let count = usize::try_from(child.num_params).map_err(|_| RecordError::ResourceLimit)?;
    if count >= RecordBudget::default().max_binders {
        return Err(RecordError::ResourceLimit);
    }
    let mut type_ = &base.type_;
    let mut parameters = &child.base.type_;
    for index in 0..=count {
        tick(remaining)?;
        let (
            ExprNode::Lam {
                binder_type: value_domain,
                body: value_body,
                ..
            },
            ExprNode::ForallE {
                binder_type: type_domain,
                body: type_body,
                ..
            },
        ) = (value.node(), type_.node())
        else {
            return Err(RecordError::InvalidTelescope);
        };
        if !equality::expression(value_domain, type_domain, remaining)? {
            return Err(RecordError::InvalidTelescope);
        }
        if index < count {
            let ExprNode::ForallE {
                binder_type, body, ..
            } = parameters.node()
            else {
                return Err(RecordError::InvalidTelescope);
            };
            if !equality::expression(type_domain, binder_type, remaining)? {
                return Err(RecordError::InvalidTelescope);
            }
            parameters = body;
        } else {
            let mut receiver = Expr::const_(
                child.base.name.clone(),
                child
                    .base
                    .level_params
                    .iter()
                    .cloned()
                    .map(Level::param)
                    .collect(),
            );
            for parameter in 0..count {
                tick(remaining)?;
                let index =
                    u32::try_from(count - 1 - parameter).map_err(|_| RecordError::ResourceLimit)?;
                receiver = Expr::app(
                    receiver,
                    Expr::bvar(index).map_err(|_| RecordError::ResourceLimit)?,
                );
            }
            if !equality::expression(type_domain, &receiver, remaining)? {
                return Err(RecordError::InvalidTelescope);
            }
        }
        value = value_body;
        type_ = type_body;
    }
    Ok((value, type_))
}

fn validate(
    env: &Environment,
    row: &StructureEntry,
    defaults: &[Name],
    remaining: &mut usize,
) -> Result<Vec<RecordParent>, RecordError> {
    tick(remaining)?;
    if row.name.is_anonymous() {
        return Err(RecordError::InvalidName);
    }
    let child = family(env, &row.name)?;
    let Some(ConstantInfo::Ctor(ctor)) = env.find(&child.ctors[0]) else {
        return Err(RecordError::InvalidTelescope);
    };
    if ctor.induct != row.name
        || ctor.num_params != child.num_params
        || ctor.base.level_params != child.base.level_params
        || ctor.is_unsafe != child.is_unsafe
        || usize::try_from(ctor.num_fields).ok() != Some(row.fields.len())
    {
        return Err(RecordError::InvalidTelescope);
    }
    let count = usize::try_from(ctor.num_params)
        .ok()
        .and_then(|parameters| parameters.checked_add(row.fields.len()))
        .ok_or(RecordError::ResourceLimit)?;
    if count > RecordBudget::default().max_binders
        || row.parents.len() > RecordBudget::default().max_binders
    {
        return Err(RecordError::ResourceLimit);
    }
    let mut cursor = &ctor.base.type_;
    for _ in 0..ctor.num_params {
        tick(remaining)?;
        let ExprNode::ForallE { body, .. } = cursor.node() else {
            return Err(RecordError::InvalidTelescope);
        };
        cursor = body;
    }
    let mut names = BTreeSet::new();
    let mut projections = BTreeSet::new();
    let mut subobjects = BTreeSet::new();
    let mut native_parents = Vec::new();
    for (index, field) in row.fields.iter().enumerate() {
        tick(remaining)?;
        if !field.name.parent().is_anonymous()
            || !matches!(field.name.leaf_view(), LeafView::Str(component) if !component.is_empty())
        {
            return Err(RecordError::InvalidName);
        }
        if !names.insert(field.name.clone()) || !projections.insert(field.projection.clone()) {
            return Err(RecordError::DuplicateField);
        }
        let ExprNode::ForallE {
            binder_name,
            binder_type,
            binder_info,
            body,
        } = cursor.node()
        else {
            return Err(RecordError::InvalidTelescope);
        };
        if binder_name != &field.name || binder_info != &field.binder_info {
            return Err(RecordError::InvalidTelescope);
        }
        let (projected, _) = projection_body(env, child, &field.projection, remaining)?;
        if !matches!(
            projected.node(),
            ExprNode::Proj { struct_name, idx, expr }
                if struct_name == &row.name
                    && *idx == index as u64
                    && matches!(expr.node(), ExprNode::BVar { idx: 0 })
        ) {
            return Err(RecordError::InvalidTelescope);
        }
        if let Some(parent) = &field.subobject {
            if parent == &row.name
                || !subobjects.insert(parent.clone())
                || record_head(binder_type, remaining)? != parent
            {
                return Err(RecordError::InvalidTelescope);
            }
            let parent_info = family(env, parent)?;
            // Metadata for unsafe/recursive records remains data. Only the
            // existing safe nonrecursive record profile gains field traversal.
            if !child.is_unsafe && !child.is_rec && !parent_info.is_unsafe && !parent_info.is_rec {
                native_parents.push(RecordParent {
                    record: row.name.clone(),
                    field: u32::try_from(index).map_err(|_| RecordError::ResourceLimit)?,
                    parent: parent.clone(),
                });
            }
        }
        cursor = body;
    }
    if record_head(cursor, remaining)? != &row.name {
        return Err(RecordError::InvalidTelescope);
    }
    let mut seen_defaults = BTreeSet::new();
    for helper in defaults {
        tick(remaining)?;
        let projection = helper.parent();
        // Private fields have actual projection identities. A flattened
        // inherited field need not have a physical projection on the child.
        if !projections.contains(&projection)
            && (row.parents.is_empty() || projection.parent() != row.name)
        {
            return Err(RecordError::InvalidName);
        }
        if !matches!(
            helper.leaf_view(),
            LeafView::Str("_default" | "_inherited_default" | "_fln_inherited_default")
        ) || !seen_defaults.insert(helper)
        {
            return Err(RecordError::InvalidName);
        }
        let Some(ConstantInfo::Defn(definition)) = env.find(helper) else {
            return Err(RecordError::InvalidTelescope);
        };
        if definition.safety != DefinitionSafety::Safe
            || definition.hints != ReducibilityHints::Abbrev
            || definition.base.level_params != child.base.level_params
        {
            return Err(RecordError::InvalidTelescope);
        }
    }
    let mut parents = BTreeSet::new();
    for parent in &row.parents {
        tick(remaining)?;
        if parent.name == row.name || !parents.insert(parent.name.clone()) {
            return Err(RecordError::InvalidTelescope);
        }
        family(env, &parent.name)?;
        let physical = row.fields.iter().find(|field| {
            field.subobject.as_ref() == Some(&parent.name) && field.projection == parent.projection
        });
        if parent.subobject {
            if physical.is_none() {
                return Err(RecordError::InvalidTelescope);
            }
        } else {
            if physical.is_some() {
                return Err(RecordError::InvalidTelescope);
            }
            let (_, target) = projection_body(env, child, &parent.projection, remaining)?;
            if record_head(target, remaining)? != &parent.name {
                return Err(RecordError::InvalidTelescope);
            }
        }
    }
    Ok(native_parents)
}

fn acyclic<'a, 'e>(
    entry: impl Fn(&Name) -> Option<&'e StructureEntry>,
    roots: impl IntoIterator<Item = &'a Name>,
    remaining: &mut usize,
) -> Result<(), RecordError> {
    let mut complete = BTreeSet::new();
    let mut active = BTreeSet::new();
    for root in roots {
        let mut pending = vec![(root.clone(), false)];
        while let Some((name, leave)) = pending.pop() {
            tick(remaining)?;
            if leave {
                active.remove(&name);
                complete.insert(name);
                continue;
            }
            if complete.contains(&name) {
                continue;
            }
            if !active.insert(name.clone()) {
                return Err(RecordError::InvalidTelescope);
            }
            pending.push((name.clone(), true));
            if let Some(row) = entry(&name) {
                for parent in row
                    .fields
                    .iter()
                    .filter_map(|field| field.subobject.as_ref())
                    .chain(row.parents.iter().map(|parent| &parent.name))
                {
                    tick(remaining)?;
                    pending.push((parent.clone(), false));
                }
            }
        }
    }
    Ok(())
}

fn take<'a>(bytes: &mut &'a [u8], count: usize) -> Result<&'a [u8], RecordError> {
    let (part, rest) = bytes
        .split_at_checked(count)
        .ok_or(RecordError::InvalidTelescope)?;
    *bytes = rest;
    Ok(part)
}

fn byte(bytes: &mut &[u8]) -> Result<u8, RecordError> {
    Ok(take(bytes, 1)?[0])
}

fn count(bytes: &mut &[u8], cells: &mut usize) -> Result<usize, RecordError> {
    let value = u32::from_le_bytes(
        take(bytes, 4)?
            .try_into()
            .map_err(|_| RecordError::InvalidTelescope)?,
    ) as usize;
    *cells = cells.checked_sub(value).ok_or(RecordError::ResourceLimit)?;
    Ok(value)
}

fn decode(
    bytes: &mut &[u8],
    cells: &mut usize,
) -> Result<(StructureEntry, Vec<Name>), RecordError> {
    let version = take(bytes, MAGIC.len())?;
    if version != MAGIC && version != WITH_DEFAULTS {
        return Err(RecordError::InvalidTelescope);
    }
    let name = read_name(bytes).map_err(codec_error)?;
    let field_count = count(bytes, cells)?;
    let mut fields = Vec::new();
    fields
        .try_reserve_exact(field_count)
        .map_err(|_| RecordError::ResourceLimit)?;
    for _ in 0..field_count {
        let name = read_name(bytes).map_err(codec_error)?;
        let projection = read_name(bytes).map_err(codec_error)?;
        let subobject = match byte(bytes)? {
            0 => None,
            1 => Some(read_name(bytes).map_err(codec_error)?),
            _ => return Err(RecordError::InvalidTelescope),
        };
        let binder_info = match byte(bytes)? {
            0 => BinderInfo::Default,
            1 => BinderInfo::Implicit,
            2 => BinderInfo::StrictImplicit,
            3 => BinderInfo::InstImplicit,
            _ => return Err(RecordError::InvalidTelescope),
        };
        fields.push(StructureField {
            name,
            projection,
            subobject,
            binder_info,
        });
    }
    let parent_count = count(bytes, cells)?;
    let mut parents = Vec::new();
    parents
        .try_reserve_exact(parent_count)
        .map_err(|_| RecordError::ResourceLimit)?;
    for _ in 0..parent_count {
        let name = read_name(bytes).map_err(codec_error)?;
        let projection = read_name(bytes).map_err(codec_error)?;
        let subobject = match byte(bytes)? {
            0 => false,
            1 => true,
            _ => return Err(RecordError::InvalidTelescope),
        };
        parents.push(StructureParent {
            name,
            subobject,
            projection,
        });
    }
    let mut defaults = Vec::new();
    if version == WITH_DEFAULTS {
        let n = count(bytes, cells)?;
        if n == 0 {
            return Err(RecordError::InvalidTelescope);
        }
        defaults
            .try_reserve_exact(n)
            .map_err(|_| RecordError::ResourceLimit)?;
        for _ in 0..n {
            defaults.push(read_name(bytes).map_err(codec_error)?);
        }
    }
    if !bytes.is_empty() {
        return Err(RecordError::InvalidTelescope);
    }
    Ok((
        StructureEntry {
            name,
            fields,
            parents,
        },
        defaults,
    ))
}

/// Have the environment decode, on several threads, the declarations that the rows from `start` on
/// are checked against: nearly all the time of the first check goes there. It keeps them, and the
/// check asks for each again.
fn decode_ahead(env: &Environment, start: usize) {
    const LEAST: usize = 16;
    let journal = extension_name();
    let rows = env.metadata_validation_entries(&journal).skip(start);
    let rows: Vec<_> = rows.collect();
    if rows.len() < 2 * LEAST {
        return;
    }
    fln_parse::shares::read_rows(rows.into_iter(), LEAST, |(entry, validation)| {
        // The check meters the rows, and refuses one that this cannot read.
        let mut cells = MAX_CELLS;
        let Ok((row, _)) = decode(&mut entry.payload.as_ref(), &mut cells) else {
            return;
        };
        if let Some(ConstantInfo::Induct(family)) = validation.find(&row.name)
            && let Some(constructor) = family.ctors.first()
        {
            let _ = validation.find(constructor);
        }
        let fields = row.fields.iter().map(|field| &field.projection);
        let parents = row.parents.iter().map(|parent| &parent.projection);
        for projection in fields.chain(parents) {
            let _ = validation.find(projection);
        }
    });
}

fn encode(row: &StructureEntry, defaults: &[Name]) -> Result<Vec<u8>, RecordError> {
    let version = if defaults.is_empty() {
        MAGIC
    } else {
        WITH_DEFAULTS
    };
    let mut bytes = version.to_vec();
    write_name(&row.name, &mut bytes).map_err(codec_error)?;
    bytes.extend(
        u32::try_from(row.fields.len())
            .map_err(|_| RecordError::ResourceLimit)?
            .to_le_bytes(),
    );
    for field in &row.fields {
        write_name(&field.name, &mut bytes).map_err(codec_error)?;
        write_name(&field.projection, &mut bytes).map_err(codec_error)?;
        bytes.push(u8::from(field.subobject.is_some()));
        if let Some(parent) = &field.subobject {
            write_name(parent, &mut bytes).map_err(codec_error)?;
        }
        bytes.push(match field.binder_info {
            BinderInfo::Default => 0,
            BinderInfo::Implicit => 1,
            BinderInfo::StrictImplicit => 2,
            BinderInfo::InstImplicit => 3,
        });
    }
    bytes.extend(
        u32::try_from(row.parents.len())
            .map_err(|_| RecordError::ResourceLimit)?
            .to_le_bytes(),
    );
    for parent in &row.parents {
        write_name(&parent.name, &mut bytes).map_err(codec_error)?;
        write_name(&parent.projection, &mut bytes).map_err(codec_error)?;
        bytes.push(u8::from(parent.subobject));
    }
    if !defaults.is_empty() {
        bytes.extend(
            u32::try_from(defaults.len())
                .map_err(|_| RecordError::ResourceLimit)?
                .to_le_bytes(),
        );
        for helper in defaults {
            write_name(helper, &mut bytes).map_err(codec_error)?;
        }
    }
    if bytes.len() > MAX_PAYLOAD {
        return Err(RecordError::ResourceLimit);
    }
    Ok(bytes)
}

impl ImportedStructures {
    /// Only the record elaborator supplies this inventory. A later definition
    /// named like a default, even for a real field, is still executable.
    pub fn generated_defaults(&self, record: &Name) -> &[Name] {
        self.generated_defaults
            .get(record)
            .map_or(&[], Vec::as_slice)
    }

    pub fn get(&self, name: &Name) -> Option<&StructureEntry> {
        self.entries.get(name).map(Arc::as_ref)
    }

    /// Relaxed C3 parent resolution order for `root` (`getStructureResolutionOrder`,
    /// vendored `Lean/Structure.lean`), starting with `root` itself.
    pub fn resolution_order(
        &self,
        root: &Name,
        budget: RecordBudget,
    ) -> Result<Vec<Name>, RecordError> {
        let mut remaining = budget.max_nodes;
        let mut orders: BTreeMap<Name, Vec<Name>> = BTreeMap::new();
        let mut visiting = BTreeSet::new();
        let mut work = vec![(root.clone(), false)];
        while let Some((name, finish)) = work.pop() {
            tick(&mut remaining)?;
            if orders.contains_key(&name) {
                continue;
            }
            let Some(entry) = self.entries.get(&name) else {
                return Err(RecordError::InvalidTelescope);
            };
            let direct: Vec<Name> = entry
                .parents
                .iter()
                .map(|parent| parent.name.clone())
                .collect();
            if !finish {
                if !visiting.insert(name.clone()) {
                    return Err(RecordError::InvalidTelescope);
                }
                if visiting.len() >= budget.max_binders {
                    return Err(RecordError::ResourceLimit);
                }
                work.push((name, true));
                for parent in direct.iter().rev() {
                    tick(&mut remaining)?;
                    if !orders.contains_key(parent) {
                        work.push((parent.clone(), false));
                    }
                }
                continue;
            }
            let mut rows = vec![direct.clone()];
            for parent in direct {
                tick(&mut remaining)?;
                rows.push(
                    orders
                        .get(&parent)
                        .cloned()
                        .ok_or(RecordError::InvalidTelescope)?,
                );
            }
            rows.retain(|row| !row.is_empty());
            let mut order = vec![name.clone()];
            while !rows.is_empty() {
                tick(&mut remaining)?;
                let mut selected = None;
                'selection: for dropped in 0..rows.len() {
                    let high = rows.len() - dropped;
                    for index in 0..high {
                        tick(&mut remaining)?;
                        let candidate = &rows[index][0];
                        let mut consistent = true;
                        for (other, row) in rows.iter().take(high).enumerate() {
                            if other == index {
                                continue;
                            }
                            for inherited in row.iter().skip(1) {
                                tick(&mut remaining)?;
                                if inherited == candidate {
                                    consistent = false;
                                    break;
                                }
                            }
                            if !consistent {
                                break;
                            }
                        }
                        if consistent {
                            selected = Some(candidate.clone());
                            break 'selection;
                        }
                    }
                }
                let selected = selected.ok_or(RecordError::InvalidTelescope)?;
                if order.len() >= budget.max_binders {
                    return Err(RecordError::ResourceLimit);
                }
                order.push(selected.clone());
                for row in &mut rows {
                    for _ in row.iter() {
                        tick(&mut remaining)?;
                    }
                    row.retain(|item| item != &selected);
                }
                rows.retain(|row| !row.is_empty());
            }
            visiting.remove(&name);
            orders.insert(name, order);
        }
        orders.remove(root).ok_or(RecordError::InvalidTelescope)
    }

    pub fn read(env: &Environment) -> Result<Self, RecordError> {
        let journals = [&extension_name(), &super::inheritance::extension_name()];
        if let Some((view, _)) = VISIBLE.with_borrow_mut(|memo| memo.get(env, &journals)) {
            return Ok(view);
        }
        let all = AllRows::read(env)?.registry;
        let earlier = VISIBLE.with_borrow(|memo| memo.prefix(env, journals));
        let ((before, old), mut hidden) = earlier
            .map(|earlier| (earlier.table, earlier.hidden))
            .unwrap_or_default();
        let mut visible = |name: &Name| {
            let visible = env.contains(name);
            if !visible {
                Arc::make_mut(&mut hidden).insert(name.clone());
            }
            visible
        };
        let entries = all
            .entries
            .projected(&old.entries, &before.entries, |name, row| {
                visible(name).then(|| Arc::clone(row))
            });
        let generated_defaults = all.generated_defaults.projected(
            &old.generated_defaults,
            &before.generated_defaults,
            |name, helpers| {
                let mut helpers = helpers.clone();
                helpers.retain(|helper| visible(helper));
                (visible(name) && !helpers.is_empty()).then_some(helpers)
            },
        );
        let view = Self {
            entries,
            generated_defaults,
        };
        VISIBLE.with_borrow_mut(|memo| memo.set(env, hidden, (view.clone(), all)));
        Ok(view)
    }

    /// Every row, whether or not its structure is visible. Rows are validated where they were
    /// activated, so no later declaration changes them.
    pub(super) fn read_all(env: &Environment) -> Result<Self, RecordError> {
        AllRows::read(env).map(|all| all.registry)
    }
}

impl AllRows {
    fn read(env: &Environment) -> Result<Self, RecordError> {
        let journals = [&extension_name(), &super::inheritance::extension_name()];
        if let Some(all) = ALL.with_borrow_mut(|memo| memo.get(env, &journals)) {
            return Ok(all);
        }
        let earlier = ALL.with_borrow(|memo| memo.prefix(env, journals));
        let (rows, earlier) = earlier.map_or_else(
            || (0, Self::default()),
            |earlier| (earlier.rows[0], earlier.table),
        );
        let all = Self::read_after(env, earlier, rows, MAX_NODES)?;
        ALL.with_borrow_mut(|memo| memo.set(env, Arc::default(), all.clone()));
        Ok(all)
    }

    /// `earlier`, which holds the first `rows` rows of `env`, with the rest of them.
    fn read_after(
        env: &Environment,
        earlier: Self,
        rows: usize,
        row_node_budget: usize,
    ) -> Result<Self, RecordError> {
        let Some(extension) = env.extension(&extension_name()) else {
            return Ok(Self::default());
        };
        if extension.descriptor != descriptor() {
            return Err(RecordError::InvalidTelescope);
        }
        if extension.len() > MAX_ROWS || extension.payload_bytes() > MAX_BYTES as u128 {
            return Err(RecordError::ResourceLimit);
        }
        decode_ahead(env, rows);
        let native = RecordParents::read_all(env)?;
        let ImportedStructures {
            mut entries,
            mut generated_defaults,
        } = earlier.registry.clone();
        let mut cells_left = earlier.cells_left;
        let mut added = BTreeSet::new();
        for (payload, validation) in env
            .metadata_validation_entries(&extension_name())
            .skip(rows)
        {
            if payload.payload.len() > MAX_PAYLOAD {
                return Err(RecordError::ResourceLimit);
            }
            let mut bytes: &[u8] = payload.payload.as_ref();
            let (row, defaults) = decode(&mut bytes, &mut cells_left)?;
            // Mirror `Activation::register`: each structure gets its own node
            // validation budget while `MAX_ROWS`, `MAX_BYTES`, `MAX_PAYLOAD`,
            // `MAX_CELLS`, and `acyclic` still bound the whole journal.
            let mut row_remaining = row_node_budget;
            let parents = validate(validation, &row, &defaults, &mut row_remaining)?;
            if native.parents(&row.name) != parents.as_slice() {
                return Err(RecordError::InvalidTelescope);
            }
            if !defaults.is_empty() {
                generated_defaults.insert(row.name.clone(), defaults);
            }
            added.insert(row.name.clone());
            if entries.insert(row.name.clone(), Arc::new(row)).is_some() {
                return Err(RecordError::DuplicateField);
            }
        }
        // The rows of `earlier` were checked against the parents recorded then.
        if native
            .changes(&earlier.native)
            .any(|name| entries.contains_key(name) && !added.contains(name))
        {
            return Self::read_after(env, Self::default(), 0, row_node_budget);
        }
        // A cycle needs a new row: the rows of `earlier` have none among themselves.
        let mut acyclic_remaining = MAX_NODES;
        let registry = ImportedStructures {
            entries,
            generated_defaults,
        };
        acyclic(|name| registry.get(name), &added, &mut acyclic_remaining)?;
        Ok(Self {
            registry,
            native,
            cells_left,
        })
    }
}

/// Retain the checked command's generated defaults across local and persisted
/// replay. Header quotations share their transparency but are executable data.
pub fn register_source(
    env: &Environment,
    record: &crate::source::SourceRecord,
) -> Result<Environment, RecordError> {
    let quotations: BTreeSet<_> = record.header_quotations.iter().collect();
    let helpers: Vec<_> = record
        .default_helpers
        .iter()
        .filter(|name| !quotations.contains(name))
        .cloned()
        .collect();
    Activation::read(env)?
        .register_rows(env, std::slice::from_ref(&record.structure), &helpers)
        .map(|(_, env)| env)
}

/// Register an entire module only after all decoded metadata agrees with its
/// checked declarations. The source importer separately checks module ownership.
/// Existing equal entries are idempotent; conflicting identities are refused.
pub fn register(env: &Environment, rows: &[StructureEntry]) -> Result<Environment, RecordError> {
    if rows.is_empty() {
        return Ok(env.clone());
    }
    Activation::read(env)?
        .register(env, rows)
        .map(|(_, env)| env)
}

/// This private state is kept only by ImportActivation, whose other methods
/// cannot add constants or change either record journal. It avoids re-reading
/// every preceding module's interfaces on every later module registration.
#[derive(Debug)]
pub(crate) struct Activation {
    registry: ImportedStructures,
    native: super::inheritance::Registration,
    cells_left: usize,
    bytes_left: usize,
}

impl Activation {
    pub(crate) fn read(env: &Environment) -> Result<Self, RecordError> {
        let AllRows {
            registry,
            cells_left,
            ..
        } = AllRows::read(env)?;
        let native = super::inheritance::Registration::read(env)?;
        let bytes = env
            .extension(&extension_name())
            .map_or(0, |extension| extension.payload_bytes());
        let bytes_left = usize::try_from(bytes)
            .ok()
            .and_then(|bytes| MAX_BYTES.checked_sub(bytes))
            .ok_or(RecordError::ResourceLimit)?;
        Ok(Self {
            registry,
            native,
            cells_left,
            bytes_left,
        })
    }

    pub(crate) fn register(
        self,
        env: &Environment,
        rows: &[StructureEntry],
    ) -> Result<(Self, Environment), RecordError> {
        self.register_rows(env, rows, &[])
    }

    fn register_rows(
        mut self,
        env: &Environment,
        rows: &[StructureEntry],
        defaults: &[Name],
    ) -> Result<(Self, Environment), RecordError> {
        if !defaults.is_empty() && rows.len() != 1 {
            return Err(RecordError::InvalidTelescope);
        }
        if rows.is_empty() {
            return Ok((self, env.clone()));
        }
        let mut remaining = MAX_NODES;
        let mut seen = BTreeSet::new();
        let mut payloads = Vec::new();
        let mut parents = Vec::new();
        for row in rows {
            tick(&mut remaining)?;
            if !seen.insert(row.name.clone()) {
                return Err(RecordError::DuplicateField);
            }
            if let Some(existing) = self.registry.entries.get(&row.name) {
                if **existing != *row
                    || (!defaults.is_empty()
                        && defaults != self.registry.generated_defaults(&row.name))
                {
                    return Err(RecordError::InvalidTelescope);
                }
                continue;
            }
            if self.registry.entries.len() >= MAX_ROWS {
                return Err(RecordError::ResourceLimit);
            }
            self.cells_left = self
                .cells_left
                .checked_sub(row.fields.len().saturating_add(row.parents.len()))
                .and_then(|n| n.checked_sub(defaults.len()))
                .ok_or(RecordError::ResourceLimit)?;
            let expected_parents = validate(env, row, defaults, &mut remaining)?;
            if self
                .native
                .parents(&row.name)
                .iter()
                .any(|existing| !expected_parents.contains(existing))
            {
                return Err(RecordError::InvalidTelescope);
            }
            parents.extend(expected_parents);
            let payload = encode(row, defaults)?;
            self.bytes_left = self
                .bytes_left
                .checked_sub(payload.len())
                .ok_or(RecordError::ResourceLimit)?;
            payloads.push(payload);
            if !defaults.is_empty() {
                self.registry
                    .generated_defaults
                    .insert(row.name.clone(), defaults.to_vec());
            }
            self.registry
                .entries
                .insert(row.name.clone(), Arc::new(row.clone()));
        }
        // A new edge can reach an earlier record. Only that new edge's reachable
        // graph needs walking; the retained predecessor was already acyclic.
        acyclic(
            |name| self.registry.get(name),
            rows.iter().map(|row| &row.name),
            &mut remaining,
        )?;
        let mut additions = Vec::new();
        for parent in parents {
            tick(&mut remaining)?;
            if let Some(existing) =
                self.native.parents(&parent.record).iter().find(|existing| {
                    existing.field == parent.field || existing.parent == parent.parent
                })
            {
                if existing != &parent {
                    return Err(RecordError::InvalidTelescope);
                }
            } else {
                additions.push(parent);
            }
        }
        let (native, mut out) = self.native.append(env, &additions)?;
        self.native = native;
        if !payloads.is_empty() && out.extension(&extension_name()).is_none() {
            out = out
                .register_extension(descriptor())
                .map_err(|_| RecordError::InvalidTelescope)?;
        }
        for payload in payloads {
            out = out
                .push_extension_entry(&extension_name(), payload)
                .map_err(|_| RecordError::InvalidTelescope)?;
        }
        Ok((self, out))
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod readback_budget_tests {
    use super::*;

    #[test]
    fn read_all_gives_each_row_its_own_node_budget_while_preserving_per_row_limit() {
        let env = tests::base();
        let env = tests::record(
            &env,
            "BudgetS1",
            vec![],
            vec![tests::local("val", tests::c("Nat"), BinderInfo::Default)],
        );
        let env = tests::record(
            &env,
            "BudgetS2",
            vec![],
            vec![tests::local("val", tests::c("Nat"), BinderInfo::Default)],
        );
        let row = |name: &str| StructureEntry {
            name: tests::n(name),
            fields: vec![StructureField {
                name: tests::n("val"),
                projection: tests::n(&format!("{name}.val")),
                subobject: None,
                binder_info: BinderInfo::Default,
            }],
            parents: vec![],
        };
        let first = row("BudgetS1");
        let second = row("BudgetS2");
        let env = register(&env, &[first.clone(), second]).expect("register two records");

        let mut single_cost = MAX_NODES;
        validate(&env, &first, &[], &mut single_cost).expect("validate single");
        let per_row_ticks = MAX_NODES - single_cost;
        assert!(per_row_ticks > 1);

        // Tighter than one row's cost still fails closed with ResourceLimit.
        let read = |budget| {
            AllRows::read_after(&env, AllRows::default(), 0, budget).map(|all| all.registry)
        };
        assert_eq!(read(per_row_ticks - 1), Err(RecordError::ResourceLimit));
        // Exactly one row's cost succeeds across both rows (2 * per_row_ticks total).
        let read = read(per_row_ticks).expect("per-row budget should cover two identical rows");
        assert_eq!(read.entries.len(), 2);
    }
}
