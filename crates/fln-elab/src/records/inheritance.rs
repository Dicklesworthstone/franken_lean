//! Native parent-subobject metadata, bound to already admitted constructor fields.
//!
//! This journal changes name resolution, never kernel authority. No parent row
//! can create a declaration or turn an ordinary function into a projection.
use super::{RecordBudget, RecordError};
use crate::instances::{InstanceRegistryError, read_name, write_name};
use crate::journal_memo::JournalMemo;
use crate::ordered::OrdMap;
use fln_core::expr::{Expr, ExprNode};
use fln_core::name::Name;
use fln_env::constants::ConstantInfo;
use fln_env::environment::Environment;
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

const MAGIC: &[u8] = b"FLNRPAR\x01";
const MAX_ROWS: usize = 16_384;
const MAX_BYTES: usize = 16 * 1024 * 1024;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordParent {
    pub record: Name,
    pub field: u32,
    pub parent: Name,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RecordParents {
    rows: OrdMap<Name, Vec<RecordParent>>,
}

thread_local! {
    /// The parents of visible structures, with the rows they are a view of.
    static VISIBLE: RefCell<JournalMemo<(RecordParents, RecordParents)>> =
        const { RefCell::new(JournalMemo::new()) };
    /// Every row, and what validating them left of the budget.
    static ALL: RefCell<JournalMemo<(RecordParents, usize)>> =
        const { RefCell::new(JournalMemo::new()) };
}

pub(super) fn hand_over() -> crate::warm::Installer {
    let visible = VISIBLE.with_borrow(Clone::clone);
    let all = ALL.with_borrow(Clone::clone);
    Box::new(move || {
        VISIBLE.set(visible.clone());
        ALL.set(all.clone());
    })
}

/// An inherited field is a chain of real constructor projections. Paths contain
/// the declaring structure and field index at each step, in receiver-first order.
#[derive(Debug, Clone)]
pub struct FieldPath {
    pub name: Name,
    pub path: Vec<(Name, u32)>,
}

pub(super) fn extension_name() -> Name {
    Name::from_components(["FrankenLean", "sourceRecordParents", "v1"])
}
pub(super) fn descriptor() -> ExtensionDescriptor {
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

/// Field names and raw dependent domains; domains are still scoped over the
/// constructor telescope. Callers must instantiate before using them as terms.
pub fn direct_fields(
    env: &Environment,
    name: &Name,
    remaining: &mut usize,
) -> Result<Vec<(Name, Expr)>, RecordError> {
    tick(remaining)?;
    let Some(ConstantInfo::Induct(family)) = env.find(name) else {
        return Err(RecordError::InvalidTelescope);
    };
    if family.is_rec || family.is_unsafe || family.num_indices != 0 || family.ctors.len() != 1 {
        return Err(RecordError::InvalidTelescope);
    }
    let Some(ConstantInfo::Ctor(ctor)) = env.find(&family.ctors[0]) else {
        return Err(RecordError::InvalidTelescope);
    };
    if ctor.is_unsafe || ctor.induct != *name || ctor.num_params != family.num_params {
        return Err(RecordError::InvalidTelescope);
    }
    let mut cursor = &ctor.base.type_;
    let mut fields = Vec::new();
    let count = ctor
        .num_params
        .checked_add(ctor.num_fields)
        .ok_or(RecordError::ResourceLimit)?;
    for index in 0..count {
        tick(remaining)?;
        let ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            ..
        } = cursor.node()
        else {
            return Err(RecordError::InvalidTelescope);
        };
        if index >= ctor.num_params {
            fields.push((binder_name.clone(), binder_type.clone()));
        }
        cursor = body;
    }
    Ok(fields)
}

pub(super) fn validate(
    env: &Environment,
    row: &RecordParent,
    remaining: &mut usize,
) -> Result<(), RecordError> {
    if row.record == row.parent {
        return Err(RecordError::InvalidTelescope);
    }
    let fields = direct_fields(env, &row.record, remaining)?;
    let (_, mut domain) = fields
        .get(row.field as usize)
        .cloned()
        .ok_or(RecordError::InvalidTelescope)?;
    loop {
        tick(remaining)?;
        match domain.node() {
            ExprNode::App { f, .. } => domain = f.clone(),
            ExprNode::Const { name, .. } if name == &row.parent => break,
            _ => return Err(RecordError::InvalidTelescope),
        }
    }
    direct_fields(env, &row.parent, remaining)?;
    Ok(())
}

pub(super) fn decode(payload: &[u8]) -> Result<RecordParent, RecordError> {
    let mut input = payload
        .strip_prefix(MAGIC)
        .ok_or(RecordError::InvalidTelescope)?;
    let record = read_name(&mut input).map_err(codec_error)?;
    let bytes = input.get(..4).ok_or(RecordError::InvalidTelescope)?;
    let field = u32::from_le_bytes(
        bytes
            .try_into()
            .map_err(|_| RecordError::InvalidTelescope)?,
    );
    input = &input[4..];
    let parent = read_name(&mut input).map_err(codec_error)?;
    if !input.is_empty() {
        return Err(RecordError::InvalidTelescope);
    }
    Ok(RecordParent {
        record,
        field,
        parent,
    })
}

impl RecordParents {
    pub fn parents(&self, record: &Name) -> &[RecordParent] {
        self.rows.get(record).map_or(&[], Vec::as_slice)
    }

    /// Enumerate physical and inherited field names without recursion or name
    /// guessing. The supported disjoint-parent profile rejects ambiguous labels
    /// instead of silently choosing a branch of an unimplemented diamond layout.
    pub fn fields(
        &self,
        env: &Environment,
        record: &Name,
        budget: RecordBudget,
    ) -> Result<Vec<FieldPath>, RecordError> {
        let mut remaining = budget.max_nodes;
        let mut pending = vec![(record.clone(), Vec::new(), Vec::<Name>::new())];
        let mut output = Vec::new();
        let mut labels = HashSet::new();
        let mut subobject_labels = HashMap::<Name, Name>::new();
        let mut visited_parents = HashSet::<Name>::new();
        while let Some((name, path, mut ancestors)) = pending.pop() {
            tick(&mut remaining)?;
            if ancestors.contains(&name) {
                return Err(RecordError::InvalidTelescope);
            }
            if ancestors.len() >= budget.max_binders {
                return Err(RecordError::ResourceLimit);
            }
            ancestors.push(name.clone());
            let fields = direct_fields(env, &name, &mut remaining)?;
            let name_parents = self.parents(&name);
            for (index, (label, _)) in fields.into_iter().enumerate() {
                tick(&mut remaining)?;
                if output.len() >= budget.max_binders {
                    return Err(RecordError::ResourceLimit);
                }
                let parent_target = name_parents
                    .iter()
                    .find(|p| p.field as usize == index)
                    .map(|p| &p.parent);
                if !labels.insert(label.clone()) {
                    // Diamond-shared parent subobjects (e.g., `Std.LawfulIdentity` reaching
                    // `Std.LeftIdentity` via both `toIdentity` and `toLawfulLeftIdentity`)
                    // repeat the same subobject label targeting the exact same parent structure.
                    if parent_target.is_some() && subobject_labels.get(&label) == parent_target {
                        continue;
                    }
                    return Err(RecordError::DuplicateField);
                }
                if let Some(target) = parent_target {
                    subobject_labels.insert(label.clone(), target.clone());
                }
                let mut field_path = path.clone();
                field_path.push((name.clone(), index as u32));
                output.push(FieldPath {
                    name: label,
                    path: field_path,
                });
            }
            for parent in name_parents.iter().rev() {
                tick(&mut remaining)?;
                if !visited_parents.insert(parent.parent.clone()) {
                    continue;
                }
                let mut parent_path = path.clone();
                parent_path.push((name.clone(), parent.field));
                pending.push((parent.parent.clone(), parent_path, ancestors.clone()));
            }
        }
        Ok(output)
    }

    pub fn read(env: &Environment) -> Result<Self, RecordError> {
        let journal = extension_name();
        if let Some((view, _)) = VISIBLE.with_borrow_mut(|memo| memo.get(env, &[&journal])) {
            return Ok(view);
        }
        let all = Self::read_all(env)?;
        let earlier = VISIBLE.with_borrow(|memo| memo.prefix(env, [&journal]));
        let ((before, old), mut hidden) = earlier
            .map(|earlier| (earlier.table, earlier.hidden))
            .unwrap_or_default();
        let rows = all.rows.projected(&old.rows, &before.rows, |name, rows| {
            let visible = env.contains(name);
            if !visible {
                Arc::make_mut(&mut hidden).insert(name.clone());
            }
            visible.then(|| rows.clone())
        });
        let view = Self { rows };
        VISIBLE.with_borrow_mut(|memo| memo.set(env, hidden, (view.clone(), all)));
        Ok(view)
    }

    /// The structures whose parents are not those of `earlier`.
    pub(super) fn changes<'a>(&'a self, earlier: &'a Self) -> impl Iterator<Item = &'a Name> {
        self.rows.changes(&earlier.rows).map(|(name, ..)| name)
    }

    /// Retain inaccessible imported rows while cross-validating the exact
    /// structure journals. They are not offered by the public traversal view.
    pub(super) fn read_all(env: &Environment) -> Result<Self, RecordError> {
        let journal = extension_name();
        let Some(extension) = env.extension(&journal) else {
            return Ok(Self::default());
        };
        if let Some((registry, _)) = ALL.with_borrow_mut(|memo| memo.get(env, &[&journal])) {
            return Ok(registry);
        }
        if extension.descriptor != descriptor() {
            return Err(RecordError::InvalidTelescope);
        }
        if extension.len() > MAX_ROWS {
            return Err(RecordError::ResourceLimit);
        }
        if extension.payload_bytes() > MAX_BYTES as u128 {
            return Err(RecordError::ResourceLimit);
        }
        let ([start], (mut registry, mut remaining)) = ALL
            .with_borrow(|memo| memo.prefix(env, [&journal]))
            .map_or_else(
                || ([0], (Self::default(), RecordBudget::default().max_nodes)),
                |earlier| (earlier.rows, earlier.table),
            );
        for (entry, validation) in env.metadata_validation_entries(&journal).skip(start) {
            let row = decode(&entry.payload)?;
            validate(validation, &row, &mut remaining)?;
            registry.insert(row)?;
        }
        ALL.with_borrow_mut(|memo| {
            memo.set(env, Arc::default(), (registry.clone(), remaining));
        });
        Ok(registry)
    }

    fn insert(&mut self, row: RecordParent) -> Result<(), RecordError> {
        let parents = self.rows.or_default(row.record.clone());
        if parents
            .iter()
            .any(|p| p.field == row.field || p.parent == row.parent)
        {
            return Err(RecordError::DuplicateField);
        }
        parents.push(row);
        parents.sort_by_key(|row| row.field);
        Ok(())
    }
}

/// Atomic metadata registration, after the complete declaration batch has passed
/// its admission policy. A failed row returns no partially registered successor.
pub fn register_parents(
    env: &Environment,
    rows: &[RecordParent],
) -> Result<Environment, RecordError> {
    if rows.is_empty() {
        return Ok(env.clone());
    }
    Registration::read(env)?
        .append(env, rows)
        .map(|(_, env)| env)
}

/// Kept only by the private imported-structure activation. The environment's
/// constants and this journal cannot change through any other activation method.
/// Every new row follows the public registration checks; the completed import
/// reads the entire journal again before publishing its successor.
#[derive(Debug)]
pub(super) struct Registration {
    registry: RecordParents,
    rows_left: usize,
    bytes_left: usize,
}

impl Registration {
    pub(super) fn read(env: &Environment) -> Result<Self, RecordError> {
        let registry = RecordParents::read_all(env)?;
        let (rows, bytes) = env
            .extension(&extension_name())
            .map_or((0, 0), |extension| {
                (extension.len(), extension.payload_bytes())
            });
        let rows_left = MAX_ROWS
            .checked_sub(rows)
            .ok_or(RecordError::ResourceLimit)?;
        let bytes_left = usize::try_from(bytes)
            .ok()
            .and_then(|bytes| MAX_BYTES.checked_sub(bytes))
            .ok_or(RecordError::ResourceLimit)?;
        Ok(Self {
            registry,
            rows_left,
            bytes_left,
        })
    }

    pub(super) fn parents(&self, record: &Name) -> &[RecordParent] {
        self.registry.parents(record)
    }

    pub(super) fn append(
        mut self,
        env: &Environment,
        rows: &[RecordParent],
    ) -> Result<(Self, Environment), RecordError> {
        if rows.is_empty() {
            return Ok((self, env.clone()));
        }
        self.rows_left = self
            .rows_left
            .checked_sub(rows.len())
            .ok_or(RecordError::ResourceLimit)?;
        let mut remaining = RecordBudget::default().max_nodes;
        let mut payloads = Vec::new();
        payloads
            .try_reserve_exact(rows.len())
            .map_err(|_| RecordError::ResourceLimit)?;
        for row in rows {
            validate(env, row, &mut remaining)?;
            self.registry.insert(row.clone())?;
            let mut payload = MAGIC.to_vec();
            write_name(&row.record, &mut payload).map_err(codec_error)?;
            payload.extend(row.field.to_le_bytes());
            write_name(&row.parent, &mut payload).map_err(codec_error)?;
            self.bytes_left = self
                .bytes_left
                .checked_sub(payload.len())
                .ok_or(RecordError::ResourceLimit)?;
            payloads.push(payload);
        }
        let mut out = if env.extension(&extension_name()).is_none() {
            env.register_extension(descriptor())
                .map_err(|_| RecordError::InvalidTelescope)?
        } else {
            env.clone()
        };
        for payload in payloads {
            out = out
                .push_extension_entry(&extension_name(), payload)
                .map_err(|_| RecordError::InvalidTelescope)?;
        }
        Ok((self, out))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn malformed_or_foreign_parent_metadata_is_not_an_empty_registry() {
        for payload in [
            Vec::new(),
            b"FLNRPAR\x02".to_vec(),
            [MAGIC, &[0, 0]].concat(),
        ] {
            let env = Environment::new()
                .register_extension(descriptor())
                .unwrap()
                .push_extension_entry(&extension_name(), payload)
                .unwrap();
            assert!(RecordParents::read(&env).is_err());
        }
        let mut foreign = descriptor();
        foreign.provenance = PayloadProvenance::Opaque;
        let env = Environment::new().register_extension(foreign).unwrap();
        assert!(RecordParents::read(&env).is_err());
    }
    #[test]
    fn absent_parent_fields_cannot_be_registered() {
        let env = Environment::new();
        let row = RecordParent {
            record: Name::from_components(["Child"]),
            field: 0,
            parent: Name::from_components(["Parent"]),
        };
        assert!(register_parents(&env, &[row]).is_err());
        assert_eq!(RecordParents::read(&env).unwrap(), RecordParents::default());
    }
}
