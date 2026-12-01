//! Checked physical `meta` annotations retained across source import projection.
//!
//! These are restrictions on runtime compilation, never declaration authority.
//! The importer validates every tag against its exact owning checked module,
//! including private declarations whose tags the pin exports uniformly. The
//! append-only receipt is replayed with that module's other native metadata.
//! Compiled declMeta closure is deliberately excluded: it also contains ordinary
//! runtime dependencies made available to the interpreter.
use crate::{EngineExecutionError, Environment};
use fln_core::name::{LeafView, Name};
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
};
use std::collections::BTreeSet;

const MAGIC: &[u8] = b"FLNIMPORTEDMETA\x01";
const MAX_ROWS: usize = 1 << 20;
const MAX_BYTES: usize = 64 * 1024 * 1024;
const MAX_ROW_BYTES: usize = 65_536;
const MAX_NAME_DEPTH: usize = 128;

pub(super) fn journal_name() -> Name {
    Name::from_components(["FrankenLean", "importedMeta", "v1"])
}

fn descriptor() -> ExtensionDescriptor {
    ExtensionDescriptor {
        name: journal_name(),
        merge: MergeSemantics::AppendOrdered,
        checkpoint: CheckpointSemantics::FullJournal,
        provenance: PayloadProvenance::Understood,
    }
}

pub(super) fn supports(observed: &ExtensionDescriptor) -> bool {
    *observed == descriptor()
}

fn malformed() -> EngineExecutionError {
    EngineExecutionError::NotImplemented {
        feature: "malformed checked imported meta annotations",
    }
}

fn limit(resource: &'static str, limit: usize) -> EngineExecutionError {
    EngineExecutionError::SourceScopeLimit { resource, limit }
}

struct Meter {
    work: usize,
    bytes: usize,
    max_work: usize,
    max_bytes: usize,
}

impl Meter {
    fn new(max_work: usize, max_bytes: usize) -> Self {
        Self {
            work: 0,
            bytes: 0,
            max_work,
            max_bytes: max_bytes.min(MAX_BYTES),
        }
    }

    fn work(&mut self, amount: usize) -> Result<(), EngineExecutionError> {
        self.work = self
            .work
            .checked_add(amount)
            .filter(|work| *work <= self.max_work)
            .ok_or_else(|| limit("imported meta annotation work", self.max_work))?;
        Ok(())
    }

    fn bytes(&mut self, amount: usize) -> Result<(), EngineExecutionError> {
        self.bytes = self
            .bytes
            .checked_add(amount)
            .filter(|bytes| *bytes <= self.max_bytes)
            .ok_or_else(|| limit("imported meta annotation bytes", self.max_bytes))?;
        Ok(())
    }

    fn write(&mut self, out: &mut Vec<u8>, bytes: &[u8]) -> Result<(), EngineExecutionError> {
        if out.len().saturating_add(bytes.len()) > MAX_ROW_BYTES {
            return Err(limit("imported meta annotation row bytes", MAX_ROW_BYTES));
        }
        self.bytes(bytes.len())?;
        out.try_reserve(bytes.len())
            .map_err(|_| limit("imported meta annotation allocation", self.max_bytes))?;
        out.extend_from_slice(bytes);
        Ok(())
    }

    fn name(&mut self, out: &mut Vec<u8>, name: &Name) -> Result<(), EngineExecutionError> {
        if name.is_anonymous() {
            return Err(malformed());
        }
        let mut components = Vec::new();
        let mut current = name.clone();
        while !current.is_anonymous() {
            self.work(1)?;
            if components.len() >= MAX_NAME_DEPTH {
                return Err(limit("imported meta annotation name depth", MAX_NAME_DEPTH));
            }
            if current.component_overflowed() {
                return Err(malformed());
            }
            components.push(current.clone());
            current = current.parent();
        }
        self.write(out, &(components.len() as u32).to_le_bytes())?;
        for component in components.into_iter().rev() {
            match component.leaf_view() {
                LeafView::Str(text) => {
                    self.work(text.len())?;
                    self.write(out, &[0])?;
                    self.write(out, &(text.len() as u64).to_le_bytes())?;
                    self.write(out, text.as_bytes())?;
                }
                LeafView::Num(value) => {
                    self.write(out, &[1])?;
                    self.write(out, &value.to_le_bytes())?;
                }
                LeafView::Anonymous => return Err(malformed()),
            }
        }
        Ok(())
    }
}

struct Reader<'a> {
    bytes: &'a [u8],
}

impl<'a> Reader<'a> {
    fn take(&mut self, count: usize) -> Result<&'a [u8], EngineExecutionError> {
        let (value, rest) = self.bytes.split_at_checked(count).ok_or_else(malformed)?;
        self.bytes = rest;
        Ok(value)
    }

    fn name(&mut self, meter: &mut Meter) -> Result<Name, EngineExecutionError> {
        let count = u32::from_le_bytes(self.take(4)?.try_into().map_err(|_| malformed())?) as usize;
        if count == 0 {
            return Err(malformed());
        }
        if count > MAX_NAME_DEPTH {
            return Err(limit("imported meta annotation name depth", MAX_NAME_DEPTH));
        }
        let mut name = Name::anonymous();
        for _ in 0..count {
            meter.work(1)?;
            name = match self.take(1)?[0] {
                0 => {
                    let length =
                        u64::from_le_bytes(self.take(8)?.try_into().map_err(|_| malformed())?);
                    let length = usize::try_from(length).map_err(|_| malformed())?;
                    let text = std::str::from_utf8(self.take(length)?).map_err(|_| malformed())?;
                    meter.work(text.len())?;
                    Name::str(name, text)
                }
                1 => Name::num(
                    name,
                    u64::from_le_bytes(self.take(8)?.try_into().map_err(|_| malformed())?),
                ),
                _ => return Err(malformed()),
            };
        }
        Ok(name)
    }
}

pub(super) struct Registered {
    pub environment: Environment,
    pub work: usize,
    pub bytes: usize,
}

pub(super) struct Read {
    pub names: BTreeSet<Name>,
    pub work: usize,
    pub bytes: usize,
}

/// Called only after the importer has checked each name's precise module owner.
/// Existing receipts are validated once by read_metered after the whole batch.
pub(super) fn register_imported(
    environment: &Environment,
    owner: &Name,
    declarations: &[Name],
    max_work: usize,
    max_bytes: usize,
) -> Result<Registered, EngineExecutionError> {
    let mut meter = Meter::new(max_work, max_bytes);
    meter.work(declarations.len())?;
    let mut next = environment.clone();
    if let Some(state) = next.extension(&journal_name()) {
        if !supports(&state.descriptor) {
            return Err(malformed());
        }
        if state.len().saturating_add(declarations.len()) > MAX_ROWS {
            return Err(limit("imported meta annotation entries", MAX_ROWS));
        }
    } else if declarations.len() > MAX_ROWS {
        return Err(limit("imported meta annotation entries", MAX_ROWS));
    } else if !declarations.is_empty() {
        next = next
            .register_extension(descriptor())
            .map_err(|_| malformed())?;
    }
    for declaration in declarations {
        if !next.contains(declaration) {
            return Err(malformed());
        }
        let mut payload = Vec::new();
        meter.write(&mut payload, MAGIC)?;
        meter.name(&mut payload, owner)?;
        meter.name(&mut payload, declaration)?;
        next = next
            .push_extension_entry(&journal_name(), payload)
            .map_err(|_| malformed())?;
    }
    Ok(Registered {
        environment: next,
        work: meter.work,
        bytes: meter.bytes,
    })
}

/// Read restrictions from exact retained metadata-validation contexts. Hidden
/// marked declarations remain in this set: a public runtime function's checked
/// implementation can reference them even though logical source lookup cannot.
pub(super) fn read_metered(
    environment: &Environment,
    max_work: usize,
    max_bytes: usize,
) -> Result<Read, EngineExecutionError> {
    let mut meter = Meter::new(max_work, max_bytes);
    meter.work(1)?;
    let mut names = BTreeSet::new();
    let Some(state) = environment.extension(&journal_name()) else {
        return Ok(Read {
            names,
            work: meter.work,
            bytes: meter.bytes,
        });
    };
    if !supports(&state.descriptor) {
        return Err(malformed());
    }
    if state.len() > MAX_ROWS {
        return Err(limit("imported meta annotation entries", MAX_ROWS));
    }
    meter.work(state.len())?;
    for (entry, validation) in environment.metadata_validation_entries(&journal_name()) {
        if entry.payload.len() > MAX_ROW_BYTES {
            return Err(limit("imported meta annotation row bytes", MAX_ROW_BYTES));
        }
        meter.bytes(entry.payload.len())?;
        meter.work(entry.payload.len())?;
        let mut reader = Reader {
            bytes: entry.payload.strip_prefix(MAGIC).ok_or_else(malformed)?,
        };
        let _owner = reader.name(&mut meter)?;
        let declaration = reader.name(&mut meter)?;
        if !reader.bytes.is_empty()
            || !validation.contains(&declaration)
            || !names.insert(declaration)
        {
            return Err(malformed());
        }
    }
    Ok(Read {
        names,
        work: meter.work,
        bytes: meter.bytes,
    })
}

#[cfg(test)]
mod tests;
