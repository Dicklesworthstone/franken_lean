//! Checked `meta` annotations retained across source and physical import projection.
//!
//! These are restrictions on runtime compilation, never declaration authority.
//! The importer validates every tag against its exact owning checked module,
//! including private declarations whose tags the pin exports uniformly. The
//! append-only receipt is replayed with that module's other native metadata.
//! Compiled declMeta closure is deliberately excluded: it also contains ordinary
//! runtime dependencies made available to the interpreter.
use crate::{EngineExecutionError, Environment, KVMap, Outcome};
use fln_core::expr::ExprNode;
use fln_core::name::{LeafView, Name};
use fln_elab::source::scope::SourceScope;
use fln_env::constants::{ConstantInfo, DefinitionSafety, DefinitionVal};
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
};
use fln_kernel::Declaration;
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
    pub local: Vec<Name>,
    pub work: usize,
    pub bytes: usize,
}

/// Called only after source admission or the importer has checked each name's owner.
/// Existing receipts are validated once by read_metered after the whole batch.
pub(super) fn register_checked(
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
    read_with_local(environment, None, max_work, max_bytes)
}

/// A module may export only its own newly checked tags. An inherited tag
/// still restricts runtime compilation, even for a hidden imported declaration.
pub(super) fn read_with_local(
    environment: &Environment,
    source: Option<(&Name, &Environment)>,
    max_work: usize,
    max_bytes: usize,
) -> Result<Read, EngineExecutionError> {
    let mut meter = Meter::new(max_work, max_bytes);
    meter.work(1)?;
    let mut names = BTreeSet::new();
    let mut local = Vec::new();
    let inherited = source
        .and_then(|(_, base)| base.extension(&journal_name()))
        .map_or(0, |state| state.len());
    let Some(state) = environment.extension(&journal_name()) else {
        return Ok(Read {
            names,
            local,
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
    for (index, (entry, validation)) in environment
        .metadata_validation_entries(&journal_name())
        .enumerate()
    {
        if entry.payload.len() > MAX_ROW_BYTES {
            return Err(limit("imported meta annotation row bytes", MAX_ROW_BYTES));
        }
        meter.bytes(entry.payload.len())?;
        meter.work(entry.payload.len())?;
        let mut reader = Reader {
            bytes: entry.payload.strip_prefix(MAGIC).ok_or_else(malformed)?,
        };
        let owner = reader.name(&mut meter)?;
        let declaration = reader.name(&mut meter)?;
        if let Some((module, base)) = source
            && index >= inherited
        {
            if owner != *module || base.contains(&declaration) {
                return Err(malformed());
            }
            local.push(declaration.clone());
        }
        if !reader.bytes.is_empty()
            || !validation.contains(&declaration)
            || !names.insert(declaration)
        {
            return Err(malformed());
        }
    }
    Ok(Read {
        names,
        local,
        work: meter.work,
        bytes: meter.bytes,
    })
}

/// What the pin marks when a `meta` command declares `declarations`: every definition, type and
/// constructor the source names, their `where` helpers and derived instances (`markMeta` in the
/// vendored `src/Lean/Elab/{MutualDef,Inductive,Structure,Binders}.lean` and `Deriving/`) and a
/// type's constructor index (`src/Lean/Meta/Constructions/CtorIdx.lean`). Theorems have no code.
/// The eliminators, projections and other auxiliaries it generates stay unmarked: the compiler
/// replaces them wherever they are used, so they belong to the phase of their user.
fn declared<'a>(
    declarations: impl Iterator<Item = &'a Declaration> + Clone,
    environment: &Environment,
    deriving: bool,
) -> Vec<Name> {
    let types: BTreeSet<&Name> = declarations
        .clone()
        .flat_map(|declaration| match declaration {
            Declaration::Inductive(block) => block.types.as_slice(),
            _ => &[],
        })
        .map(|type_| &type_.base.name)
        .collect();
    let generated = |name: &Name| {
        let LeafView::Str(leaf) = name.leaf_view() else {
            return true;
        };
        let parent = name.parent();
        if leaf == "_autoParam"
            || leaf == "ctorIdx" && types.contains(&parent)
            || leaf == "_impl"
                && parent.leaf_view() == LeafView::Str("ctorIdx")
                && types.contains(&parent.parent())
        {
            return false;
        }
        if leaf.starts_with('_') || fln_elab::source::matcher::journal::matcher_shaped(name) {
            return true;
        }
        // `ofNat`, which `deriving DecidableEq` adds to an enumeration declared earlier.
        if deriving && matches!(environment.find(&parent), Some(ConstantInfo::Induct(_))) {
            return true;
        }
        let mut owner = parent;
        while !owner.is_anonymous() {
            if types.contains(&owner) {
                return true;
            }
            owner = owner.parent();
        }
        false
    };
    let mut names = Vec::new();
    for declaration in declarations {
        match declaration {
            Declaration::Inductive(block) => {
                names.extend(block.types.iter().map(|type_| type_.base.name.clone()));
                names.extend(block.ctors.iter().map(|ctor| ctor.base.name.clone()));
            }
            Declaration::Defn(value) if !generated(&value.base.name) => {
                names.push(value.base.name.clone());
            }
            Declaration::Opaque(value) if !generated(&value.base.name) => {
                names.push(value.base.name.clone());
            }
            Declaration::Mutual(values) => names.extend(
                values
                    .iter()
                    .map(|value| &value.base.name)
                    .filter(|name| !generated(name))
                    .cloned(),
            ),
            _ => {}
        }
    }
    names
}

/// Record the phase of a checked `meta` command in every world that holds it, before anything
/// is compiled. `deriving` is whether the command is a standalone `deriving instance`.
pub(crate) fn record_command(
    public: Option<&mut super::visibility::PublicWorld<'_>>,
    engine: &mut crate::Engine,
    admission: &mut crate::DeclarationBatchAdmission,
    deriving: bool,
    scope: &SourceScope,
    options: &KVMap,
) -> Result<Outcome<()>, EngineExecutionError> {
    if !scope.meta_declarations || scope.private_module.is_none() {
        return Ok(Outcome::Complete(()));
    }
    let environment = engine.environment();
    let mut names = declared(
        admission.admissions.iter().map(|row| &row.declaration),
        environment,
        deriving,
    );
    // An example is checked and discarded.
    names.retain(|name| environment.contains(name));
    if names.is_empty() {
        return Ok(Outcome::Complete(()));
    }
    let Some(public) = public else {
        return Err(EngineExecutionError::NotImplemented {
            feature: "a meta declaration in a module file checked without its public world",
        });
    };
    let private = admission
        .engine
        .environment()
        .has_same_snapshot(engine.environment());
    match public.record_meta(engine, &names, scope, options)? {
        Outcome::Complete(next) => *engine = next,
        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
    }
    admission.engine = if private {
        engine.clone()
    } else {
        public.engine().clone()
    };
    admission.result_logical_root = admission.engine.deferred_root(options);
    Ok(Outcome::Complete(()))
}

/// Whether a standalone `deriving instance` for `targets` declares `meta` instances outside a
/// `meta section`: exactly when every target is `meta` (`src/Lean/Elab/Deriving/Basic.lean:329`).
pub(crate) fn derives_meta(
    environment: &Environment,
    targets: &[fln_elab::source::deriving::DerivingTarget],
    limits: crate::IngressLimits,
) -> Result<bool, EngineExecutionError> {
    if targets.is_empty() || !super::has_meta_annotations(environment) {
        return Ok(false);
    }
    let marked = read_metered(environment, limits.max_nodes, limits.max_literal_bytes)?.names;
    Ok(targets.iter().all(|target| marked.contains(&target.name)))
}

pub(super) fn marker_constructor(env: &Environment, value: &DefinitionVal) -> Option<Name> {
    let ExprNode::Const { name, levels } = value.base.type_.node() else {
        return None;
    };
    let ExprNode::Const {
        name: ctor,
        levels: params,
    } = value.value.node()
    else {
        return None;
    };
    (value.base.level_params.is_empty()
        && value.safety == DefinitionSafety::Safe
        && value.all.as_slice() == std::slice::from_ref(&value.base.name)
        && levels.is_empty()
        && params.is_empty()
        && super::grammar::is_marker_type(env, name, ctor))
    .then(|| ctor.clone())
}

/// The single-constructor index is generated only when Nat and casesOn
/// are available. It is a macro-inline helper, with no standalone IR entry.
pub(super) fn is_marker_index(value: &DefinitionVal, family: &Name) -> bool {
    use fln_core::expr::{BinderInfo, Expr, Literal, NatLit};
    let input = Expr::const_(family.clone(), vec![]);
    let x = Name::from_components(["x"]);
    value.base.name == Name::str(family.clone(), "ctorIdx")
        && value.base.level_params.is_empty()
        && value.safety == DefinitionSafety::Safe
        && value.base.type_
            == Expr::forall_e(
                x.clone(),
                input.clone(),
                Expr::const_(Name::from_components(["Nat"]), vec![]),
                BinderInfo::Default,
            )
        && value.value
            == Expr::lam(
                x,
                input,
                Expr::lit(Literal::Nat(NatLit::from_u64(0))),
                BinderInfo::Default,
            )
}

pub(super) fn is_unexpander_def(value: &DefinitionVal) -> bool {
    value.safety == DefinitionSafety::Safe
        && value.base.level_params.is_empty()
        && value.all.as_slice() == std::slice::from_ref(&value.base.name)
        && value.base.type_
            == fln_core::expr::Expr::const_(
                Name::from_components(["Lean", "PrettyPrinter", "Unexpander"]),
                Vec::new(),
            )
}

#[cfg(test)]
mod tests;
