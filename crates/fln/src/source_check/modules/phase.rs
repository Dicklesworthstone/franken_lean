//! Checked `meta` annotations retained across source and physical import projection.
//!
//! These are restrictions on runtime compilation, never declaration authority.
//! The importer validates every tag against its exact owning checked module,
//! including private declarations whose tags the pin exports uniformly. The
//! append-only receipt is replayed with that module's other native metadata.
//! Compiled declMeta closure is deliberately excluded: it also contains ordinary
//! runtime dependencies made available to the interpreter.
use crate::source_records::ScopedCommandSyntax;
use crate::{EngineExecutionError, Environment};
use fln_core::expr::ExprNode;
use fln_core::name::{LeafView, Name};
use fln_env::constants::{DefinitionSafety, DefinitionVal};
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
};
use fln_syntax::tree::Syntax;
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

pub(super) enum Marker {
    Structure,
    Value,
    Unexpander,
}

fn has_app_unexpander_attr(attrs: &Syntax) -> bool {
    let null = Name::from_components(["null"]);
    let term_attrs = Name::from_components(["Lean", "Parser", "Term", "attributes"]);
    let attr_instance = Name::from_components(["Lean", "Parser", "Term", "attrInstance"]);
    let attr_simple = Name::from_components(["Lean", "Parser", "Attr", "simple"]);
    let Syntax::Node { kind, args, .. } = attrs else {
        return false;
    };
    if kind != &null {
        return false;
    }
    let [
        Syntax::Node {
            kind: attrs_kind,
            args: attrs_args,
            ..
        },
    ] = args.as_slice()
    else {
        return false;
    };
    if attrs_kind != &term_attrs || attrs_args.len() != 3 {
        return false;
    }
    let Syntax::Node {
        kind: list_kind,
        args: items,
        ..
    } = &attrs_args[1]
    else {
        return false;
    };
    if list_kind != &null {
        return false;
    }
    items.iter().step_by(2).any(|item| {
        let Syntax::Node {
            kind: inst_kind,
            args: inst_args,
            ..
        } = item
        else {
            return false;
        };
        if inst_kind != &attr_instance || inst_args.len() != 2 {
            return false;
        }
        matches!(
            &inst_args[1],
            Syntax::Node { kind, args, .. }
                if kind == &attr_simple
                    && matches!(args.first(), Some(Syntax::Ident { val, .. }) if *val == Name::from_components(["app_unexpander"]))
        )
    })
}

fn marker_kind(syntax: &Syntax) -> Option<Marker> {
    fn children<'a>(syntax: &'a Syntax, expected: &Name) -> Option<&'a [Syntax]> {
        match syntax {
            Syntax::Node { kind, args, .. } if kind == expected => Some(args),
            _ => None,
        }
    }
    let command = |leaf| Name::from_components(["Lean", "Parser", "Command", leaf]);
    let null = Name::from_components(["null"]);
    let empty = |s| matches!(children(s, &null), Some([]));
    let [modifiers, body] = children(syntax, &command("declaration"))? else {
        return None;
    };
    let [_, attrs, _, protected, phase, unsafe_, partial] =
        children(modifiers, &command("declModifiers"))?
    else {
        return None;
    };
    let [meta] = children(phase, &null)? else {
        return None;
    };
    if !matches!(children(meta, &command("meta"))?, [Syntax::Atom { val, .. }] if val == "meta")
        || ![protected, unsafe_, partial].into_iter().all(empty)
    {
        return None;
    }
    if body.kind() == Some(&command("definition")) {
        if empty(attrs) {
            return Some(Marker::Value);
        }
        if has_app_unexpander_attr(attrs) {
            return Some(Marker::Unexpander);
        }
        return None;
    }
    if !empty(attrs) {
        return None;
    }
    let [keyword, _, _, extends, fields, deriving] = children(body, &command("structure"))? else {
        return None;
    };
    let [derives] = children(deriving, &command("optDeriving"))? else {
        return None;
    };
    (keyword.kind() == Some(&command("structureTk"))
        && [extends, fields, derives].into_iter().all(empty))
    .then_some(Marker::Structure)
}

/// Only public module commands reach this path. Consume the exact modifier in
/// the parsed tree so doc comments and original spans survive ordinary checking.
/// The result cannot be published until its checked shape is validated.
pub(super) fn prepare_marker(
    command: ScopedCommandSyntax,
) -> Result<(ScopedCommandSyntax, Option<Marker>), EngineExecutionError> {
    let ScopedCommandSyntax::Definition(parsed) = command else {
        return Ok((command, None));
    };
    let Some(marker) = marker_kind(parsed.syntax()) else {
        return Ok((ScopedCommandSyntax::Definition(parsed), None));
    };
    let mut syntax = parsed.syntax().clone();
    let Syntax::Node { args, .. } = &mut syntax else {
        return Err(malformed());
    };
    let Syntax::Node { args, .. } = &mut args[0] else {
        return Err(malformed());
    };
    args[4] = Syntax::node(Name::from_components(["null"]), vec![]);
    let parsed = parsed.with_expanded_syntax(syntax).ok_or_else(malformed)?;
    Ok((ScopedCommandSyntax::Definition(parsed), Some(marker)))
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

pub(super) fn marker_names(
    marker: Marker,
    checked: &crate::DeclarationBatchAdmission,
) -> Result<Vec<Name>, EngineExecutionError> {
    use fln_kernel::Declaration;
    let environment = checked.engine.environment();
    let unsupported = || EngineExecutionError::NotImplemented {
        feature: "public meta declarations other than empty structures and their constructor values",
    };
    let Some(first) = checked.admissions.first() else {
        return Err(unsupported());
    };
    match (marker, &first.declaration) {
        (Marker::Structure, Declaration::Inductive(block)) => {
            let ([ty], [ctor]) = (block.types.as_slice(), block.ctors.as_slice()) else {
                return Err(unsupported());
            };
            if !super::grammar::is_marker_type(environment, &ty.base.name, &ctor.base.name) {
                return Err(unsupported());
            }
            let mut names = vec![ty.base.name.clone(), ctor.base.name.clone()];
            for row in &checked.admissions[1..] {
                if let Declaration::Defn(value) = &row.declaration
                    && is_marker_index(value, &ty.base.name)
                {
                    names.push(value.base.name.clone());
                }
            }
            Ok(names)
        }
        (Marker::Value, Declaration::Defn(value))
            if checked.admissions.len() == 1
                && marker_constructor(environment, value).is_some() =>
        {
            Ok(vec![value.base.name.clone()])
        }
        (Marker::Unexpander, Declaration::Defn(value))
            if checked.admissions.len() == 1 && is_unexpander_def(value) =>
        {
            Ok(vec![value.base.name.clone()])
        }
        _ => Err(unsupported()),
    }
}

#[cfg(test)]
mod tests;
