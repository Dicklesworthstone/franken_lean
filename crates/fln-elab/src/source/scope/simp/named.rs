//! Named simp sets share the checked default-simp payload and proof machinery.
//! Their journal is separate, so registration cannot affect ordinary simp.
//! Namespace activation, local additions and erasure are lexical state.
use super::*;
use crate::source::scope::SourceScope;
use fln_env::extensions::ExtensionState;
use fln_syntax::tree::Syntax;
use std::collections::BTreeSet;
use std::sync::Arc;

pub mod export;
pub mod imports;
pub use imports::{ImportedNamedSimpRule, import_rules};

const MAGIC: &[u8] = b"FLNNSMP\x01";
const MAX_SCOPES: usize = 4096;
const MAX_SCOPE_BYTES: usize = 1024 * 1024;
const MAX_ROW_BYTES: usize = 2 * MAX_BYTES;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AttributeScope {
    Global,
    Local,
    Scoped,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Registration {
    pub set: Name,
    pub priority: u32,
    pub reverse: bool,
    pub post: bool,
    pub scope: AttributeScope,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NamedSimpEntry {
    pub rule: SimpEntry,
    pub post: bool,
}

/// Builtin named simp sets backed by this checked journal:
/// - `method_specs_simp` (`Lean/Meta/MethodSpecs.lean`)
/// - `bitvec_to_nat` (`Lean/Elab/Tactic/Omega/Frontend.lean:712`)
/// - `bool_to_prop` (`Lean/Elab/Tactic/BoolToPropSimps.lean:16`)
/// - `push_cast` (`Lean/Meta/Tactic/NormCast.lean:98`)
const BUILTIN_NAMED_SIMP_SETS: [&str; 4] = [
    "method_specs_simp",
    "bitvec_to_nat",
    "bool_to_prop",
    "push_cast",
];

/// Only names whose builtin attribute has an implemented native meaning are
/// exposed. A spelling which has not been registered is not an empty simp set.
pub fn is_set(name: &Name) -> bool {
    name.parent().is_anonymous()
        && matches!(
            name.leaf_view(),
            fln_core::name::LeafView::Str(text) if BUILTIN_NAMED_SIMP_SETS.contains(&text)
        )
}

/// Whether `name` is permitted inside the named-simp journal, including the
/// internal `norm_cast` simp sets (`_norm_cast_up`, `_norm_cast_down`, `_norm_cast_squash`)
/// which are not exposed as user-facing `simp [...]` attribute names.
pub fn is_journal_set(name: &Name) -> bool {
    is_set(name) || super::norm_cast::is_internal_journal_set(name)
}

pub(super) fn attribute(
    syntax: &Syntax,
) -> Result<Option<Registration>, crate::NatDefinitionElabError> {
    if let Some(norm_cast) = super::norm_cast::parse_norm_cast_registration(syntax)? {
        return Ok(Some(norm_cast));
    }
    use crate::source::*;
    let instance = expect_node(
        syntax,
        &parser_kind(&["Term", "attrInstance"]),
        2,
        "attribute instance",
    )?;
    let simple_set = match &instance[1] {
        Syntax::Node { kind, args, .. } if kind == &parser_kind(&["Attr", "simple"]) => {
            match args.as_slice() {
                [Syntax::Ident { val, .. }, _] if is_set(val) => Some(val.clone()),
                _ => None,
            }
        }
        _ => None,
    };
    let extended_set = BUILTIN_NAMED_SIMP_SETS
        .iter()
        .copied()
        .find(|set| instance[1].kind() == Some(&parser_kind(&["Attr", set])));
    let (set, simple) = match (simple_set, extended_set) {
        (Some(set), _) => (set, true),
        (None, Some(set)) => (Name::from_components([set]), false),
        (None, None) => return Ok(None),
    };
    let scope = expect_node(
        &instance[0],
        &parser_kind(&["Term", "attrKind"]),
        1,
        "named simp attribute scope",
    )?;
    let scope = match expect_null_args(&scope[0], "named simp attribute scope")? {
        [] => AttributeScope::Global,
        [kind] if kind.kind() == Some(&parser_kind(&["Term", "local"])) => {
            let part = expect_node(kind, &parser_kind(&["Term", "local"]), 1, "local attribute")?;
            expect_atom(&part[0], "local", "local attribute keyword")?;
            AttributeScope::Local
        }
        [kind] if kind.kind() == Some(&parser_kind(&["Term", "scoped"])) => {
            let part = expect_node(
                kind,
                &parser_kind(&["Term", "scoped"]),
                1,
                "scoped attribute",
            )?;
            expect_atom(&part[0], "scoped", "scoped attribute keyword")?;
            AttributeScope::Scoped
        }
        _ => {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "global, local, or scoped named simp attribute",
            });
        }
    };
    let mut registration = Registration {
        set: set.clone(),
        priority: 1000,
        reverse: false,
        post: true,
        scope,
    };
    let priority = if simple {
        let parts = expect_node(
            &instance[1],
            &parser_kind(&["Attr", "simple"]),
            2,
            "simple named simp attribute",
        )?;
        &parts[1]
    } else {
        let set_text = extended_set.expect("checked extended named simp set");
        let parts = expect_node(
            &instance[1],
            &parser_kind(&["Attr", set_text]),
            4,
            "named simp attribute",
        )?;
        expect_atom(&parts[0], set_text, "named simp attribute keyword")?;
        registration.post = match expect_null_args(&parts[1], "named simp phase")? {
            [] => true,
            [phase] if phase.kind() == Some(&parser_kind(&["Tactic", "simpPre"])) => {
                let part = expect_node(
                    phase,
                    &parser_kind(&["Tactic", "simpPre"]),
                    1,
                    "simp pre phase",
                )?;
                expect_atom(&part[0], "↓", "simp pre phase")?;
                false
            }
            [phase] if phase.kind() == Some(&parser_kind(&["Tactic", "simpPost"])) => {
                let part = expect_node(
                    phase,
                    &parser_kind(&["Tactic", "simpPost"]),
                    1,
                    "simp post phase",
                )?;
                expect_atom(&part[0], "↑", "simp post phase")?;
                true
            }
            _ => {
                return Err(NatDefinitionElabError::UnexpectedSyntax {
                    expected: "named simp phase",
                });
            }
        };
        registration.reverse = match expect_null_args(&parts[2], "named simp direction")? {
            [] => false,
            [Syntax::Atom { val, .. }] if val == "←" || val == "<-" => true,
            _ => {
                return Err(NatDefinitionElabError::UnexpectedSyntax {
                    expected: "named simp direction",
                });
            }
        };
        &parts[3]
    };
    registration.priority = match expect_null_args(priority, "named simp priority")? {
        [] => 1000,
        [priority] => priority_value(priority)?,
        _ => {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "named simp priority",
            });
        }
    };
    Ok(Some(registration))
}

/// Read declaration attributes independently of the default-set registration.
/// The eventual checked owner supplies its resolved, possibly private, name.
pub fn registrations(syntax: &Syntax) -> Result<Vec<Registration>, crate::NatDefinitionElabError> {
    use crate::source::*;
    let declaration = expect_node(
        syntax,
        &parser_kind(&["Command", "declaration"]),
        2,
        "declaration",
    )?;
    let modifiers = expect_node(
        &declaration[0],
        &parser_kind(&["Command", "declModifiers"]),
        7,
        "declaration modifiers",
    )?;
    let mut rows = Vec::new();
    for attribute_syntax in super::super::visibility::attributes(&modifiers[1])? {
        if let Some(row) = attribute(attribute_syntax)? {
            if rows.len() == MAX_SCOPES {
                return Err(failure(SourceInferenceError::ResourceLimit));
            }
            rows.push(row);
        }
    }
    Ok(rows)
}

fn descriptor() -> ExtensionDescriptor {
    ExtensionDescriptor {
        name: Name::from_components(["FrankenLean", "sourceNamedSimp", "v1"]),
        merge: MergeSemantics::AppendOrdered,
        checkpoint: CheckpointSemantics::FullJournal,
        provenance: PayloadProvenance::Understood,
    }
}

pub fn journal_name() -> Name {
    descriptor().name
}

pub fn supports(candidate: &ExtensionDescriptor) -> bool {
    candidate == &descriptor()
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LocalRegistration {
    set: Name,
    post: bool,
    origin_reverse: bool,
    payload: Arc<[u8]>,
}

impl LocalRegistration {
    pub fn visible(&self, env: &Environment) -> Result<bool, SimpSetError> {
        super::export::source_entry_visible(env, &self.payload)
    }
}

struct Row<'a> {
    set: Name,
    namespace: Option<Name>,
    post: bool,
    origin_reverse: bool,
    payload: &'a [u8],
}

fn codec(error: crate::instances::InstanceRegistryError) -> SimpSetError {
    match error {
        crate::instances::InstanceRegistryError::Limit => SimpSetError::Limit,
        _ => SimpSetError::Malformed,
    }
}

fn name_bytes(name: &Name) -> Result<usize, SimpSetError> {
    let mut bytes = Vec::new();
    crate::instances::write_name(name, &mut bytes).map_err(codec)?;
    if bytes.len() > MAX_SCOPE_BYTES {
        return Err(SimpSetError::Limit);
    }
    Ok(bytes.len())
}

fn decode(payload: &[u8]) -> Result<Row<'_>, SimpSetError> {
    if payload.len() > MAX_ROW_BYTES {
        return Err(SimpSetError::Limit);
    }
    let mut bytes = payload;
    if take(&mut bytes, MAGIC.len())? != MAGIC {
        return Err(SimpSetError::Malformed);
    }
    let set = crate::instances::read_name(&mut bytes).map_err(codec)?;
    if !is_journal_set(&set) {
        return Err(SimpSetError::Malformed);
    }
    let namespace = match take(&mut bytes, 1)?[0] {
        0 => None,
        1 => {
            let name = crate::instances::read_name(&mut bytes).map_err(codec)?;
            if name.is_anonymous() {
                return Err(SimpSetError::Malformed);
            }
            Some(name)
        }
        _ => return Err(SimpSetError::Malformed),
    };
    let post = match take(&mut bytes, 1)?[0] {
        0 => false,
        1 => true,
        _ => return Err(SimpSetError::Malformed),
    };
    let origin_reverse = match take(&mut bytes, 1)?[0] {
        0 => false,
        1 => true,
        _ => return Err(SimpSetError::Malformed),
    };
    // Persistent named journals contain additions only. Erasure is lexical,
    // and is never mistaken for an importable removal.
    match decode_entry(bytes, 0)? {
        JournalEntry::Erase(_) => return Err(SimpSetError::Malformed),
        JournalEntry::Add { entry, .. } if entry.reverse && !origin_reverse => {
            return Err(SimpSetError::Malformed);
        }
        _ => {}
    }
    Ok(Row {
        set,
        namespace,
        post,
        origin_reverse,
        payload: bytes,
    })
}

fn encode(row: &LocalRegistration, namespace: Option<&Name>) -> Result<Vec<u8>, SimpSetError> {
    let mut bytes = MAGIC.to_vec();
    crate::instances::write_name(&row.set, &mut bytes).map_err(codec)?;
    bytes.push(u8::from(namespace.is_some()));
    if let Some(namespace) = namespace {
        if namespace.is_anonymous() {
            return Err(SimpSetError::Malformed);
        }
        crate::instances::write_name(namespace, &mut bytes).map_err(codec)?;
    }
    bytes.push(u8::from(row.post));
    bytes.push(u8::from(row.origin_reverse));
    bytes.extend_from_slice(&row.payload);
    if bytes.len() > MAX_ROW_BYTES {
        return Err(SimpSetError::Limit);
    }
    Ok(bytes)
}

fn append(env: &Environment, payload: Vec<u8>) -> Result<Environment, SimpSetError> {
    let expected = descriptor();
    decode(&payload)?;
    let (count, bytes) = match env.extension(&expected.name) {
        Some(state) if state.descriptor == expected => (
            state.len().checked_add(1).ok_or(SimpSetError::Limit)?,
            state
                .payload_bytes()
                .checked_add(payload.len() as u128)
                .ok_or(SimpSetError::Limit)?,
        ),
        Some(_) => return Err(SimpSetError::Malformed),
        None => (1, payload.len() as u128),
    };
    check_journal_capacity(count, bytes)?;
    let env = if env.extension(&expected.name).is_none() {
        env.register_extension(expected.clone())
            .map_err(|_| SimpSetError::Malformed)?
    } else {
        env.clone()
    };
    env.push_extension_entry(&expected.name, payload)
        .map_err(|_| SimpSetError::Malformed)
}

/// Move the exact checked simp suffix into this named set. The caller stages
/// ordinary equation/auxiliary admission first. Restoring the predecessor's
/// default journal prevents any transient registration leaking into plain simp.
pub fn capture(
    base: &Environment,
    checked: &Environment,
    registration: &Registration,
    namespace: &Name,
) -> Result<(Environment, Vec<LocalRegistration>), SimpSetError> {
    if !is_journal_set(&registration.set) {
        return Err(SimpSetError::Malformed);
    }
    if registration.scope == AttributeScope::Scoped && namespace.is_anonymous() {
        return Err(SimpSetError::Malformed);
    }
    let expected = super::descriptor();
    let state = checked
        .extension(&expected.name)
        .ok_or(SimpSetError::Malformed)?;
    if state.descriptor != expected {
        return Err(SimpSetError::Malformed);
    }
    let base_len = match base.extension(&expected.name) {
        Some(prior)
            if prior.descriptor == expected
                && prior.len() <= state.len()
                && prior.entries().zip(state.entries()).all(|(a, b)| a == b) =>
        {
            prior.len()
        }
        Some(_) => return Err(SimpSetError::Malformed),
        None => 0,
    };
    check_journal_capacity(state.len(), state.payload_bytes())?;
    // Validate captured proofs and snapshots using exactly the default reader.
    super::read(checked)?;
    let mut environment = checked
        .reset_extension_from(base, &expected.name)
        .map_err(|_| SimpSetError::Malformed)?;
    let mut local = Vec::new();
    for entry in state.entries().skip(base_len) {
        if matches!(decode_entry(&entry.payload, 0)?, JournalEntry::Erase(_)) {
            return Err(SimpSetError::Malformed);
        }
        let row = LocalRegistration {
            set: registration.set.clone(),
            post: registration.post,
            origin_reverse: registration.reverse,
            payload: Arc::clone(&entry.payload),
        };
        if registration.scope == AttributeScope::Local {
            local.push(row);
        } else {
            let scope = (registration.scope == AttributeScope::Scoped).then_some(namespace);
            environment = append(&environment, encode(&row, scope)?)?;
        }
    }
    Ok((environment, local))
}

pub(super) fn inner_payload(payload: &[u8]) -> Result<&[u8], SimpSetError> {
    Ok(decode(payload)?.payload)
}

/// Use the same declaration visibility predicate as the default journal.
pub fn source_entry_visible(env: &Environment, payload: &[u8]) -> Result<bool, SimpSetError> {
    super::export::source_entry_visible(env, inner_payload(payload)?)
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Effect {
    Namespace(Name),
    Local(LocalRegistration),
    Erase { set: Name, payload: Arc<[u8]> },
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Activation {
    at: usize,
    effect: Effect,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ActiveScopes {
    activations: Arc<Vec<Activation>>,
    anchor: Option<ExtensionState>,
    bytes: usize,
}

impl ActiveScopes {
    fn validate_prefix(&self, env: &Environment) -> Result<(), SimpSetError> {
        if let Some(anchor) = &self.anchor {
            let current = env
                .extension(&journal_name())
                .ok_or(SimpSetError::Malformed)?;
            if current.descriptor != anchor.descriptor
                || current.len() < anchor.len()
                || !anchor.entries().zip(current.entries()).all(|(a, b)| a == b)
            {
                return Err(SimpSetError::Malformed);
            }
        }
        Ok(())
    }

    fn push(
        &mut self,
        env: &Environment,
        effect: Effect,
        bytes: usize,
    ) -> Result<(), SimpSetError> {
        self.validate_prefix(env)?;
        let bytes = self
            .bytes
            .checked_add(bytes)
            .filter(|n| *n <= MAX_SCOPE_BYTES)
            .ok_or(SimpSetError::Limit)?;
        if self.activations.len() >= MAX_SCOPES {
            return Err(SimpSetError::Limit);
        }
        let anchor = env.extension(&journal_name()).cloned();
        let at = anchor.as_ref().map_or(0, ExtensionState::len);
        Arc::make_mut(&mut self.activations).push(Activation { at, effect });
        self.anchor = anchor;
        self.bytes = bytes;
        Ok(())
    }

    pub fn activate(&mut self, env: &Environment, namespace: &Name) -> Result<(), SimpSetError> {
        self.validate_prefix(env)?;
        validate_journal(env)?;
        if self.activations.iter().any(|a| {
            matches!(&a.effect,
            Effect::Namespace(name) if name == namespace)
        }) {
            return Ok(());
        }
        self.push(
            env,
            Effect::Namespace(namespace.clone()),
            name_bytes(namespace)?,
        )
    }

    pub fn register_local(
        &mut self,
        env: &Environment,
        registration: LocalRegistration,
    ) -> Result<(), SimpSetError> {
        if !is_journal_set(&registration.set) {
            return Err(SimpSetError::Malformed);
        }
        validate_journal(env)?;
        read_entries(env, [(0, registration.payload.as_ref(), env)])?;
        let bytes = registration
            .payload
            .len()
            .saturating_add(name_bytes(&registration.set)?);
        self.push(env, Effect::Local(registration), bytes)
    }

    /// Replay only a checked lexical suffix into another visibility world's
    /// journal clock. No public anchor is copied into a private environment.
    pub fn replay_lexical_suffix(
        &mut self,
        env: &Environment,
        base: &Self,
        result: &Self,
    ) -> Result<(), SimpSetError> {
        if result.activations.len() < base.activations.len()
            || !base
                .activations
                .iter()
                .zip(result.activations.iter())
                .all(|(a, b)| a == b)
        {
            return Err(SimpSetError::Malformed);
        }
        let mut next = self.clone();
        for activation in result.activations.iter().skip(base.activations.len()) {
            match &activation.effect {
                Effect::Namespace(namespace) => next.activate(env, namespace)?,
                Effect::Local(registration) => next.register_local(env, registration.clone())?,
                Effect::Erase { set, payload } => {
                    let JournalEntry::Erase(declaration) = decode_entry(payload, 0)? else {
                        return Err(SimpSetError::Malformed);
                    };
                    next.erase(env, set, &declaration)?;
                }
            }
        }
        *self = next;
        Ok(())
    }

    pub fn erase(
        &mut self,
        env: &Environment,
        set: &Name,
        declaration: &Name,
    ) -> Result<(), SimpSetError> {
        if !is_journal_set(set) {
            return Err(SimpSetError::Malformed);
        }
        validate_journal(env)?;
        if !env.contains(declaration) {
            return Err(SimpSetError::UnknownDeclaration(declaration.clone()));
        }
        let payload: Arc<[u8]> = source_payload(declaration, None)?.into();
        let bytes = payload.len().saturating_add(name_bytes(set)?);
        self.push(
            env,
            Effect::Erase {
                set: set.clone(),
                payload,
            },
            bytes,
        )
    }
}

fn records(env: &Environment) -> Result<Vec<(Row<'_>, &Environment)>, SimpSetError> {
    let expected = descriptor();
    let Some(state) = env.extension(&expected.name) else {
        return Ok(Vec::new());
    };
    if state.descriptor != expected {
        return Err(SimpSetError::Malformed);
    }
    check_journal_capacity(state.len(), state.payload_bytes())?;
    env.metadata_validation_entries(&expected.name)
        .map(|(entry, validation)| Ok((decode(&entry.payload)?, validation)))
        .collect()
}

fn validate_journal(env: &Environment) -> Result<(), SimpSetError> {
    let records = records(env)?;
    read_entries(
        env,
        records
            .iter()
            .enumerate()
            .map(|(i, (row, validation))| (i, row.payload, *validation)),
    )?;
    Ok(())
}

/// Recover previously registered source auxiliary candidates even after their
/// default-journal suffix has been captured by a named set. Historical scoped
/// and pre/post rows all participate; imported proof references alone do not
/// establish source ownership. The caller must still match each admitted
/// theorem's full type and universe parameters to the requested auxiliary.
pub(in crate::source::scope::simp) fn auxiliary_proofs(
    env: &Environment,
    origin: &Name,
    mut work: impl FnMut(usize) -> Result<(), SimpSetError>,
) -> Result<Vec<Name>, SimpSetError> {
    let expected = descriptor();
    let Some(state) = env.extension(&expected.name) else {
        return Ok(Vec::new());
    };
    if state.descriptor != expected {
        return Err(SimpSetError::Malformed);
    }
    check_journal_capacity(state.len(), state.payload_bytes())?;
    // Charge all wrappers before decoding or validating any potentially large
    // name/snapshot. Unrelated origins still consume the caller's scan budget.
    for entry in state.entries() {
        work(1)?;
        work(entry.payload.len())?;
    }
    let records = records(env)?;
    read_entries(
        env,
        records
            .iter()
            .enumerate()
            .map(|(i, (row, validation))| (i, row.payload, *validation)),
    )?;
    let mut seen = BTreeSet::new();
    let mut proofs = Vec::new();
    for (index, (row, validation)) in records.into_iter().enumerate() {
        if !row.payload.starts_with(PROOF_SNAPSHOT_MAGIC) {
            continue;
        }
        let JournalEntry::Add {
            entry,
            snapshot: Some(_),
        } = decode_entry(row.payload, index)?
        else {
            return Err(SimpSetError::Malformed);
        };
        if &entry.declaration != origin {
            continue;
        }
        let proof = entry.proof.ok_or(SimpSetError::Malformed)?;
        if matches!(validation.find(&proof), Some(ConstantInfo::Thm(_)))
            && matches!(env.find(&proof), Some(ConstantInfo::Thm(_)))
            && seen.insert(proof.clone())
        {
            proofs.push(proof);
        }
    }
    Ok(proofs)
}

/// Namespace names remain visible to open-scoped resolution even when no
/// declaration happens to use the same namespace.
pub fn namespaces(env: &Environment) -> Result<BTreeSet<Name>, SimpSetError> {
    validate_journal(env)?;
    Ok(records(env)?
        .into_iter()
        .filter_map(|(row, _)| row.namespace)
        .collect())
}

fn is_lemma_entry(entry: &SimpEntry, validation: &Environment) -> Result<bool, SimpSetError> {
    if entry.proof.is_some() {
        return Ok(true);
    }
    match validation.find(&entry.declaration) {
        Some(ConstantInfo::Defn(definition)) if definition.safety == DefinitionSafety::Safe => {
            let mut meter = super::export::Meter {
                remaining: MAX_TYPE_STEPS,
                bytes: 0,
            };
            super::export::definition_type_is_proposition(
                validation,
                &definition.base.type_,
                &mut meter,
            )
        }
        Some(ConstantInfo::Thm(_)) => Ok(true),
        Some(ConstantInfo::Axiom(axiom)) if !axiom.is_unsafe => Ok(true),
        Some(_) => Err(SimpSetError::UnsupportedDeclaration(
            entry.declaration.clone(),
        )),
        None => Err(SimpSetError::UnknownDeclaration(entry.declaration.clone())),
    }
}

struct OriginState {
    present: BTreeSet<(Name, bool)>,
    erased: BTreeSet<(Name, bool)>,
    unfolding: BTreeSet<Name>,
    associations: BTreeMap<Name, Vec<Name>>,
    remaining: u128,
}

impl Default for OriginState {
    fn default() -> Self {
        Self {
            present: BTreeSet::new(),
            erased: BTreeSet::new(),
            unfolding: BTreeSet::new(),
            associations: BTreeMap::new(),
            remaining: MAX_JOURNAL_BYTES,
        }
    }
}

impl OriginState {
    fn erase_core(&mut self, name: &Name, inverse: bool) -> Result<(), SimpSetError> {
        let mut pending = vec![(name.clone(), inverse)];
        let mut seen = BTreeSet::new();
        while let Some(origin) = pending.pop() {
            self.remaining = self.remaining.checked_sub(1).ok_or(SimpSetError::Limit)?;
            if !seen.insert(origin.clone()) {
                continue;
            }
            self.erased.insert(origin.clone());
            self.present.remove(&origin);
            self.unfolding.remove(&origin.0);
            if let Some(theorems) = self.associations.get(&origin.0) {
                pending.extend(theorems.iter().cloned().map(|name| (name, false)));
            }
        }
        Ok(())
    }

    fn apply(
        &mut self,
        operation: &JournalEntry,
        origin_inverse: bool,
        validation: &Environment,
    ) -> Result<bool, SimpSetError> {
        match operation {
            JournalEntry::Add { entry, .. } => {
                if is_lemma_entry(entry, validation)? {
                    let converse = (entry.declaration.clone(), !origin_inverse);
                    if self.present.contains(&converse) {
                        self.erase_core(&entry.declaration, !origin_inverse)?;
                    }
                    // Ordinary attribute registration never clears erased.
                    self.present
                        .insert((entry.declaration.clone(), origin_inverse));
                } else {
                    if origin_inverse {
                        return Err(SimpSetError::Malformed);
                    }
                    self.unfolding.insert(entry.declaration.clone());
                }
            }
            JournalEntry::UnfoldTheorems {
                declaration,
                theorems,
            } => {
                if origin_inverse {
                    return Err(SimpSetError::Malformed);
                }
                self.associations
                    .insert(declaration.clone(), theorems.clone());
            }
            JournalEntry::Erase(declaration) => {
                if self.present.contains(&(declaration.clone(), false))
                    || self.unfolding.contains(declaration)
                    || self.associations.contains_key(declaration)
                {
                    self.erase_core(declaration, false)?;
                } else if self.present.contains(&(declaration.clone(), true)) {
                    self.erase_core(declaration, true)?;
                } else {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn is_erased(&self, declaration: &Name, inverse: bool) -> bool {
        self.erased.contains(&(declaration.clone(), inverse))
    }
}

/// Read a selected set, respecting the actual activation time of scoped rules.
/// Global rules are never mixed with the default set. Pre/post identities have
/// independent insertion slots, exactly as the pin's two discrimination trees.
pub fn read(
    env: &Environment,
    scope: &SourceScope,
    set: &Name,
) -> Result<Vec<NamedSimpEntry>, SimpSetError> {
    Ok(read_with_erased(env, scope, set)?.0)
}

/// Erasures also constrain automatic unfolding in a selected named set.
pub fn read_with_erased(
    env: &Environment,
    scope: &SourceScope,
    set: &Name,
) -> Result<(Vec<NamedSimpEntry>, BTreeSet<Name>), SimpSetError> {
    if !is_journal_set(set) {
        return Err(SimpSetError::Malformed);
    }
    scope.named_simp.validate_prefix(env)?;
    let records = records(env)?;
    read_entries(
        env,
        records
            .iter()
            .enumerate()
            .map(|(i, (row, validation))| (i, row.payload, *validation)),
    )?;
    let mut selected: Vec<(Option<bool>, bool, &[u8], &Environment)> = Vec::new();
    let mut active = BTreeSet::new();
    let mut effects = scope.named_simp.activations.iter().peekable();
    let mut remaining = MAX_JOURNAL_BYTES;
    for position in 0..=records.len() {
        while effects.peek().is_some_and(|effect| effect.at == position) {
            let effect = effects.next().ok_or(SimpSetError::Malformed)?;
            match &effect.effect {
                Effect::Namespace(namespace) if active.insert(namespace.clone()) => {
                    for (row, validation) in &records[..position] {
                        remaining = remaining.checked_sub(1).ok_or(SimpSetError::Limit)?;
                        if &row.set == set && row.namespace.as_ref() == Some(namespace) {
                            selected.push((
                                Some(row.post),
                                row.origin_reverse,
                                row.payload,
                                validation,
                            ));
                        }
                    }
                }
                Effect::Local(row) if &row.set == set => {
                    selected.push((Some(row.post), row.origin_reverse, &row.payload, env));
                }
                Effect::Erase {
                    set: erased_set,
                    payload,
                } if erased_set == set => {
                    selected.push((None, false, payload, env));
                }
                _ => {}
            }
        }
        if let Some((row, validation)) = records.get(position)
            && &row.set == set
            && row
                .namespace
                .as_ref()
                .is_none_or(|namespace| active.contains(namespace))
        {
            selected.push((Some(row.post), row.origin_reverse, row.payload, validation));
        }
    }
    if effects.next().is_some() {
        return Err(SimpSetError::Malformed);
    }
    // Origin equality ignores phase but distinguishes direction. Both phase
    // trees can retain the same direction; adding its converse suppresses it
    // in both trees, and ordinary attributes never clear that suppression.
    let mut origins = OriginState::default();
    let mut directions = BTreeMap::new();
    let mut replay = Vec::new();
    for (phase, inverse, payload, validation) in selected {
        let operation = decode_entry(payload, 0)?;
        if !origins.apply(&operation, inverse, validation)? {
            continue;
        }
        let phase = match &operation {
            JournalEntry::Add { entry, snapshot } => {
                let lemma = is_lemma_entry(entry, validation)?;
                let post = if lemma {
                    phase.ok_or(SimpSetError::Malformed)?
                } else {
                    true
                };
                let mut proof = entry.proof.clone();
                if proof.is_none()
                    && matches!(snapshot, Some(super::export::Snapshot::Theorem { .. }))
                    && matches!(
                        validation.find(&entry.declaration),
                        Some(ConstantInfo::Defn(_))
                    )
                {
                    proof = Some(entry.declaration.clone());
                }
                directions.insert((post, entry.declaration.clone(), proof), (inverse, lemma));
                Some(post)
            }
            JournalEntry::UnfoldTheorems { .. } | JournalEntry::Erase(_) => None,
        };
        replay.push((phase, payload, validation));
    }
    let mut result = Vec::new();
    for post in [false, true] {
        let state = read_entries(
            env,
            replay
                .iter()
                .enumerate()
                .filter(|(_, (phase, _, _))| phase.is_none_or(|phase| phase == post))
                .map(|(order, (_, payload, validation))| (order, *payload, *validation)),
        )?;
        for mut rule in Arc::unwrap_or_clone(state.rules) {
            let (inverse, lemma) = directions
                .get(&(post, rule.declaration.clone(), rule.proof.clone()))
                .ok_or(SimpSetError::Malformed)?;
            if !*lemma || !origins.is_erased(&rule.declaration, *inverse) {
                rule.post = post;
                result.push(NamedSimpEntry { rule, post });
            }
        }
    }
    let erased = origins.erased.into_iter().map(|(name, _)| name).collect();
    result.sort_by(|a, b| {
        b.rule
            .priority
            .cmp(&a.rule.priority)
            .then_with(|| a.rule.order.cmp(&b.rule.order))
    });
    Ok((result, erased))
}
