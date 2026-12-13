//! Checked declarations selected by the pin's `Lean.Meta.Ext.extExtension`.
//!
//! The stored discrimination paths and priorities are selection metadata, never
//! proof authority. Every use constructs an ordinary application checked by the
//! normal elaborator and both admission seats.
use crate::instances::{InstanceRegistryError, discr_tree::Key, read_name, write_name};
use fln_core::name::Name;
use fln_env::environment::Environment;
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, ExtensionState, MergeSemantics, PayloadProvenance,
};
use std::collections::BTreeSet;
use std::sync::Arc;

const MAGIC: &[u8] = b"FLNEXT\x01";
pub const MAX_ROWS: usize = 65_536;
const MAX_ENTRY_BYTES: usize = 65_536;
const MAX_SCOPE_BYTES: usize = 16 * 1024 * 1024;
const MAX_KEYS: usize = 4_096;
const MAX_VALIDATION_STEPS: usize = 1_000_000;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtLemma {
    pub declaration: Name,
    pub priority: u32,
    pub keys: Vec<Key>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtEntry {
    pub lemma: ExtLemma,
    /// `None` is a global registration. Local entries live in `ActiveScopes`.
    pub namespace: Option<Name>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExtRegistryError {
    Malformed,
    Limit,
    UnknownDeclaration(Name),
    InvalidLemma(Name),
}

impl std::fmt::Display for ExtRegistryError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Malformed => f.write_str("malformed native extensionality-theorem journal"),
            Self::Limit => f.write_str("native extensionality-theorem journal resource limit"),
            Self::UnknownDeclaration(name) => write!(
                f,
                "an extensionality-theorem entry names {}, which is not admitted",
                name.to_display_string()
            ),
            Self::InvalidLemma(name) => write!(
                f,
                "invalid extensionality-theorem entry for {}",
                name.to_display_string()
            ),
        }
    }
}
impl std::error::Error for ExtRegistryError {}

fn codec(problem: InstanceRegistryError) -> ExtRegistryError {
    match problem {
        InstanceRegistryError::Limit => ExtRegistryError::Limit,
        _ => ExtRegistryError::Malformed,
    }
}

pub fn journal_name() -> Name {
    Name::from_components(["FrankenLean", "ext", "v1"])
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

fn spend(remaining: &mut usize) -> Result<(), ExtRegistryError> {
    *remaining = remaining.checked_sub(1).ok_or(ExtRegistryError::Limit)?;
    Ok(())
}

fn validate(
    env: &Environment,
    lemma: &ExtLemma,
    remaining: &mut usize,
) -> Result<(), ExtRegistryError> {
    if lemma.declaration.is_anonymous() {
        return Err(ExtRegistryError::InvalidLemma(lemma.declaration.clone()));
    }
    if !env.contains(&lemma.declaration) {
        return Err(ExtRegistryError::UnknownDeclaration(
            lemma.declaration.clone(),
        ));
    }
    if lemma.keys.is_empty() || lemma.keys.len() > MAX_KEYS {
        return Err(ExtRegistryError::InvalidLemma(lemma.declaration.clone()));
    }
    let mut pending = 1usize;
    for key in &lemma.keys {
        spend(remaining)?;
        pending = pending
            .checked_sub(1)
            .and_then(|pending| pending.checked_add(key.arity()))
            .ok_or(ExtRegistryError::Malformed)?;
        match key {
            Key::FVar(..) => return Err(ExtRegistryError::Malformed),
            Key::Const(name, _) | Key::Proj(name, _, _) if !env.contains(name) => {
                return Err(ExtRegistryError::UnknownDeclaration(name.clone()));
            }
            _ => {}
        }
    }
    if pending != 0 {
        return Err(ExtRegistryError::Malformed);
    }
    Ok(())
}

fn encode(entry: &ExtEntry) -> Result<Vec<u8>, ExtRegistryError> {
    let mut payload = MAGIC.to_vec();
    match &entry.namespace {
        None => payload.push(0),
        Some(namespace) if !namespace.is_anonymous() => {
            payload.push(1);
            write_name(namespace, &mut payload).map_err(codec)?;
        }
        Some(_) => return Err(ExtRegistryError::Malformed),
    }
    write_name(&entry.lemma.declaration, &mut payload).map_err(codec)?;
    payload.extend_from_slice(&entry.lemma.priority.to_le_bytes());
    crate::instances::discr_tree::write_keys(&entry.lemma.keys, &mut payload).map_err(codec)?;
    if payload.len() > MAX_ENTRY_BYTES {
        return Err(ExtRegistryError::Limit);
    }
    Ok(payload)
}

fn decode(payload: &[u8]) -> Result<ExtEntry, ExtRegistryError> {
    if payload.len() > MAX_ENTRY_BYTES {
        return Err(ExtRegistryError::Limit);
    }
    let mut bytes = payload
        .strip_prefix(MAGIC)
        .ok_or(ExtRegistryError::Malformed)?;
    let Some((&kind, remaining)) = bytes.split_first() else {
        return Err(ExtRegistryError::Malformed);
    };
    bytes = remaining;
    let namespace = match kind {
        0 => None,
        1 => {
            let namespace = read_name(&mut bytes).map_err(codec)?;
            if namespace.is_anonymous() {
                return Err(ExtRegistryError::Malformed);
            }
            Some(namespace)
        }
        _ => return Err(ExtRegistryError::Malformed),
    };
    let declaration = read_name(&mut bytes).map_err(codec)?;
    if bytes.len() < 4 {
        return Err(ExtRegistryError::Malformed);
    }
    let (priority_bytes, remaining) = bytes.split_at(4);
    let priority = u32::from_le_bytes([
        priority_bytes[0],
        priority_bytes[1],
        priority_bytes[2],
        priority_bytes[3],
    ]);
    bytes = remaining;
    let keys = crate::instances::discr_tree::read_keys(&mut bytes).map_err(codec)?;
    if !bytes.is_empty() {
        return Err(ExtRegistryError::Malformed);
    }
    Ok(ExtEntry {
        lemma: ExtLemma {
            declaration,
            priority,
            keys,
        },
        namespace,
    })
}

/// Append a checked registration. Repeated rows are retained in chronological order.
pub fn register(env: &Environment, entry: ExtEntry) -> Result<Environment, ExtRegistryError> {
    let mut remaining = MAX_VALIDATION_STEPS;
    validate(env, &entry.lemma, &mut remaining)?;
    read(env)?;
    let payload = encode(&entry)?;
    let env = match env.extension(&journal_name()) {
        Some(state) if state.len() >= MAX_ROWS => return Err(ExtRegistryError::Limit),
        Some(_) => env.clone(),
        None => env
            .register_extension(descriptor())
            .map_err(|_| ExtRegistryError::Malformed)?,
    };
    env.push_extension_entry(&journal_name(), payload)
        .map_err(|_| ExtRegistryError::Malformed)
}

pub fn read(env: &Environment) -> Result<Vec<ExtEntry>, ExtRegistryError> {
    let Some(extension) = env.extension(&journal_name()) else {
        return Ok(Vec::new());
    };
    if extension.descriptor != descriptor() {
        return Err(ExtRegistryError::Malformed);
    }
    if extension.len() > MAX_ROWS {
        return Err(ExtRegistryError::Limit);
    }
    let mut entries = Vec::new();
    let mut remaining = MAX_VALIDATION_STEPS;
    for (entry, validation) in env.metadata_validation_entries(&journal_name()) {
        let entry = decode(&entry.payload)?;
        validate(validation, &entry.lemma, &mut remaining)?;
        entries.push(entry);
    }
    Ok(entries)
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ActivationKind {
    Namespace(Name),
    Local(ExtLemma),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Activation {
    kind: ActivationKind,
    at: usize,
}

/// Lexical state anchored to the exact registration prefix that it observed.
/// Restoring a section snapshot removes local rows and namespace activations,
/// while declarations and later global journal entries remain available.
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
    ) -> Result<(), ExtRegistryError> {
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
        lemma: ExtLemma,
    ) -> Result<(), ExtRegistryError> {
        self.validate_prefix(env)?;
        read(env)?;
        let mut remaining = MAX_VALIDATION_STEPS;
        validate(env, &lemma, &mut remaining)?;
        let payload = encode(&ExtEntry {
            lemma: lemma.clone(),
            namespace: None,
        })?;
        self.push(env, ActivationKind::Local(lemma), payload.len())
    }

    fn push(
        &mut self,
        env: &Environment,
        kind: ActivationKind,
        bytes: usize,
    ) -> Result<(), ExtRegistryError> {
        let bytes = self
            .bytes
            .checked_add(bytes)
            .filter(|bytes| *bytes <= MAX_SCOPE_BYTES)
            .ok_or(ExtRegistryError::Limit)?;
        if self.activations.len() >= MAX_ROWS {
            return Err(ExtRegistryError::Limit);
        }
        let anchor = env.extension(&journal_name()).cloned();
        let at = anchor.as_ref().map_or(0, ExtensionState::len);
        Arc::make_mut(&mut self.activations).push(Activation { kind, at });
        self.anchor = anchor;
        self.bytes = bytes;
        Ok(())
    }

    fn validate_prefix(&self, env: &Environment) -> Result<(), ExtRegistryError> {
        if let Some(anchor) = &self.anchor {
            let current = env
                .extension(&journal_name())
                .ok_or(ExtRegistryError::Malformed)?;
            if current.descriptor != anchor.descriptor
                || current.len() < anchor.len()
                || !anchor.entries().zip(current.entries()).all(|(a, b)| a == b)
            {
                return Err(ExtRegistryError::Malformed);
            }
        }
        Ok(())
    }
}

/// Registration order in the currently active tree, before discrimination and priority sort.
pub fn read_with_scopes(
    env: &Environment,
    scopes: &ActiveScopes,
) -> Result<Vec<ExtLemma>, ExtRegistryError> {
    scopes.validate_prefix(env)?;
    let entries = read(env)?;
    let mut active = BTreeSet::new();
    let mut visible: Vec<ExtLemma> = Vec::new();
    let mut remaining = MAX_VALIDATION_STEPS;
    let mut activation = scopes.activations.iter().peekable();
    let insert = |visible: &mut Vec<ExtLemma>, lemma: &ExtLemma| {
        if env.contains(&lemma.declaration) && !visible.contains(lemma) {
            visible.push(lemma.clone());
        }
    };
    for at in 0..=entries.len() {
        while activation
            .peek()
            .is_some_and(|activation| activation.at == at)
        {
            let item = activation.next().ok_or(ExtRegistryError::Malformed)?;
            match &item.kind {
                ActivationKind::Namespace(namespace) => {
                    if active.insert(namespace.clone()) {
                        for entry in &entries[..at] {
                            if entry.namespace.as_ref() == Some(namespace) {
                                insert(&mut visible, &entry.lemma);
                            }
                        }
                    }
                }
                ActivationKind::Local(lemma) => {
                    validate(env, lemma, &mut remaining)?;
                    insert(&mut visible, lemma);
                }
            }
        }
        if let Some(entry) = entries.get(at)
            && entry
                .namespace
                .as_ref()
                .is_none_or(|namespace| active.contains(namespace))
        {
            insert(&mut visible, &entry.lemma);
        }
    }
    if activation.next().is_some() {
        return Err(ExtRegistryError::Malformed);
    }
    Ok(visible)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::{expr::Expr, level::Level};
    use fln_env::constants::{AxiomVal, ConstantInfo, ConstantVal};

    fn name(value: &str) -> Name {
        Name::from_components(value.split('.'))
    }
    fn axiom(env: Environment, label: &str) -> Environment {
        env.add_decl(ConstantInfo::Axiom(AxiomVal {
            base: ConstantVal {
                name: name(label),
                level_params: Vec::new(),
                type_: Expr::sort(Level::zero()),
            },
            is_unsafe: false,
        }))
        .unwrap()
    }
    fn lemma(label: &str, priority: u32, carrier: &str) -> ExtLemma {
        ExtLemma {
            declaration: name(label),
            priority,
            keys: vec![Key::Const(name(carrier), 0)],
        }
    }
    fn entry(label: &str, priority: u32, carrier: &str, scope: Option<&str>) -> ExtEntry {
        ExtEntry {
            lemma: lemma(label, priority, carrier),
            namespace: scope.map(name),
        }
    }

    #[test]
    fn active_tree_replays_namespace_local_global_order_and_priorities() {
        let mut env = Environment::new();
        for label in ["T", "first", "scoped", "second", "local", "third"] {
            env = axiom(env, label);
        }
        env = register(&env, entry("first", 1000, "T", None)).unwrap();
        env = register(&env, entry("scoped", 1500, "T", Some("ExtScope"))).unwrap();
        env = register(&env, entry("second", 900, "T", None)).unwrap();
        let mut scopes = ActiveScopes::default();
        scopes.activate(&env, &name("ExtScope")).unwrap();
        scopes
            .register_local(&env, lemma("local", 2000, "T"))
            .unwrap();
        env = register(&env, entry("third", 1000, "T", None)).unwrap();
        env = register(&env, entry("first", 1000, "T", None)).unwrap();
        let active = read_with_scopes(&env, &scopes).unwrap();
        assert_eq!(
            active
                .iter()
                .map(|row| (row.declaration.clone(), row.priority))
                .collect::<Vec<_>>(),
            vec![
                (name("first"), 1000),
                (name("second"), 900),
                (name("scoped"), 1500),
                (name("local"), 2000),
                (name("third"), 1000),
            ]
        );
        assert_eq!(
            read_with_scopes(&env, &ActiveScopes::default())
                .unwrap()
                .into_iter()
                .map(|row| row.declaration)
                .collect::<Vec<_>>(),
            vec![name("first"), name("second"), name("third")]
        );
        assert_eq!(read(&env).unwrap().len(), 5);
    }

    #[test]
    fn validation_rejects_unknown_declarations_and_malformed_paths() {
        let env = axiom(Environment::new(), "T");
        let env = axiom(env, "T.ext");
        assert_eq!(
            register(&env, entry("Missing.ext", 1000, "T", None)),
            Err(ExtRegistryError::UnknownDeclaration(name("Missing.ext")))
        );
        assert_eq!(
            register(&env, entry("T.ext", 1000, "Missing", None)),
            Err(ExtRegistryError::UnknownDeclaration(name("Missing")))
        );
        assert_eq!(
            register(
                &env,
                ExtEntry {
                    lemma: ExtLemma {
                        declaration: name("T.ext"),
                        priority: 1000,
                        keys: vec![Key::Const(name("T"), 1)],
                    },
                    namespace: None,
                }
            ),
            Err(ExtRegistryError::Malformed)
        );
        assert_eq!(
            register(
                &env,
                ExtEntry {
                    lemma: ExtLemma {
                        declaration: name("T.ext"),
                        priority: 1000,
                        keys: Vec::new(),
                    },
                    namespace: None,
                }
            ),
            Err(ExtRegistryError::InvalidLemma(name("T.ext")))
        );
    }
}
