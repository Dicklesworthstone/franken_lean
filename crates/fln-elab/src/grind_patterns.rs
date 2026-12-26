//! Explicit global E-matching triggers from the pin's grind_pattern command.
//!
//! Rows select applications of admitted proofs; they never confer proof
//! authority. Patterns are captured when registered, before later namespace or
//! reducibility changes. One row is one simultaneous multipattern, and repeated
//! registrations for the same declaration remain distinct and ordered.
mod captured;
mod codec;
pub(crate) use captured::{ground_pattern, is_wildcard, mark_ground, wildcard};
#[cfg(test)]
mod tests;

use crate::instances::InstanceRegistryError;
use crate::journal_memo::{self, JournalMemo, Memos};
use crate::ordered::OrdMap;
use fln_core::expr::{Expr, ExprNode};
use fln_core::level::{Level, LevelView};
use fln_core::name::Name;
use fln_env::constants::{ConstantInfo, DefinitionSafety};
use fln_env::environment::Environment;
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
};
use std::cell::RefCell;
use std::collections::HashSet;
use std::sync::Arc;

pub const MAX_PARAMETERS: u32 = 16;
pub const MAX_PATTERNS: usize = 32;
pub const MAX_ROWS: usize = 4096;
pub(crate) const MAX_SYMBOLS: usize = 4096;
const MAX_ENTRY_BYTES: usize = 256 * 1024;
const MAX_JOURNAL_BYTES: usize = 16 * 1024 * 1024;
const MAX_STEPS: usize = 1_000_000;
const MAGIC: &[u8] = b"FLNGRIND\x01";
const CAPTURED_MAGIC: &[u8] = b"FLNGRIND\x02";

/// The pin's normalized user multipattern and activation symbols, captured in
/// registration order. This is selection metadata, never a proof or declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapturedPatterns {
    pub patterns: Vec<Expr>,
    pub symbols: Vec<Name>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GrindPattern {
    pub declaration: Name,
    /// All forall binders, including trailing propositional premises.
    pub num_params: u32,
    /// The data prefix instantiated by matching; remaining binders stay premises.
    pub data_params: u32,
    /// One simultaneous group, abstracted over the entire theorem telescope.
    /// Universe parameters retain the admitted declaration's parameter names.
    /// Open using subst_loose(num_params - data_params, data_locals), with locals
    /// in their original telescope order. No trailing proof variable may occur.
    pub patterns: Vec<Expr>,
    /// Legacy rows have no pinned snapshot and cannot be exported as .olean
    /// user patterns. New rows match this immutable normalized representation.
    pub captured: Option<CapturedPatterns>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GrindPatternError {
    Malformed,
    Limit,
    UnknownDeclaration(Name),
    /// A pattern the pin may accept but native matching does not cover: a capability gap.
    Unsupported(&'static str),
    /// A `grind_pattern` command the pin itself rejects (vendored
    /// `Lean/Meta/Tactic/Grind/EMatchTheorem.lean`): a definite refusal of the program, never a
    /// gap in native coverage. The payload is the pin's message text, without the names and
    /// terms it quotes.
    Invalid(&'static str),
}

impl std::fmt::Display for GrindPatternError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Malformed => f.write_str("malformed native grind-pattern journal"),
            Self::Limit => f.write_str("native grind-pattern resource limit"),
            Self::UnknownDeclaration(name) => write!(
                f,
                "grind pattern refers to {}, which is not admitted",
                name.to_display_string()
            ),
            Self::Unsupported(feature) => write!(f, "unsupported grind pattern: {feature}"),
            Self::Invalid(message) => f.write_str(message),
        }
    }
}
impl std::error::Error for GrindPatternError {}

type Error = GrindPatternError;

fn codec_error(error: InstanceRegistryError) -> Error {
    match error {
        InstanceRegistryError::Limit => Error::Limit,
        _ => Error::Malformed,
    }
}

pub fn journal_name() -> Name {
    Name::from_components(["FrankenLean", "grindPatterns", "v1"])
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

// A funCC tag selects an application congruence rule, never a proof. Keep
// it out of the theorem journal. Ordinary source replay preserves this
// extension and require_artifact_support refuses to silently drop it on
// export until the corresponding wire entry is supported.
fn fun_cc_descriptor() -> ExtensionDescriptor {
    ExtensionDescriptor {
        name: Name::from_components(["FrankenLean", "grindFunCC", "v1"]),
        ..descriptor()
    }
}

pub(crate) fn fun_cc(env: &Environment) -> Result<HashSet<Name>, Error> {
    let descriptor = fun_cc_descriptor();
    let mut names = HashSet::new();
    let Some(state) = env.extension(&descriptor.name) else {
        return Ok(names);
    };
    if state.descriptor != descriptor {
        return Err(Error::Malformed);
    }
    if state.len() > MAX_ROWS {
        return Err(Error::Limit);
    }
    let mut total = 0usize;
    for (entry, validation) in env.metadata_validation_entries(&descriptor.name) {
        let mut bytes = entry.payload.as_ref();
        total = total.checked_add(bytes.len()).ok_or(Error::Limit)?;
        if bytes.len() > MAX_ENTRY_BYTES || total > MAX_JOURNAL_BYTES {
            return Err(Error::Limit);
        }
        let name = crate::instances::read_name(&mut bytes).map_err(codec_error)?;
        if name.is_anonymous() || !bytes.is_empty() {
            return Err(Error::Malformed);
        }
        if !validation.contains(&name) {
            return Err(Error::UnknownDeclaration(name));
        }
        if env.contains(&name) {
            names.insert(name);
        }
    }
    Ok(names)
}

pub(crate) fn register_fun_cc(env: &Environment, name: &Name) -> Result<Environment, Error> {
    if fun_cc(env)?.contains(name) {
        return Ok(env.clone());
    }
    let mut payload = Vec::new();
    crate::instances::write_name(name, &mut payload).map_err(codec_error)?;
    let descriptor = fun_cc_descriptor();
    let key = descriptor.name.clone();
    let env = if env.extension(&key).is_none() {
        env.register_extension(descriptor)
            .map_err(|_| Error::Malformed)?
    } else {
        env.clone()
    };
    let next = env
        .push_extension_entry(&key, payload)
        .map_err(|_| Error::Malformed)?;
    fun_cc(&next)?;
    Ok(next)
}

fn spend(remaining: &mut usize) -> Result<(), Error> {
    *remaining = remaining.checked_sub(1).ok_or(Error::Limit)?;
    Ok(())
}

/// The current native matcher does not implement the pin's interpreted heads
/// or pattern gadgets. Refusing these is a capability boundary, not a claim
/// that every such pattern is invalid in Lean.
pub(crate) fn supported_head(name: &Name) -> bool {
    ![
        "Eq",
        "HEq",
        "Iff",
        "And",
        "Or",
        "Not",
        "Ne",
        "ite",
        "dite",
        "HAdd.hAdd",
        "HSub.hSub",
        "HMul.hMul",
        "HDiv.hDiv",
        "HMod.hMod",
        "[grind_dontcare]",
        "Lean.Grind.offset",
        "Lean.Grind.genPattern",
        "Lean.Grind.genHEqPattern",
        "Lean.Grind.eqBwdPattern",
        "Lean.Grind.nestedProof",
        "Lean.Grind.nestedDecidable",
    ]
    .iter()
    .any(|head| *name == Name::from_components(head.split('.')))
}

pub(crate) fn safe_proof_candidate(info: &ConstantInfo) -> bool {
    match info {
        ConstantInfo::Axiom(value) => !value.is_unsafe,
        ConstantInfo::Thm(_) => true,
        ConstantInfo::Defn(value) => value.safety == DefinitionSafety::Safe,
        ConstantInfo::Opaque(value) => !value.is_unsafe,
        ConstantInfo::Ctor(value) => !value.is_unsafe,
        _ => false,
    }
}

fn validate_level(level: &Level, parameters: &[Name], remaining: &mut usize) -> Result<(), Error> {
    let mut pending = vec![level];
    while let Some(level) = pending.pop() {
        spend(remaining)?;
        match level.view() {
            LevelView::Zero => {}
            LevelView::Param(name) if parameters.contains(name) => {}
            LevelView::Succ(inner) => pending.push(inner),
            LevelView::Max(a, b) | LevelView::IMax(a, b) => pending.extend([a, b]),
            _ => return Err(Error::Malformed),
        }
    }
    Ok(())
}

fn validate_with(
    env: &Environment,
    row: &GrindPattern,
    remaining: &mut usize,
) -> Result<(), Error> {
    if row.num_params > MAX_PARAMETERS || row.patterns.len() > MAX_PATTERNS {
        return Err(Error::Limit);
    }
    if row.declaration.is_anonymous() || row.data_params > row.num_params || row.patterns.is_empty()
    {
        return Err(Error::Malformed);
    }
    let info = env
        .find(&row.declaration)
        .ok_or_else(|| Error::UnknownDeclaration(row.declaration.clone()))?;
    if !safe_proof_candidate(info) {
        return Err(Error::Unsupported(
            "an unsafe or non-proof declaration kind",
        ));
    }
    let level_parameters = &info.constant_val().level_params;
    let mut covered = vec![false; row.data_params as usize];
    let mut pending: Vec<(&Expr, Option<&Expr>, bool)> = Vec::new();
    let captured_patterns = row
        .captured
        .as_ref()
        .filter(|capture| capture.patterns.len() == row.patterns.len())
        .map(|capture| capture.patterns.as_slice());
    for (index, pattern) in row.patterns.iter().enumerate() {
        let mut head = pattern;
        while let ExprNode::App { f, .. } = head.node() {
            spend(remaining)?;
            head = f;
        }
        let ExprNode::Const { name, .. } = head.node() else {
            return Err(Error::Unsupported(
                "a trigger without a constant application head",
            ));
        };
        if !supported_head(name) {
            return Err(Error::Unsupported("an interpreted trigger head"));
        }
        pending.push((pattern, captured_patterns.map(|pats| &pats[index]), false));
    }
    let mut seen = HashSet::new();
    while let Some((term, cap, erased)) = pending.pop() {
        spend(remaining)?;
        let erased = erased || cap.is_some_and(is_wildcard);
        if !seen.insert((term.allocation_identity(), erased)) {
            continue;
        }
        match term.node() {
            ExprNode::BVar { idx }
                if *idx < row.num_params && *idx >= row.num_params - row.data_params =>
            {
                covered[(row.num_params - idx - 1) as usize] = true;
            }
            ExprNode::Const { name, levels } => {
                let declaration = env
                    .find(name)
                    .ok_or_else(|| Error::UnknownDeclaration(name.clone()))?;
                if levels.len() != declaration.constant_val().level_params.len() {
                    return Err(Error::Malformed);
                }
                for level in levels {
                    validate_level(level, level_parameters, remaining)?;
                }
            }
            ExprNode::Sort { level } => validate_level(level, level_parameters, remaining)?,
            ExprNode::App { f, a } => {
                let mut head = f;
                while let ExprNode::App { f, .. } = head.node() {
                    spend(remaining)?;
                    head = f;
                }
                let allowed_head = if erased {
                    matches!(head.node(), ExprNode::Const { .. })
                } else {
                    matches!(head.node(), ExprNode::Const { name, .. } if supported_head(name))
                };
                if !allowed_head {
                    return Err(Error::Unsupported(
                        "an interpreted or variable-headed subpattern",
                    ));
                }
                let (cap_f, cap_a) = if !erased
                    && let Some(c) = cap
                    && let ExprNode::App { f: cf, a: ca } = c.node()
                {
                    (Some(cf), Some(ca))
                } else {
                    (None, None)
                };
                pending.extend([(f, cap_f, erased), (a, cap_a, erased)]);
            }
            ExprNode::Lit { .. } => {}
            _ => {
                return Err(Error::Unsupported(
                    "a binder, proof variable, hole or unfolded projection",
                ));
            }
        }
    }
    if !covered.iter().all(|found| *found) {
        return Err(Error::Unsupported(
            "a data parameter not determined by the patterns",
        ));
    }
    if let Some(capture) = &row.captured {
        captured::validate_with(env, row, capture, remaining, false)?;
        captured::compatible(&row.patterns, &capture.patterns, remaining)?;
    }
    Ok(())
}

/// Structural checks for untrusted selection metadata. The compiler and matcher
/// additionally check the actual proposition and telescope in their local
/// context; serialized counts never authorize a proof application.
pub fn validate(env: &Environment, row: &GrindPattern) -> Result<(), Error> {
    let mut remaining = MAX_STEPS;
    validate_with(env, row, &mut remaining)
}

/// Check a normalized foreign snapshot before opening any of its indices.
pub(crate) fn validate_capture(
    env: &Environment,
    row: &GrindPattern,
    capture: &CapturedPatterns,
) -> Result<(), Error> {
    if row.num_params > MAX_PARAMETERS {
        return Err(Error::Limit);
    }
    if row.data_params > row.num_params {
        return Err(Error::Malformed);
    }
    let mut remaining = MAX_STEPS;
    captured::validate_with(env, row, capture, &mut remaining, true)
}

/// Append completely compiled rows as one transaction. Neither a failed
/// compilation nor an encoding/validation cutoff publishes a partial batch.
pub fn register(env: &Environment, rows: &[GrindPattern]) -> Result<Environment, Error> {
    let known = Rows::read(env)?;
    let next = append(env, rows, known.read, known.budget.bytes)?;
    // Only push_extension_entry can extend this prefix. Decode the actual new payloads: sharing
    // in the input expressions need not survive encoding.
    Rows::read(&next)?;
    Ok(next)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ReadBudget {
    remaining: usize,
    bytes: usize,
}

impl Default for ReadBudget {
    fn default() -> Self {
        Self {
            remaining: MAX_STEPS,
            bytes: 0,
        }
    }
}

/// During import only unrelated journals may change between batches. Keep the
/// cost of validating the serialized prefix, including its visible second pass.
/// The exact persistent state also fixes which payloads use hidden declarations.
#[derive(Debug, Default)]
pub(crate) struct Activation(Option<(Environment, ReadBudget)>);

impl Activation {
    fn prefix(&self, env: &Environment, name: &Name) -> Option<ReadBudget> {
        let (prior, budget) = self.0.as_ref()?;
        (prior.has_same_declarations(env)
            && prior.has_same_metadata_validation(env)
            && std::ptr::eq(prior.extension(name)?, env.extension(name)?))
        .then_some(*budget)
    }

    pub(crate) fn register(
        &mut self,
        env: &Environment,
        rows: &[GrindPattern],
    ) -> Result<Environment, Error> {
        let name = journal_name();
        let mut budget = match self.prefix(env, &name) {
            Some(budget) => budget,
            None => {
                let mut budget = ReadBudget::default();
                read_entries(env, 0, &mut budget, &mut |_, _| {})?;
                budget
            }
        };
        let previous = env.extension(&name).map_or(0, |extension| extension.len());
        let next = append(env, rows, previous, budget.bytes)?;
        read_entries(&next, previous, &mut budget, &mut |_, _| {})?;
        self.0 = Some((next.clone(), budget));
        Ok(next)
    }
}

fn append(
    env: &Environment,
    rows: &[GrindPattern],
    previous: usize,
    mut total: usize,
) -> Result<Environment, Error> {
    let name = journal_name();
    if rows.len() > MAX_ROWS.saturating_sub(previous) {
        return Err(Error::Limit);
    }
    let mut payloads = Vec::new();
    let mut remaining = MAX_STEPS;
    for row in rows {
        validate_with(env, row, &mut remaining)?;
        let payload = codec::encode(row)?;
        total = total.checked_add(payload.len()).ok_or(Error::Limit)?;
        if total > MAX_JOURNAL_BYTES {
            return Err(Error::Limit);
        }
        payloads.push(payload);
    }
    if payloads.is_empty() {
        return Ok(env.clone());
    }
    let mut next = if env.extension(&name).is_none() {
        env.register_extension(descriptor())
            .map_err(|_| Error::Malformed)?
    } else {
        env.clone()
    };
    for payload in payloads {
        next = next
            .push_extension_entry(&name, payload)
            .map_err(|_| Error::Malformed)?;
    }
    Ok(next)
}

/// Validate the complete journal before presenting any rows. A projected view
/// omits targets that are themselves hidden, but cannot silently discard a
/// visible theorem's pattern just because one of its symbols is unavailable.
pub fn read(env: &Environment) -> Result<Vec<GrindPattern>, Error> {
    Ok(Rows::read(env)?.iter().cloned().collect())
}

/// The rows that [`read`] presents. Copies share them.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Rows {
    /// By their places in the journal.
    visible: OrdMap<usize, Arc<GrindPattern>>,
    /// How many rows the journal has, visible or not.
    read: usize,
    /// What is left after reading them.
    budget: ReadBudget,
}

thread_local! {
    static ROWS: Memos<Rows, 1> = const { [RefCell::new(JournalMemo::new())] };
}

/// What this thread has kept, for the threads that call the result ([`crate::warm`]).
pub(crate) fn hand_over() -> crate::warm::Installer {
    journal_memo::hand_over(&ROWS)
}

impl Rows {
    /// A file registers a row or two at a time, so this goes on from what the thread has read.
    pub fn read(env: &Environment) -> Result<Self, Error> {
        let journal = journal_name();
        if let Some(rows) = ROWS.with(|[memo]| memo.borrow_mut().get(env, &[&journal])) {
            return Ok(rows);
        }
        let earlier = ROWS.with(|[memo]| memo.borrow().prefix(env, [&journal]));
        let (mut hidden, mut rows) = match earlier {
            Some(earlier) => (earlier.hidden, earlier.table),
            None => Default::default(),
        };
        let start = rows.read;
        let Self {
            visible,
            read,
            budget,
        } = &mut rows;
        read_entries(env, start, budget, &mut |place, row| {
            *read = place + 1;
            match row {
                Ok(row) => {
                    visible.insert(place, Arc::new(row));
                }
                Err(declaration) => {
                    Arc::make_mut(&mut hidden).insert(declaration);
                }
            }
        })?;
        ROWS.with(|[memo]| memo.borrow_mut().set(env, hidden, rows.clone()));
        Ok(rows)
    }

    pub fn iter(&self) -> impl Iterator<Item = &GrindPattern> {
        self.visible.values().map(AsRef::as_ref)
    }

    /// The rows after those of `earlier`, if these begin with those.
    pub fn after<'a>(&'a self, earlier: &'a Self) -> Option<Vec<&'a GrindPattern>> {
        let changes = self.visible.changes(&earlier.visible);
        changes
            .map(|(place, before, now)| {
                now.filter(|_| before.is_none() && *place >= earlier.read)
                    .map(AsRef::as_ref)
            })
            .collect()
    }
}

/// `seen` learns the place of each row, and the row, or its declaration if that is not visible.
fn read_entries(
    env: &Environment,
    start: usize,
    budget: &mut ReadBudget,
    seen: &mut dyn FnMut(usize, Result<GrindPattern, Name>),
) -> Result<(), Error> {
    let name = journal_name();
    let Some(extension) = env.extension(&name) else {
        return Ok(());
    };
    if extension.descriptor != descriptor() {
        return Err(Error::Malformed);
    }
    if extension.len() > MAX_ROWS {
        return Err(Error::Limit);
    }
    let entries = env.metadata_validation_entries(&name).enumerate();
    for (place, (entry, validation)) in entries.skip(start) {
        budget.bytes = budget
            .bytes
            .checked_add(entry.payload.len())
            .ok_or(Error::Limit)?;
        if budget.bytes > MAX_JOURNAL_BYTES {
            return Err(Error::Limit);
        }
        let row = codec::decode(&entry.payload)?;
        validate_with(validation, &row, &mut budget.remaining)?;
        if env.contains(&row.declaration) {
            validate_with(env, &row, &mut budget.remaining)?;
            seen(place, Ok(row));
        } else {
            seen(place, Err(row.declaration));
        }
    }
    Ok(())
}
