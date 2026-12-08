//! §16.3 — Canonical versioned `ProofStateSnapshot` codec (`FLNSNP01`),
//! stack-safe iterative `Expr`/`Level`/`Name`/`KVMap` encoding, FIPS 180-4
//! SHA-256 / RFC 2104 HMAC-SHA256 primitives, and O(1)-fork [`SnapshotStore`].

use std::collections::BTreeMap;
use std::fmt;
use std::sync::Arc;

use fln_core::expr::{BinderInfo, Expr, ExprNode, FVarId, Literal, MVarId, NatLit};
use fln_core::level::{LMVarId, Level, LevelView};
use fln_core::name::{LeafView, Name};
use fln_core::options::{DataValue, KVMap, SyntaxHandle};

use crate::{Goal, Hypothesis, ProofStateSnapshot};

/// Magic header for canonical Envoy snapshot wire frames (`FLNSNP01`).
pub const SNAPSHOT_WIRE_MAGIC: &[u8; 8] = b"FLNSNP01";
/// Current canonical Envoy snapshot wire version.
pub const SNAPSHOT_CODEC_VERSION: u32 = 1;

/// Explicit resource bounds governing snapshot decoding, traversal, and
/// mission orchestration (FL-INV-07).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct McpLimits {
    pub max_bytes: usize,
    pub max_goals: usize,
    pub max_hypotheses_per_goal: usize,
    pub max_expr_nodes: usize,
    pub max_level_nodes: usize,
    pub max_mvar_assignments: usize,
    pub max_options: usize,
    pub max_steps: u64,
}

impl Default for McpLimits {
    fn default() -> Self {
        Self {
            max_bytes: 32 * 1024 * 1024,
            max_goals: 16_384,
            max_hypotheses_per_goal: 65_536,
            max_expr_nodes: 2_000_000,
            max_level_nodes: 524_288,
            max_mvar_assignments: 65_536,
            max_options: 4_096,
            max_steps: 4_000_000,
        }
    }
}

/// Typed non-answer reason for Envoy operations (FL-INV-07).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum McpInconclusive {
    Cancelled,
    ByteLimit,
    GoalLimit,
    HypothesisLimit,
    ExprNodeLimit,
    LevelNodeLimit,
    MVarLimit,
    OptionLimit,
    BudgetExceeded,
    StepLimit,
}

impl fmt::Display for McpInconclusive {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Cancelled => write!(f, "cancelled"),
            Self::ByteLimit => write!(f, "byte limit exceeded"),
            Self::GoalLimit => write!(f, "goal limit exceeded"),
            Self::HypothesisLimit => write!(f, "hypothesis limit exceeded"),
            Self::ExprNodeLimit => write!(f, "expression node limit exceeded"),
            Self::LevelNodeLimit => write!(f, "universe level node limit exceeded"),
            Self::MVarLimit => write!(f, "metavariable assignment limit exceeded"),
            Self::OptionLimit => write!(f, "option limit exceeded"),
            Self::BudgetExceeded => write!(f, "tool budget exceeded"),
            Self::StepLimit => write!(f, "step limit exceeded"),
        }
    }
}

/// Typed Envoy errors separating malformed/unauthorized/conflicted states from
/// resource/cancellation stops (FL-INV-07).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum McpError {
    UnsupportedVersion(u32),
    Encoding(&'static str),
    HashMismatch {
        expected: [u8; 32],
        actual: [u8; 32],
    },
    UnknownSnapshot(u64),
    Unauthorized(String),
    WriteToolsDisabled,
    PreconditionFailed(String),
    Conflict(Vec<String>),
    Inconclusive(McpInconclusive),
}

impl From<McpInconclusive> for McpError {
    fn from(value: McpInconclusive) -> Self {
        Self::Inconclusive(value)
    }
}

impl fmt::Display for McpError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedVersion(v) => write!(f, "unsupported snapshot codec version {v}"),
            Self::Encoding(msg) => write!(f, "malformed snapshot encoding: {msg}"),
            Self::HashMismatch { .. } => write!(f, "snapshot SHA-256 checksum mismatch"),
            Self::UnknownSnapshot(id) => write!(f, "unknown proof-state snapshot {id}"),
            Self::Unauthorized(msg) => write!(f, "unauthorized capability: {msg}"),
            Self::WriteToolsDisabled => write!(f, "write-to-file MCP tools are disabled"),
            Self::PreconditionFailed(msg) => write!(f, "precondition failed: {msg}"),
            Self::Conflict(conflicts) => {
                write!(f, "orchestration conflict ({} conflicts)", conflicts.len())
            }
            Self::Inconclusive(reason) => write!(f, "envoy operation inconclusive: {reason}"),
        }
    }
}

/// Full resumable §16.3 proof-state snapshot envelope carrying goals, local
/// contexts, metavariable assignments, options, environment logical root,
/// journal position, schema version, epoch, and lineage parent.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SnapshotEnvelope {
    pub schema_version: u32,
    pub epoch: u64,
    pub parent_snapshot_id: Option<u64>,
    pub snapshot: ProofStateSnapshot,
    pub metavar_assignments: BTreeMap<Name, Expr>,
    pub options: KVMap,
}

impl SnapshotEnvelope {
    pub fn from_snapshot(snapshot: ProofStateSnapshot, epoch: u64) -> Self {
        Self {
            schema_version: SNAPSHOT_CODEC_VERSION,
            epoch,
            parent_snapshot_id: None,
            snapshot,
            metavar_assignments: BTreeMap::new(),
            options: KVMap::new(),
        }
    }

    /// Canonical SHA-256 content hash over the encoded envelope.
    pub fn content_hash(&self) -> [u8; 32] {
        let bytes = encode_snapshot_envelope(self);
        sha256(&bytes)
    }
}

/// A structurally shared entry inside [`SnapshotStore`].
#[derive(Debug, Clone)]
pub struct StoredSnapshot {
    pub envelope: Arc<SnapshotEnvelope>,
    pub content_hash: [u8; 32],
}

/// O(1)-fork persistent snapshot store backing Envoy search trees and
/// transactional multi-agent orchestration (§16.3).
///
/// Forking a branch clones only an `Arc` handle to the parent snapshot (or
/// creates a child pointing to `parent_snapshot_id` sharing untouched `Expr`
/// `Arc` subtrees), and `rollback_to` prunes speculative descendants cleanly
/// without disturbing ancestors or unrelated branches.
#[derive(Debug, Clone)]
pub struct SnapshotStore {
    next_id: u64,
    entries: BTreeMap<u64, StoredSnapshot>,
}

impl Default for SnapshotStore {
    fn default() -> Self {
        Self::new()
    }
}

impl SnapshotStore {
    pub fn new() -> Self {
        Self {
            next_id: 1,
            entries: BTreeMap::new(),
        }
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn get(&self, id: u64) -> Option<&StoredSnapshot> {
        self.entries.get(&id)
    }

    /// Insert a root snapshot envelope, assigning a fresh monotonic `snapshot_id`
    /// if `envelope.snapshot.snapshot_id == 0` (or preserving an explicit non-zero
    /// ID if unused). Rejects dangling or self-referential `parent_snapshot_id`.
    pub fn insert_root(&mut self, mut envelope: SnapshotEnvelope) -> Result<u64, McpError> {
        let id = if envelope.snapshot.snapshot_id == 0 {
            let assigned = self.next_id;
            if self.entries.contains_key(&assigned) {
                return Err(McpError::PreconditionFailed(
                    "snapshot id space exhausted".to_owned(),
                ));
            }
            self.next_id = self.next_id.saturating_add(1);
            envelope.snapshot.snapshot_id = assigned;
            assigned
        } else {
            let requested = envelope.snapshot.snapshot_id;
            if self.entries.contains_key(&requested) {
                return Err(McpError::PreconditionFailed(format!(
                    "snapshot id {requested} already exists"
                )));
            }
            self.next_id = self.next_id.max(requested.saturating_add(1));
            requested
        };
        if let Some(pid) = envelope.parent_snapshot_id
            && (pid == id || !self.entries.contains_key(&pid))
        {
            return Err(McpError::PreconditionFailed(format!(
                "invalid parent_snapshot_id {pid} for snapshot {id}"
            )));
        }
        let content_hash = envelope.content_hash();
        self.entries.insert(
            id,
            StoredSnapshot {
                envelope: Arc::new(envelope),
                content_hash,
            },
        );
        Ok(id)
    }

    /// O(1) structural fork of `parent_id`: allocates a child snapshot sharing
    /// the parent's `Expr` DAG subtrees and advancing `journal_position` if
    /// mutated by `mutate`. Store identity fields (`snapshot_id`, `parent_snapshot_id`)
    /// are pinned after `mutate` so closures cannot corrupt store lineage.
    pub fn fork<F>(&mut self, parent_id: u64, mutate: F) -> Result<u64, McpError>
    where
        F: FnOnce(&mut SnapshotEnvelope),
    {
        let parent = self
            .entries
            .get(&parent_id)
            .ok_or(McpError::UnknownSnapshot(parent_id))?
            .envelope
            .clone();

        let child_id = self.next_id;
        if self.entries.contains_key(&child_id) {
            return Err(McpError::PreconditionFailed(
                "snapshot id space exhausted".to_owned(),
            ));
        }
        self.next_id = self.next_id.saturating_add(1);

        let mut child = (*parent).clone();
        child.parent_snapshot_id = Some(parent_id);
        child.snapshot.snapshot_id = child_id;
        mutate(&mut child);
        // Re-pin lineage invariants after user mutation closure.
        child.parent_snapshot_id = Some(parent_id);
        child.snapshot.snapshot_id = child_id;
        let content_hash = child.content_hash();

        self.entries.insert(
            child_id,
            StoredSnapshot {
                envelope: Arc::new(child),
                content_hash,
            },
        );
        Ok(child_id)
    }

    /// Return the ancestor lineage from the root down to `snapshot_id`.
    pub fn lineage(&self, snapshot_id: u64) -> Result<Vec<u64>, McpError> {
        if !self.entries.contains_key(&snapshot_id) {
            return Err(McpError::UnknownSnapshot(snapshot_id));
        }
        let mut chain = Vec::new();
        let mut cur = Some(snapshot_id);
        let mut guard = 0usize;
        while let Some(id) = cur {
            guard += 1;
            if guard > self.entries.len().saturating_add(1) {
                return Err(McpError::Encoding("cycle in snapshot lineage"));
            }
            chain.push(id);
            cur = self
                .entries
                .get(&id)
                .and_then(|e| e.envelope.parent_snapshot_id);
        }
        chain.reverse();
        Ok(chain)
    }

    /// Remove all strict descendants of `target_id`, restoring `target_id` as
    /// a leaf rollback point. Returns the number of pruned descendant snapshots.
    pub fn rollback_descendants(&mut self, target_id: u64) -> Result<usize, McpError> {
        if !self.entries.contains_key(&target_id) {
            return Err(McpError::UnknownSnapshot(target_id));
        }
        let mut to_remove = Vec::new();
        for &id in self.entries.keys() {
            if id == target_id {
                continue;
            }
            if let Ok(chain) = self.lineage(id)
                && chain.contains(&target_id)
            {
                to_remove.push(id);
            }
        }
        let removed = to_remove.len();
        for id in to_remove {
            self.entries.remove(&id);
        }
        Ok(removed)
    }

    /// Remove `root_id` and all of its descendants without disturbing sibling
    /// branches that share an ancestor with `root_id`.
    pub fn prune_subtree(&mut self, root_id: u64) -> Result<usize, McpError> {
        if !self.entries.contains_key(&root_id) {
            return Err(McpError::UnknownSnapshot(root_id));
        }
        let mut removed = self.rollback_descendants(root_id)?;
        if self.entries.remove(&root_id).is_some() {
            removed += 1;
        }
        Ok(removed)
    }
}

// ---------------------------------------------------------------------------
// Canonical `FLNSNP01` wire codec (stack-safe iterative Expr/Level/Name)
// ---------------------------------------------------------------------------

/// Encode a bare [`ProofStateSnapshot`] by wrapping it in a default-epoch
/// [`SnapshotEnvelope`].
pub fn encode_snapshot(snapshot: &ProofStateSnapshot) -> Vec<u8> {
    encode_snapshot_envelope(&SnapshotEnvelope::from_snapshot(snapshot.clone(), 0))
}

/// Decode a bare [`ProofStateSnapshot`] from canonical `FLNSNP01` bytes.
pub fn decode_snapshot(bytes: &[u8], limits: McpLimits) -> Result<ProofStateSnapshot, McpError> {
    Ok(decode_snapshot_envelope(bytes, limits)?.snapshot)
}

/// Encode a full [`SnapshotEnvelope`] into canonical `FLNSNP01` wire bytes
/// sealed with a trailing 32-byte SHA-256 integrity tag.
pub fn encode_snapshot_envelope(env: &SnapshotEnvelope) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(SNAPSHOT_WIRE_MAGIC);
    out.extend_from_slice(&env.schema_version.to_le_bytes());
    out.extend_from_slice(&env.epoch.to_le_bytes());
    match env.parent_snapshot_id {
        Some(pid) => {
            out.push(1);
            out.extend_from_slice(&pid.to_le_bytes());
        }
        None => out.push(0),
    }

    // ProofStateSnapshot core fields.
    out.extend_from_slice(&env.snapshot.snapshot_id.to_le_bytes());
    out.extend_from_slice(&env.snapshot.env_root);
    out.extend_from_slice(&env.snapshot.journal_position.to_le_bytes());
    out.extend_from_slice(&(env.snapshot.goals.len() as u64).to_le_bytes());
    for goal in &env.snapshot.goals {
        out.extend_from_slice(&goal.index.to_le_bytes());
        write_expr(&mut out, &goal.target);
        out.extend_from_slice(&(goal.hypotheses.len() as u64).to_le_bytes());
        for hyp in &goal.hypotheses {
            write_name(&mut out, &hyp.name);
            write_expr(&mut out, &hyp.ty);
            match &hyp.value {
                Some(val) => {
                    out.push(1);
                    write_expr(&mut out, val);
                }
                None => out.push(0),
            }
        }
        match &goal.tag {
            Some(tag) => {
                out.push(1);
                write_str(&mut out, tag);
            }
            None => out.push(0),
        }
    }

    // Metavariable assignments (deterministic BTreeMap key order).
    out.extend_from_slice(&(env.metavar_assignments.len() as u64).to_le_bytes());
    for (name, expr) in &env.metavar_assignments {
        write_name(&mut out, name);
        write_expr(&mut out, expr);
    }

    // Options KVMap (preserves exact Lean association-list entries).
    write_kvmap(&mut out, &env.options);

    // Trailing SHA-256 integrity seal over full body.
    let checksum = sha256(&out);
    out.extend_from_slice(&checksum);
    out
}

/// Verify SHA-256 integrity and decode a canonical `FLNSNP01`
/// [`SnapshotEnvelope`] under explicit [`McpLimits`] (FL-INV-07).
pub fn decode_snapshot_envelope(
    bytes: &[u8],
    limits: McpLimits,
) -> Result<SnapshotEnvelope, McpError> {
    if bytes.len() > limits.max_bytes {
        return Err(McpInconclusive::ByteLimit.into());
    }
    if bytes.len() < 32 {
        return Err(McpError::Encoding("truncated snapshot checksum"));
    }
    let split = bytes.len() - 32;
    let (body, tail) = bytes.split_at(split);
    let mut expected = [0u8; 32];
    expected.copy_from_slice(tail);
    let actual = sha256(body);
    if actual != expected {
        return Err(McpError::HashMismatch { expected, actual });
    }

    let mut r = ByteReader::new(body, limits);
    let magic = r.take(8)?;
    if magic != SNAPSHOT_WIRE_MAGIC {
        return Err(McpError::Encoding("bad snapshot magic"));
    }
    let schema_version = r.u32()?;
    if schema_version != SNAPSHOT_CODEC_VERSION {
        return Err(McpError::UnsupportedVersion(schema_version));
    }
    let epoch = r.u64()?;
    let parent_snapshot_id = if r.bool()? { Some(r.u64()?) } else { None };

    let snapshot_id = r.u64()?;
    let env_root_slice = r.take(32)?;
    let mut env_root = [0u8; 32];
    env_root.copy_from_slice(env_root_slice);
    let journal_position = r.u64()?;

    let goal_count = usize::try_from(r.u64()?).map_err(|_| McpInconclusive::GoalLimit)?;
    if goal_count > limits.max_goals {
        return Err(McpInconclusive::GoalLimit.into());
    }
    let mut goals = Vec::with_capacity(goal_count.min(256));
    for _ in 0..goal_count {
        let index = r.u32()?;
        let target = read_expr(&mut r)?;
        let hyp_count = usize::try_from(r.u64()?).map_err(|_| McpInconclusive::HypothesisLimit)?;
        if hyp_count > limits.max_hypotheses_per_goal {
            return Err(McpInconclusive::HypothesisLimit.into());
        }
        let mut hypotheses = Vec::with_capacity(hyp_count.min(256));
        for _ in 0..hyp_count {
            let name = read_name(&mut r)?;
            let ty = read_expr(&mut r)?;
            let value = if r.bool()? {
                Some(read_expr(&mut r)?)
            } else {
                None
            };
            hypotheses.push(Hypothesis { name, ty, value });
        }
        let tag = if r.bool()? {
            Some(r.str()?.to_owned())
        } else {
            None
        };
        goals.push(Goal {
            index,
            target,
            hypotheses,
            tag,
        });
    }

    let mvar_count = usize::try_from(r.u64()?).map_err(|_| McpInconclusive::MVarLimit)?;
    if mvar_count > limits.max_mvar_assignments {
        return Err(McpInconclusive::MVarLimit.into());
    }
    let mut metavar_assignments = BTreeMap::new();
    for _ in 0..mvar_count {
        let name = read_name(&mut r)?;
        let expr = read_expr(&mut r)?;
        if metavar_assignments.insert(name, expr).is_some() {
            return Err(McpError::Encoding(
                "duplicate metavariable assignment key in snapshot",
            ));
        }
    }

    let options = read_kvmap(&mut r)?;
    if !r.is_eof() {
        return Err(McpError::Encoding("trailing bytes in snapshot body"));
    }

    Ok(SnapshotEnvelope {
        schema_version,
        epoch,
        parent_snapshot_id,
        snapshot: ProofStateSnapshot {
            snapshot_id,
            goals,
            env_root,
            journal_position,
        },
        metavar_assignments,
        options,
    })
}

// ---------------------------------------------------------------------------
// Stack-safe iterative codecs for Name, Level, KVMap, and Expr
// ---------------------------------------------------------------------------

pub(crate) fn write_str(out: &mut Vec<u8>, s: &str) {
    out.extend_from_slice(&(s.len() as u64).to_le_bytes());
    out.extend_from_slice(s.as_bytes());
}

pub(crate) fn write_name(out: &mut Vec<u8>, name: &Name) {
    enum Comp {
        Str(String),
        Num { val: u64, overflowed: bool },
    }
    let mut parts = Vec::new();
    let mut cur = name.clone();
    while !cur.is_anonymous() {
        match cur.leaf_view() {
            LeafView::Anonymous => break,
            LeafView::Str(s) => parts.push(Comp::Str(s.to_owned())),
            LeafView::Num(n) => parts.push(Comp::Num {
                val: n,
                overflowed: cur.component_overflowed(),
            }),
        }
        cur = cur.parent();
    }
    parts.reverse();
    out.extend_from_slice(&(parts.len() as u32).to_le_bytes());
    for part in parts {
        match part {
            Comp::Str(s) => {
                out.push(0);
                write_str(out, &s);
            }
            Comp::Num { val, overflowed } => {
                out.push(if overflowed { 2 } else { 1 });
                out.extend_from_slice(&val.to_le_bytes());
            }
        }
    }
}

fn read_name(r: &mut ByteReader<'_>) -> Result<Name, McpError> {
    let count = r.u32()? as usize;
    if count > 4096 {
        return Err(McpError::Encoding("excessive Name component depth"));
    }
    let mut name = Name::anonymous();
    for _ in 0..count {
        match r.u8()? {
            0 => {
                let s = r.str()?;
                name = Name::str(name, s);
            }
            1 => {
                let n = r.u64()?;
                name = Name::num(name, n);
            }
            2 => {
                let n = r.u64()?;
                name = Name::num_overflowing(name, n);
            }
            _ => return Err(McpError::Encoding("invalid Name component tag")),
        }
    }
    Ok(name)
}

fn write_kvmap(out: &mut Vec<u8>, kv: &KVMap) {
    let entries = kv.entries();
    out.extend_from_slice(&(entries.len() as u64).to_le_bytes());
    for (k, v) in entries {
        write_name(out, k);
        match v {
            DataValue::OfString(s) => {
                out.push(0);
                write_str(out, s);
            }
            DataValue::OfBool(b) => {
                out.push(1);
                out.push(u8::from(*b));
            }
            DataValue::OfName(n) => {
                out.push(2);
                write_name(out, n);
            }
            DataValue::OfNat(n) => {
                out.push(3);
                out.extend_from_slice(&n.to_le_bytes());
            }
            DataValue::OfInt(i) => {
                out.push(4);
                out.extend_from_slice(&i.to_le_bytes());
            }
            DataValue::OfSyntax(h) => {
                out.push(5);
                out.extend_from_slice(&h.0.to_le_bytes());
            }
        }
    }
}

fn read_kvmap(r: &mut ByteReader<'_>) -> Result<KVMap, McpError> {
    let count = usize::try_from(r.u64()?).map_err(|_| McpInconclusive::OptionLimit)?;
    if count > r.limits.max_options {
        return Err(McpInconclusive::OptionLimit.into());
    }
    let mut entries = Vec::with_capacity(count.min(256));
    for _ in 0..count {
        let key = read_name(r)?;
        let val = match r.u8()? {
            0 => DataValue::OfString(r.str()?.to_owned()),
            1 => DataValue::OfBool(r.bool()?),
            2 => DataValue::OfName(read_name(r)?),
            3 => DataValue::OfNat(r.u64()?),
            4 => DataValue::OfInt(r.i64()?),
            5 => DataValue::OfSyntax(SyntaxHandle(r.u64()?)),
            _ => return Err(McpError::Encoding("invalid DataValue tag")),
        };
        entries.push((key, val));
    }
    Ok(KVMap::from_entries(entries))
}

/// Iterative pre-order encoding of `Level` (stack-safe on arbitrary depth).
fn write_level(out: &mut Vec<u8>, root: &Level) {
    let mut stack: Vec<&Level> = vec![root];
    while let Some(lvl) = stack.pop() {
        match lvl.view() {
            LevelView::Zero => out.push(0),
            LevelView::Succ(inner) => {
                out.push(1);
                stack.push(inner);
            }
            LevelView::Max(u, v) => {
                out.push(2);
                stack.push(v);
                stack.push(u);
            }
            LevelView::IMax(u, v) => {
                out.push(3);
                stack.push(v);
                stack.push(u);
            }
            LevelView::Param(name) => {
                out.push(4);
                write_name(out, name);
            }
            LevelView::MVar(id) => {
                out.push(5);
                write_name(out, &id.0);
            }
        }
    }
}

/// Iterative decoder for pre-order `Level` under `max_level_nodes`.
fn read_level(r: &mut ByteReader<'_>) -> Result<Level, McpError> {
    enum Task {
        Read,
        BuildSucc,
        BuildMax,
        BuildIMax,
    }
    let mut tasks = vec![Task::Read];
    let mut vals: Vec<Level> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Read => {
                r.tick_level_node()?;
                match r.u8()? {
                    0 => vals.push(Level::zero()),
                    1 => {
                        tasks.push(Task::BuildSucc);
                        tasks.push(Task::Read);
                    }
                    2 => {
                        tasks.push(Task::BuildMax);
                        tasks.push(Task::Read);
                        tasks.push(Task::Read);
                    }
                    3 => {
                        tasks.push(Task::BuildIMax);
                        tasks.push(Task::Read);
                        tasks.push(Task::Read);
                    }
                    4 => vals.push(Level::param(read_name(r)?)),
                    5 => vals.push(Level::mvar(LMVarId(read_name(r)?))),
                    _ => return Err(McpError::Encoding("invalid Level tag")),
                }
            }
            Task::BuildSucc => {
                let inner = vals
                    .pop()
                    .ok_or(McpError::Encoding("level stack underflow"))?;
                let built = inner
                    .succ()
                    .map_err(|_| McpError::Encoding("level depth overflow"))?;
                vals.push(built);
            }
            Task::BuildMax => {
                let v = vals
                    .pop()
                    .ok_or(McpError::Encoding("level stack underflow"))?;
                let u = vals
                    .pop()
                    .ok_or(McpError::Encoding("level stack underflow"))?;
                let built =
                    Level::max(u, v).map_err(|_| McpError::Encoding("level depth overflow"))?;
                vals.push(built);
            }
            Task::BuildIMax => {
                let v = vals
                    .pop()
                    .ok_or(McpError::Encoding("level stack underflow"))?;
                let u = vals
                    .pop()
                    .ok_or(McpError::Encoding("level stack underflow"))?;
                let built =
                    Level::imax(u, v).map_err(|_| McpError::Encoding("level depth overflow"))?;
                vals.push(built);
            }
        }
    }
    vals.pop()
        .ok_or(McpError::Encoding("missing decoded Level"))
}

fn binder_info_tag(bi: BinderInfo) -> u8 {
    match bi {
        BinderInfo::Default => 0,
        BinderInfo::Implicit => 1,
        BinderInfo::StrictImplicit => 2,
        BinderInfo::InstImplicit => 3,
    }
}

fn binder_info_from_tag(tag: u8) -> Option<BinderInfo> {
    match tag {
        0 => Some(BinderInfo::Default),
        1 => Some(BinderInfo::Implicit),
        2 => Some(BinderInfo::StrictImplicit),
        3 => Some(BinderInfo::InstImplicit),
        _ => None,
    }
}

/// Iterative pre-order encoding of `Expr` across all 12 `ExprNode` variants.
pub(crate) fn write_expr(out: &mut Vec<u8>, root: &Expr) {
    let mut stack: Vec<&Expr> = vec![root];
    while let Some(expr) = stack.pop() {
        match expr.node() {
            ExprNode::BVar { idx } => {
                out.push(0);
                out.extend_from_slice(&idx.to_le_bytes());
            }
            ExprNode::FVar { id } => {
                out.push(1);
                write_name(out, &id.0);
            }
            ExprNode::MVar { id } => {
                out.push(2);
                write_name(out, &id.0);
            }
            ExprNode::Sort { level } => {
                out.push(3);
                write_level(out, level);
            }
            ExprNode::Const { name, levels } => {
                out.push(4);
                write_name(out, name);
                out.extend_from_slice(&(levels.len() as u32).to_le_bytes());
                for lvl in levels {
                    write_level(out, lvl);
                }
            }
            ExprNode::App { f, a } => {
                out.push(5);
                stack.push(a);
                stack.push(f);
            }
            ExprNode::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                out.push(6);
                write_name(out, binder_name);
                out.push(binder_info_tag(*binder_info));
                stack.push(body);
                stack.push(binder_type);
            }
            ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                out.push(7);
                write_name(out, binder_name);
                out.push(binder_info_tag(*binder_info));
                stack.push(body);
                stack.push(binder_type);
            }
            ExprNode::LetE {
                decl_name,
                type_,
                value,
                body,
                non_dep,
            } => {
                out.push(8);
                write_name(out, decl_name);
                out.push(u8::from(*non_dep));
                stack.push(body);
                stack.push(value);
                stack.push(type_);
            }
            ExprNode::Lit { literal } => {
                out.push(9);
                match literal {
                    Literal::Nat(nat) => {
                        out.push(0);
                        let limbs = nat.limbs_le();
                        out.extend_from_slice(&(limbs.len() as u32).to_le_bytes());
                        for &limb in limbs {
                            out.extend_from_slice(&limb.to_le_bytes());
                        }
                    }
                    Literal::Str(s) => {
                        out.push(1);
                        write_str(out, s);
                    }
                }
            }
            ExprNode::MData { data, expr: inner } => {
                out.push(10);
                write_kvmap(out, data);
                stack.push(inner);
            }
            ExprNode::Proj {
                struct_name,
                idx,
                expr: inner,
            } => {
                out.push(11);
                write_name(out, struct_name);
                out.extend_from_slice(&idx.to_le_bytes());
                stack.push(inner);
            }
        }
    }
}

/// Iterative decoder for pre-order `Expr` under `max_expr_nodes`.
fn read_expr(r: &mut ByteReader<'_>) -> Result<Expr, McpError> {
    enum Task {
        Read,
        BuildApp,
        BuildLam(Name, BinderInfo),
        BuildForall(Name, BinderInfo),
        BuildLet(Name, bool),
        BuildMData(KVMap),
        BuildProj(Name, u64),
    }

    let mut tasks = vec![Task::Read];
    let mut vals: Vec<Expr> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Read => {
                r.tick_expr_node()?;
                match r.u8()? {
                    0 => {
                        let idx = r.u32()?;
                        let e = Expr::bvar(idx)
                            .map_err(|_| McpError::Encoding("bvar index overflow"))?;
                        vals.push(e);
                    }
                    1 => vals.push(Expr::fvar(FVarId(read_name(r)?))),
                    2 => vals.push(Expr::mvar(MVarId(read_name(r)?))),
                    3 => vals.push(Expr::sort(read_level(r)?)),
                    4 => {
                        let name = read_name(r)?;
                        let lvl_count = r.u32()? as usize;
                        if lvl_count > r.limits.max_level_nodes {
                            return Err(McpInconclusive::LevelNodeLimit.into());
                        }
                        let mut levels = Vec::with_capacity(lvl_count.min(64));
                        for _ in 0..lvl_count {
                            levels.push(read_level(r)?);
                        }
                        vals.push(Expr::const_(name, levels));
                    }
                    5 => {
                        tasks.push(Task::BuildApp);
                        tasks.push(Task::Read);
                        tasks.push(Task::Read);
                    }
                    6 => {
                        let binder_name = read_name(r)?;
                        let binder_info = binder_info_from_tag(r.u8()?)
                            .ok_or(McpError::Encoding("invalid BinderInfo tag"))?;
                        tasks.push(Task::BuildLam(binder_name, binder_info));
                        tasks.push(Task::Read);
                        tasks.push(Task::Read);
                    }
                    7 => {
                        let binder_name = read_name(r)?;
                        let binder_info = binder_info_from_tag(r.u8()?)
                            .ok_or(McpError::Encoding("invalid BinderInfo tag"))?;
                        tasks.push(Task::BuildForall(binder_name, binder_info));
                        tasks.push(Task::Read);
                        tasks.push(Task::Read);
                    }
                    8 => {
                        let decl_name = read_name(r)?;
                        let non_dep = r.bool()?;
                        tasks.push(Task::BuildLet(decl_name, non_dep));
                        tasks.push(Task::Read);
                        tasks.push(Task::Read);
                        tasks.push(Task::Read);
                    }
                    9 => match r.u8()? {
                        0 => {
                            let limb_count = r.u32()? as usize;
                            if limb_count > 65_536 {
                                return Err(McpError::Encoding("excessive NatLit limb count"));
                            }
                            let mut limbs = Vec::with_capacity(limb_count.min(256));
                            for _ in 0..limb_count {
                                limbs.push(r.u64()?);
                            }
                            vals.push(Expr::lit(Literal::Nat(NatLit::from_limbs_le(limbs))));
                        }
                        1 => {
                            let s = r.str()?.to_owned();
                            vals.push(Expr::lit(Literal::Str(s)));
                        }
                        _ => return Err(McpError::Encoding("invalid Literal tag")),
                    },
                    10 => {
                        let data = read_kvmap(r)?;
                        tasks.push(Task::BuildMData(data));
                        tasks.push(Task::Read);
                    }
                    11 => {
                        let struct_name = read_name(r)?;
                        let idx = r.u64()?;
                        tasks.push(Task::BuildProj(struct_name, idx));
                        tasks.push(Task::Read);
                    }
                    _ => return Err(McpError::Encoding("invalid ExprNode tag")),
                }
            }
            Task::BuildApp => {
                let a = vals
                    .pop()
                    .ok_or(McpError::Encoding("expr stack underflow"))?;
                let f = vals
                    .pop()
                    .ok_or(McpError::Encoding("expr stack underflow"))?;
                vals.push(Expr::app(f, a));
            }
            Task::BuildLam(name, bi) => {
                let body = vals
                    .pop()
                    .ok_or(McpError::Encoding("expr stack underflow"))?;
                let binder_type = vals
                    .pop()
                    .ok_or(McpError::Encoding("expr stack underflow"))?;
                vals.push(Expr::lam(name, binder_type, body, bi));
            }
            Task::BuildForall(name, bi) => {
                let body = vals
                    .pop()
                    .ok_or(McpError::Encoding("expr stack underflow"))?;
                let binder_type = vals
                    .pop()
                    .ok_or(McpError::Encoding("expr stack underflow"))?;
                vals.push(Expr::forall_e(name, binder_type, body, bi));
            }
            Task::BuildLet(name, non_dep) => {
                let body = vals
                    .pop()
                    .ok_or(McpError::Encoding("expr stack underflow"))?;
                let value = vals
                    .pop()
                    .ok_or(McpError::Encoding("expr stack underflow"))?;
                let type_ = vals
                    .pop()
                    .ok_or(McpError::Encoding("expr stack underflow"))?;
                vals.push(Expr::let_e(name, type_, value, body, non_dep));
            }
            Task::BuildMData(data) => {
                let inner = vals
                    .pop()
                    .ok_or(McpError::Encoding("expr stack underflow"))?;
                vals.push(Expr::mdata(data, inner));
            }
            Task::BuildProj(struct_name, idx) => {
                let inner = vals
                    .pop()
                    .ok_or(McpError::Encoding("expr stack underflow"))?;
                vals.push(Expr::proj(struct_name, idx, inner));
            }
        }
    }
    vals.pop().ok_or(McpError::Encoding("missing decoded Expr"))
}

struct ByteReader<'a> {
    bytes: &'a [u8],
    offset: usize,
    limits: McpLimits,
    expr_nodes: usize,
    level_nodes: usize,
}

impl<'a> ByteReader<'a> {
    fn new(bytes: &'a [u8], limits: McpLimits) -> Self {
        Self {
            bytes,
            offset: 0,
            limits,
            expr_nodes: 0,
            level_nodes: 0,
        }
    }

    fn is_eof(&self) -> bool {
        self.offset == self.bytes.len()
    }

    fn tick_expr_node(&mut self) -> Result<(), McpError> {
        self.expr_nodes = self.expr_nodes.saturating_add(1);
        if self.expr_nodes > self.limits.max_expr_nodes {
            return Err(McpInconclusive::ExprNodeLimit.into());
        }
        Ok(())
    }

    fn tick_level_node(&mut self) -> Result<(), McpError> {
        self.level_nodes = self.level_nodes.saturating_add(1);
        if self.level_nodes > self.limits.max_level_nodes {
            return Err(McpInconclusive::LevelNodeLimit.into());
        }
        Ok(())
    }

    fn take(&mut self, len: usize) -> Result<&'a [u8], McpError> {
        let end = self
            .offset
            .checked_add(len)
            .filter(|&e| e <= self.bytes.len())
            .ok_or(McpError::Encoding("truncated snapshot stream"))?;
        let slice = &self.bytes[self.offset..end];
        self.offset = end;
        Ok(slice)
    }

    fn u8(&mut self) -> Result<u8, McpError> {
        Ok(self.take(1)?[0])
    }

    fn bool(&mut self) -> Result<bool, McpError> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(McpError::Encoding("non-canonical bool")),
        }
    }

    fn u32(&mut self) -> Result<u32, McpError> {
        let raw = self.take(4)?;
        Ok(u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]))
    }

    fn u64(&mut self) -> Result<u64, McpError> {
        let raw = self.take(8)?;
        Ok(u64::from_le_bytes([
            raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7],
        ]))
    }

    fn i64(&mut self) -> Result<i64, McpError> {
        let raw = self.take(8)?;
        Ok(i64::from_le_bytes([
            raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7],
        ]))
    }

    fn str(&mut self) -> Result<&'a str, McpError> {
        let len = usize::try_from(self.u64()?)
            .map_err(|_| McpError::Encoding("string length overflow"))?;
        let raw = self.take(len)?;
        std::str::from_utf8(raw).map_err(|_| McpError::Encoding("invalid UTF-8 string"))
    }
}

// ---------------------------------------------------------------------------
// Self-contained FIPS 180-4 SHA-256 & RFC 2104 HMAC-SHA256 (zero external deps)
// ---------------------------------------------------------------------------

/// Self-contained FIPS 180-4 SHA-256.
pub(crate) fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a_2f98,
        0x7137_4491,
        0xb5c0_fbcf,
        0xe9b5_dba5,
        0x3956_c25b,
        0x59f1_11f1,
        0x923f_82a4,
        0xab1c_5ed5,
        0xd807_aa98,
        0x1283_5b01,
        0x2431_85be,
        0x550c_7dc3,
        0x72be_5d74,
        0x80de_b1fe,
        0x9bdc_06a7,
        0xc19b_f174,
        0xe49b_69c1,
        0xefbe_4786,
        0x0fc1_9dc6,
        0x240c_a1cc,
        0x2de9_2c6f,
        0x4a74_84aa,
        0x5cb0_a9dc,
        0x76f9_88da,
        0x983e_5152,
        0xa831_c66d,
        0xb003_27c8,
        0xbf59_7fc7,
        0xc6e0_0bf3,
        0xd5a7_9147,
        0x06ca_6351,
        0x1429_2967,
        0x27b7_0a85,
        0x2e1b_2138,
        0x4d2c_6dfc,
        0x5338_0d13,
        0x650a_7354,
        0x766a_0abb,
        0x81c2_c92e,
        0x9272_2c85,
        0xa2bf_e8a1,
        0xa81a_664b,
        0xc24b_8b70,
        0xc76c_51a3,
        0xd192_e819,
        0xd699_0624,
        0xf40e_3585,
        0x106a_a070,
        0x19a4_c116,
        0x1e37_6c08,
        0x2748_774c,
        0x34b0_bcb5,
        0x391c_0cb3,
        0x4ed8_aa4a,
        0x5b9c_ca4f,
        0x682e_6ff3,
        0x748f_82ee,
        0x78a5_636f,
        0x84c8_7814,
        0x8cc7_0208,
        0x90be_fffa,
        0xa450_6ceb,
        0xbef9_a3f7,
        0xc671_78f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09_e667,
        0xbb67_ae85,
        0x3c6e_f372,
        0xa54f_f53a,
        0x510e_527f,
        0x9b05_688c,
        0x1f83_d9ab,
        0x5be0_cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity((data.len() + 9 + 63) & !63);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for block in padded.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                block[i * 4],
                block[i * 4 + 1],
                block[i * 4 + 2],
                block[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

/// Self-contained RFC 2104 HMAC-SHA256 for macaroon caveat chaining.
pub(crate) fn hmac_sha256(key: &[u8], msg: &[u8]) -> [u8; 32] {
    let mut block_key = [0u8; 64];
    if key.len() > 64 {
        let hashed = sha256(key);
        block_key[..32].copy_from_slice(&hashed);
    } else {
        block_key[..key.len()].copy_from_slice(key);
    }

    let mut inner = Vec::with_capacity(64 + msg.len());
    for &b in &block_key {
        inner.push(b ^ 0x36);
    }
    inner.extend_from_slice(msg);
    let inner_hash = sha256(&inner);

    let mut outer = Vec::with_capacity(64 + 32);
    for &b in &block_key {
        outer.push(b ^ 0x5c);
    }
    outer.extend_from_slice(&inner_hash);
    sha256(&outer)
}

/// Constant-time 32-byte MAC comparison.
pub(crate) fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(bytes: &[u8; 32]) -> String {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut s = String::with_capacity(64);
        for &b in bytes {
            s.push(HEX[(b >> 4) as usize] as char);
            s.push(HEX[(b & 0x0f) as usize] as char);
        }
        s
    }

    #[test]
    fn hmac_sha256_matches_rfc_4231_test_case_2() {
        // RFC 4231 Test Case 2: Key = "Jefe", Data = "what do ya want for nothing?"
        let mac = hmac_sha256(b"Jefe", b"what do ya want for nothing?");
        assert_eq!(
            hex(&mac),
            "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
        );
    }
}
