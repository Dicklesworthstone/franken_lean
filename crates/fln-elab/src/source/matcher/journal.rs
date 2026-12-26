//! The matcher information of the matchers this engine declares, as the pin's `MatcherInfo`
//! keeps it in `Lean.Meta.Match.Extension` (vendored `Lean/Meta/Match/MatcherInfo.lean:52-147`):
//! how many closure parameters precede the motive, how many discriminants follow it, each
//! alternative's field count (zero for a `Unit` thunk), and where the motive's universe sits
//! among the matcher's universe parameters. The key is the matcher's closed value with its
//! binder names erased, which the pin's `matcherExt` cache compares to share one matcher
//! between alpha-equivalent matches (`mkMatcherAuxDefinition`, Match.lean:1087-1122).
//!
//! It is untrusted elaboration metadata: a matcher is an ordinary definition both checkers
//! admit, and a row only tells the printer and the reducer how to read its applications. It is
//! not written to `.olean` files, so a matcher imported from one has no row.
use super::super::*;
use crate::source::equation_theorems::journal::{
    malformed, nat, pack, read_expr, read_name, read_nat, unpack, write_expr, write_name,
};
use fln_env::extensions::{
    CheckpointSemantics, ExtensionDescriptor, ExtensionEntry, MergeSemantics, PayloadProvenance,
};

use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::Arc;

const MAGIC: &[u8] = b"FLNMTCH\x01";
const MAGIC_BATCH: &[u8] = b"FLNMTCH\x02";
// The original local form is the default (compiled) matcher. Keep its
// bytes stable and distinguish a logical-only matcher in the entry tag.
const MAGIC_UNCOMPILED: &[u8] = b"FLNMTCH\x03";
/// Rows the journal holds; each declared or imported matcher adds one.
pub const MAX_ROWS: usize = 1 << 16;
const MAX_ENTRY_BYTES: usize = 1 << 22;

/// Sentinel key stored on imported `.olean` matcher rows so source-level per-module sharing
/// (`source::matcher`, `Match.lean:1087`) never conflates an imported matcher with a local one.
pub fn imported_key() -> Expr {
    Expr::const_(Name::from_components(["_fln_imported_matcher"]), Vec::new())
}

/// One imported `.olean` matcher's structural parameters (`Lean.Meta.Match.Extension`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImportedRow {
    pub matcher: Name,
    pub num_params: usize,
    pub num_discrs: usize,
    pub alt_fields: Vec<usize>,
    pub u_elim_pos: Option<usize>,
}

fn write_usize(value: usize, out: &mut Vec<u8>) -> Result<(), NatDefinitionElabError> {
    let encoded = u32::try_from(value).map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
    out.extend_from_slice(&encoded.to_le_bytes());
    Ok(())
}

fn read_usize(bytes: &mut &[u8]) -> Result<usize, NatDefinitionElabError> {
    if bytes.len() < 4 {
        return Err(malformed());
    }
    let (head, rest) = bytes.split_at(4);
    *bytes = rest;
    Ok(u32::from_le_bytes([head[0], head[1], head[2], head[3]]) as usize)
}

/// The journal's name.
pub fn journal_name() -> Name {
    Name::from_components(["FrankenLean", "matcherInfo", "v1"])
}

fn descriptor() -> ExtensionDescriptor {
    ExtensionDescriptor {
        name: journal_name(),
        merge: MergeSemantics::AppendOrdered,
        checkpoint: CheckpointSemantics::FullJournal,
        provenance: PayloadProvenance::Understood,
    }
}

/// The journal, which a module's artifacts carry nothing of: the pin's own matcher
/// information lives in `Lean.Meta.Match.Extension`, which this engine does not write.
pub fn supports(candidate: &ExtensionDescriptor) -> bool {
    *candidate == descriptor()
}

/// One matcher, as the pin's `MatcherInfo` describes it.
#[derive(Debug, Clone, PartialEq)]
pub struct Row {
    pub matcher: Name,
    /// `numParams`: the closure parameters before the motive.
    pub num_params: usize,
    /// `numDiscrs`.
    pub num_discrs: usize,
    /// Each alternative's fields; zero is a `Unit → motive …` thunk (`AltParamInfo`).
    pub alt_fields: Vec<usize>,
    /// `uElimPos?`: the motive universe's position among the matcher's universe parameters,
    /// absent when the motive eliminates into `Prop` only.
    pub u_elim_pos: Option<usize>,
    /// `bootstrap.genMatcherCode` at creation time. The pin includes this
    /// in MatcherKey and adds @[inline] only for compiled matchers.
    pub compile: bool,
    /// The closed value, binder names erased. Sharing also requires the same compile flag.
    pub key: Expr,
}

impl Row {
    /// Arguments before the alternatives: parameters, motive, discriminants.
    pub fn prefix(&self) -> usize {
        self.num_params + 1 + self.num_discrs
    }

    /// Arguments up to and including the alternatives.
    pub fn arity(&self) -> usize {
        self.prefix() + self.alt_fields.len()
    }

    /// Whether `owner` may use this matcher again, or a sparse `casesOn` that it uses. The pin
    /// elaborates a theorem's proof apart from the file, so what other proofs declared is not
    /// there to be shared; what a statement declared is.
    pub fn is_shared_with(&self, owner: &Name) -> bool {
        !declared_in_a_proof(&self.matcher) || self.matcher.parent_ref() == Some(owner)
    }

    fn to_expr(&self) -> Expr {
        let mut args = vec![
            nat(self.num_params),
            nat(self.num_discrs),
            nat(self.alt_fields.len()),
        ];
        args.extend(self.alt_fields.iter().map(|&fields| nat(fields)));
        args.push(nat(self.u_elim_pos.map_or(0, |position| position + 1)));
        args.push(self.key.clone());
        pack(args)
    }

    fn from_expr(matcher: Name, expr: &Expr, compile: bool) -> Option<Self> {
        let args = unpack(expr)?;
        let num_params = read_nat(args.first()?)?;
        let num_discrs = read_nat(args.get(1)?)?;
        let alternatives = read_nat(args.get(2)?)?;
        if args.len() != 3 + alternatives + 2 {
            return None;
        }
        let alt_fields = args[3..3 + alternatives]
            .iter()
            .map(read_nat)
            .collect::<Option<Vec<_>>>()?;
        let u_elim_pos = read_nat(&args[3 + alternatives])?.checked_sub(1);
        Some(Self {
            matcher,
            num_params,
            num_discrs,
            alt_fields,
            u_elim_pos,
            compile,
            key: args[4 + alternatives].clone(),
        })
    }
}

/// Append `row` to the environment's journal.
pub fn push(environment: &Environment, row: &Row) -> Result<Environment, NatDefinitionElabError> {
    let mut payload = if row.compile { MAGIC } else { MAGIC_UNCOMPILED }.to_vec();
    write_name(&row.matcher, &mut payload);
    write_expr(&row.to_expr(), &mut payload)?;
    if payload.len() > MAX_ENTRY_BYTES {
        return Err(failure(SourceInferenceError::ResourceLimit));
    }
    let descriptor = descriptor();
    let environment = match environment.extension(&descriptor.name) {
        None => environment
            .register_extension(descriptor.clone())
            .map_err(|_| malformed())?,
        Some(state) if state.descriptor != descriptor => return Err(malformed()),
        Some(state) if state.len() >= MAX_ROWS => {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        Some(_) => environment.clone(),
    };
    environment
        .push_extension_entry(&descriptor.name, payload)
        .map_err(|_| malformed())
}

/// Append a batch of imported `.olean` matcher rows as one compact journal entry.
pub fn push_imported_batch(
    environment: &Environment,
    rows: &[ImportedRow],
) -> Result<Environment, NatDefinitionElabError> {
    if rows.is_empty() {
        return Ok(environment.clone());
    }
    let mut payload = MAGIC_BATCH.to_vec();
    write_usize(rows.len(), &mut payload)?;
    for row in rows {
        write_name(&row.matcher, &mut payload);
        write_usize(row.num_params, &mut payload)?;
        write_usize(row.num_discrs, &mut payload)?;
        write_usize(row.alt_fields.len(), &mut payload)?;
        for &fields in &row.alt_fields {
            write_usize(fields, &mut payload)?;
        }
        write_usize(
            row.u_elim_pos.map_or(0, |pos| pos.saturating_add(1)),
            &mut payload,
        )?;
        if payload.len() > MAX_ENTRY_BYTES {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
    }
    let descriptor = descriptor();
    let environment = match environment.extension(&descriptor.name) {
        None => environment
            .register_extension(descriptor.clone())
            .map_err(|_| malformed())?,
        Some(state) if state.descriptor != descriptor => return Err(malformed()),
        Some(state) if state.len() >= MAX_ROWS => {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        Some(_) => environment.clone(),
    };
    environment
        .push_extension_entry(&descriptor.name, payload)
        .map_err(|_| malformed())
}

/// Every row in journal order.
pub fn read(environment: &Environment) -> Result<Vec<Row>, NatDefinitionElabError> {
    let descriptor = descriptor();
    let Some(state) = environment.extension(&descriptor.name) else {
        return Ok(Vec::new());
    };
    if state.descriptor != descriptor || state.len() > MAX_ROWS {
        return Err(malformed());
    }
    let mut rows = Vec::new();
    let sentinel = imported_key();
    for entry in state.entries() {
        if let Some((mut bytes, compile)) = entry
            .payload
            .strip_prefix(MAGIC)
            .map(|bytes| (bytes, true))
            .or_else(|| {
                entry
                    .payload
                    .strip_prefix(MAGIC_UNCOMPILED)
                    .map(|bytes| (bytes, false))
            })
        {
            let matcher = read_name(&mut bytes)?;
            let expr = read_expr(&mut bytes)?;
            if !bytes.is_empty() {
                return Err(malformed());
            }
            if rows.len() >= MAX_ROWS {
                return Err(failure(SourceInferenceError::ResourceLimit));
            }
            rows.push(Row::from_expr(matcher, &expr, compile).ok_or_else(malformed)?);
        } else if let Some(mut bytes) = entry.payload.strip_prefix(MAGIC_BATCH) {
            let count = read_usize(&mut bytes)?;
            if rows.len().saturating_add(count) > MAX_ROWS {
                return Err(failure(SourceInferenceError::ResourceLimit));
            }
            for _ in 0..count {
                let matcher = read_name(&mut bytes)?;
                let num_params = read_usize(&mut bytes)?;
                let num_discrs = read_usize(&mut bytes)?;
                let alt_count = read_usize(&mut bytes)?;
                if alt_count > MAX_ROWS {
                    return Err(malformed());
                }
                let mut alt_fields = Vec::with_capacity(alt_count);
                for _ in 0..alt_count {
                    alt_fields.push(read_usize(&mut bytes)?);
                }
                let u_elim_pos = read_usize(&mut bytes)?.checked_sub(1);
                rows.push(Row {
                    matcher,
                    num_params,
                    num_discrs,
                    alt_fields,
                    u_elim_pos,
                    // An imported row never participates in local sharing
                    // or suppresses a source compilation prerequisite.
                    compile: true,
                    key: sentinel.clone(),
                });
            }
            if !bytes.is_empty() {
                return Err(malformed());
            }
        } else {
            return Err(malformed());
        }
    }
    Ok(rows)
}

/// Local source-defined matcher rows in journal order, skipping imported
/// `MAGIC_BATCH` rows (which carry `imported_key()` and never participate in
/// local matcher or `_sparseCasesOn_` sharing). Every imported batch entry is
/// still validated once per unique payload allocation (`Arc::as_ptr`) so malformed
/// journals fail identically to [`read`].
pub fn read_local(environment: &Environment) -> Result<Vec<Row>, NatDefinitionElabError> {
    let descriptor = descriptor();
    let Some(state) = environment.extension(&descriptor.name) else {
        return Ok(Vec::new());
    };
    if state.descriptor != descriptor || state.len() > MAX_ROWS {
        return Err(malformed());
    }
    thread_local! {
        static VALIDATED_BATCHES: RefCell<HashMap<(usize, usize), usize>> =
            RefCell::new(HashMap::new());
    }
    let mut rows = Vec::new();
    let mut total_rows = 0usize;
    for entry in state.entries() {
        if let Some((mut bytes, compile)) = entry
            .payload
            .strip_prefix(MAGIC)
            .map(|bytes| (bytes, true))
            .or_else(|| {
                entry
                    .payload
                    .strip_prefix(MAGIC_UNCOMPILED)
                    .map(|bytes| (bytes, false))
            })
        {
            let matcher = read_name(&mut bytes)?;
            let expr = read_expr(&mut bytes)?;
            if !bytes.is_empty() {
                return Err(malformed());
            }
            if total_rows >= MAX_ROWS {
                return Err(failure(SourceInferenceError::ResourceLimit));
            }
            total_rows += 1;
            rows.push(Row::from_expr(matcher, &expr, compile).ok_or_else(malformed)?);
        } else if let Some(mut bytes) = entry.payload.strip_prefix(MAGIC_BATCH) {
            let key = (entry.payload.as_ptr() as usize, entry.payload.len());
            let cached_count = VALIDATED_BATCHES.with(|cell| cell.borrow().get(&key).copied());
            let count = if let Some(count) = cached_count {
                if total_rows.saturating_add(count) > MAX_ROWS {
                    return Err(failure(SourceInferenceError::ResourceLimit));
                }
                count
            } else {
                let count = read_usize(&mut bytes)?;
                if total_rows.saturating_add(count) > MAX_ROWS {
                    return Err(failure(SourceInferenceError::ResourceLimit));
                }
                for _ in 0..count {
                    let _matcher = read_name(&mut bytes)?;
                    let _num_params = read_usize(&mut bytes)?;
                    let _num_discrs = read_usize(&mut bytes)?;
                    let alt_count = read_usize(&mut bytes)?;
                    if alt_count > MAX_ROWS {
                        return Err(malformed());
                    }
                    for _ in 0..alt_count {
                        let _fields = read_usize(&mut bytes)?;
                    }
                    let _u_elim_pos = read_usize(&mut bytes)?;
                }
                if !bytes.is_empty() {
                    return Err(malformed());
                }
                VALIDATED_BATCHES.with(|cell| {
                    let mut map = cell.borrow_mut();
                    if map.len() > 2048 {
                        map.clear();
                    }
                    map.insert(key, count);
                });
                count
            };
            total_rows += count;
        } else {
            return Err(malformed());
        }
    }
    Ok(rows)
}

type IndexCache = Option<([u8; 32], Arc<HashMap<Name, Row>>)>;

thread_local! {
    static INDEX_CACHE: RefCell<IndexCache> = const { RefCell::new(None) };
}

/// Whether `name` has the shape of a matcher's name, `….match_<n>` or a forked child
/// generator's `….match_<p>_<n>`: the cheap test before the journal is read.
pub fn matcher_shaped(name: &Name) -> bool {
    matches!(name.leaf_view(), LeafView::Str(leaf)
    if leaf.strip_prefix("match_").is_some_and(|rest| {
        rest.split('_')
            .all(|part| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit()))
    }))
}

/// Whether a proof declared this matcher: `t.match_1_1`, where a statement or a definition
/// declares `t.match_1`.
pub fn declared_in_a_proof(name: &Name) -> bool {
    matcher_shaped(name)
        && matches!(name.leaf_view(), LeafView::Str(leaf) if leaf.matches('_').count() > 1)
}

/// The matcher that `row` describes, if `journal` is this one and a proof declared the matcher.
/// Only that proof shares it ([`Row::is_shared_with`]), and everybody else asks for a matcher by
/// its name ([`find`]).
pub fn row_subject(journal: &Name, row: &ExtensionEntry) -> Option<Name> {
    if *journal != journal_name() {
        return None;
    }
    let mut bytes = row
        .payload
        .strip_prefix(MAGIC)
        .or_else(|| row.payload.strip_prefix(MAGIC_UNCOMPILED))?;
    read_name(&mut bytes).ok().filter(declared_in_a_proof)
}

/// `matcher`'s row, whether declared in source or imported from `.olean` `MatcherInfo`.
/// Uses a content-digest-keyed thread-local map so lookups stay O(1) across large imports.
pub fn find(
    environment: &Environment,
    matcher: &Name,
) -> Result<Option<Row>, NatDefinitionElabError> {
    if !matcher_shaped(matcher) {
        return Ok(None);
    }
    let descriptor = descriptor();
    let Some(state) = environment.extension(&descriptor.name) else {
        return Ok(None);
    };
    if state.descriptor != descriptor || state.len() > MAX_ROWS {
        return Err(malformed());
    }
    let digest = state.content_digest().0;
    let cached = INDEX_CACHE.with(|cell| {
        cell.borrow()
            .as_ref()
            .filter(|(d, _)| *d == digest)
            .map(|(_, map)| Arc::clone(map))
    });
    if let Some(map) = cached {
        return Ok(map.get(matcher).cloned());
    }
    let rows = read(environment)?;
    let mut map = HashMap::with_capacity(rows.len());
    for row in rows {
        map.entry(row.matcher.clone()).or_insert(row);
    }
    let result = map.get(matcher).cloned();
    let map = Arc::new(map);
    INDEX_CACHE.with(|cell| {
        *cell.borrow_mut() = Some((digest, map));
    });
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rows_round_trip_through_the_journal() {
        let row = Row {
            matcher: Name::from_components(["f", "match_1"]),
            num_params: 1,
            num_discrs: 2,
            alt_fields: vec![0, 2, 1],
            u_elim_pos: Some(1),
            compile: true,
            key: Expr::sort(Level::zero()),
        };
        let prop = Row {
            matcher: Name::from_components(["g", "match_1"]),
            u_elim_pos: None,
            compile: false,
            ..row.clone()
        };
        let environment = push(&Environment::new(), &row).unwrap();
        let environment = push(&environment, &prop).unwrap();
        assert_eq!(read(&environment).unwrap(), vec![row.clone(), prop]);
        assert_eq!(find(&environment, &row.matcher).unwrap(), Some(row));
        assert!(!matcher_shaped(&Name::from_components(["f", "match_"])));
        assert!(!matcher_shaped(&Name::from_components(["f", "eq_1"])));
    }

    #[test]
    fn imported_batch_round_trips_and_refreshes_lookup_cache() {
        let imported = vec![
            ImportedRow {
                matcher: Name::from_components(["Option", "getD", "match_1"]),
                num_params: 1,
                num_discrs: 1,
                alt_fields: vec![1, 0],
                u_elim_pos: Some(1),
            },
            ImportedRow {
                matcher: Name::from_components(["List", "head?", "match_1"]),
                num_params: 1,
                num_discrs: 1,
                alt_fields: vec![0, 2],
                u_elim_pos: Some(1),
            },
        ];
        let env = push_imported_batch(&Environment::new(), &imported).unwrap();
        let found = find(&env, &imported[0].matcher).unwrap().unwrap();
        assert_eq!(found.num_params, 1);
        assert_eq!(found.alt_fields, vec![1, 0]);
        assert_eq!(found.u_elim_pos, Some(1));
        assert_eq!(found.key, imported_key());

        let local = Row {
            matcher: Name::from_components(["local", "match_1"]),
            num_params: 0,
            num_discrs: 1,
            alt_fields: vec![0, 1],
            u_elim_pos: Some(0),
            compile: true,
            key: Expr::sort(Level::zero()),
        };
        let env2 = push(&env, &local).unwrap();
        assert_eq!(find(&env2, &local.matcher).unwrap(), Some(local));
        assert_eq!(
            find(&env2, &imported[1].matcher)
                .unwrap()
                .unwrap()
                .alt_fields,
            vec![0, 2]
        );
    }
}
