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
    CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
};

const MAGIC: &[u8] = b"FLNMTCH\x01";
/// Rows the journal holds; each declared matcher adds one.
pub const MAX_ROWS: usize = 1 << 16;
const MAX_ENTRY_BYTES: usize = 1 << 22;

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
    /// The closed value, binder names erased: equal keys share one matcher.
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

    fn from_expr(matcher: Name, expr: &Expr) -> Option<Self> {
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
            key: args[4 + alternatives].clone(),
        })
    }
}

/// Append `row` to the environment's journal.
pub fn push(environment: &Environment, row: &Row) -> Result<Environment, NatDefinitionElabError> {
    let mut payload = MAGIC.to_vec();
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
    for entry in state.entries() {
        let mut bytes: &[u8] = entry.payload.strip_prefix(MAGIC).ok_or_else(malformed)?;
        let matcher = read_name(&mut bytes)?;
        let expr = read_expr(&mut bytes)?;
        if !bytes.is_empty() {
            return Err(malformed());
        }
        rows.push(Row::from_expr(matcher, &expr).ok_or_else(malformed)?);
    }
    Ok(rows)
}

/// Whether `name` has the shape of a matcher's name, `….match_<n>`: the cheap test before
/// the journal is read.
pub fn matcher_shaped(name: &Name) -> bool {
    matches!(name.leaf_view(), LeafView::Str(leaf)
    if leaf.strip_prefix("match_").is_some_and(|index| {
        !index.is_empty() && index.bytes().all(|b| b.is_ascii_digit())
    }))
}

/// `matcher`'s row, if this engine declared it.
pub fn find(
    environment: &Environment,
    matcher: &Name,
) -> Result<Option<Row>, NatDefinitionElabError> {
    if !matcher_shaped(matcher) {
        return Ok(None);
    }
    Ok(read(environment)?
        .into_iter()
        .find(|row| &row.matcher == matcher))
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
            key: Expr::sort(Level::zero()),
        };
        let prop = Row {
            matcher: Name::from_components(["g", "match_1"]),
            u_elim_pos: None,
            ..row.clone()
        };
        let environment = push(&Environment::new(), &row).unwrap();
        let environment = push(&environment, &prop).unwrap();
        assert_eq!(read(&environment).unwrap(), vec![row.clone(), prop]);
        assert_eq!(find(&environment, &row.matcher).unwrap(), Some(row));
        assert!(!matcher_shaped(&Name::from_components(["f", "match_"])));
        assert!(!matcher_shaped(&Name::from_components(["f", "eq_1"])));
    }
}
