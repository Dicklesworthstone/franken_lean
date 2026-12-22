//! Strict read-only diagnostic SQL engine over Palimpsest & Ledger views
//! (`fln doctor --sql`, plan §15.3d, bead `fln-rc1218-bridge-program-gtxv.27`).
//!
//! Shipped views:
//! 1. `v_slowest_decls`
//! 2. `v_invalidation_cones`
//! 3. `v_heartbeat_hotspots`
//! 4. `v_instance_search_costs`
//! 5. `v_cache_hit_rates`
//! 6. `v_trust_surface`
//!
//! plus `sqlite_master` (`type='view'`).
//!
//! **Fail-closed read-only guarantee:** Any mutation, DDL, attach, pragma, or
//! multi-statement write attempt (`DELETE`, `DROP`, `INSERT`, `UPDATE`, `ALTER`,
//! `CREATE`, `ATTACH`, `DETACH`, `PRAGMA`, `VACUUM`, `REPLACE`, `TRUNCATE`,
//! `BEGIN`, `COMMIT`, `ROLLBACK`, `EXEC`) is rejected before execution with
//! [`SqlError::ReadOnlyViolation`].

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use fln_core::name::Name;
use fln_core::trace_port::{TraceEventKind, TraceRecord};

use crate::graph::CausalProofGraph;
use crate::{EdgeFamily, ProofGraphNodeKind};

/// All six canonical diagnostic SQL views mandated by plan §15.3d.
pub const SHIPPED_VIEWS: [&str; 6] = [
    "v_slowest_decls",
    "v_invalidation_cones",
    "v_heartbeat_hotspots",
    "v_instance_search_costs",
    "v_cache_hit_rates",
    "v_trust_surface",
];

/// `(decl, module)` to `(elapsed_us, heartbeats, verdict, phase, tactic_steps)`.
type DeclStats = BTreeMap<(String, String), (u64, u64, String, String, u64)>;

/// Typed cell value returned by read-only SQL queries.
#[derive(Debug, Clone, PartialEq)]
pub enum SqlValue {
    Null,
    Int(i64),
    Float(f64),
    Text(String),
    Bool(bool),
}

impl SqlValue {
    pub fn to_json(&self) -> String {
        match self {
            Self::Null => "null".to_owned(),
            Self::Int(i) => i.to_string(),
            Self::Float(f) => {
                if f.is_finite() {
                    format!("{f:.4}")
                } else {
                    "null".to_owned()
                }
            }
            Self::Bool(b) => if *b { "true" } else { "false" }.to_owned(),
            Self::Text(s) => json_escape(s),
        }
    }

    pub fn to_display(&self) -> String {
        match self {
            Self::Null => "NULL".to_owned(),
            Self::Int(i) => i.to_string(),
            Self::Float(f) => format!("{f:.4}"),
            Self::Bool(b) => b.to_string(),
            Self::Text(s) => s.clone(),
        }
    }

    fn as_f64(&self) -> Option<f64> {
        match self {
            Self::Int(i) => Some(*i as f64),
            Self::Float(f) => Some(*f),
            _ => None,
        }
    }

    fn cmp_canonical(&self, other: &Self) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        match (self, other) {
            (Self::Null, Self::Null) => Ordering::Equal,
            (Self::Null, _) => Ordering::Less,
            (_, Self::Null) => Ordering::Greater,
            (Self::Int(a), Self::Int(b)) => a.cmp(b),
            (Self::Float(a), Self::Float(b)) => a.total_cmp(b),
            (Self::Int(a), Self::Float(b)) => (*a as f64).total_cmp(b),
            (Self::Float(a), Self::Int(b)) => a.total_cmp(&(*b as f64)),
            (Self::Bool(a), Self::Bool(b)) => a.cmp(b),
            (Self::Text(a), Self::Text(b)) => a.cmp(b),
            (a, b) => a.to_display().cmp(&b.to_display()),
        }
    }
}

/// Errors returned by the fail-closed read-only SQL engine.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SqlError {
    ReadOnlyViolation(String),
    ParseError(String),
    UnknownView(String),
    UnknownColumn(String),
}

impl fmt::Display for SqlError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ReadOnlyViolation(msg) => write!(f, "read-only SQL violation: {msg}"),
            Self::ParseError(msg) => write!(f, "SQL parse error: {msg}"),
            Self::UnknownView(v) => write!(f, "unknown diagnostic view `{v}`"),
            Self::UnknownColumn(c) => write!(f, "unknown column `{c}`"),
        }
    }
}

/// Result table returned from a read-only SQL query.
#[derive(Debug, Clone, PartialEq)]
pub struct SqlQueryResult {
    pub view_name: String,
    pub columns: Vec<String>,
    pub rows: Vec<Vec<SqlValue>>,
}

impl SqlQueryResult {
    pub fn to_json_rows(&self) -> String {
        let mut out = String::from("[");
        for (ri, row) in self.rows.iter().enumerate() {
            if ri > 0 {
                out.push(',');
            }
            out.push('{');
            for (ci, col) in self.columns.iter().enumerate() {
                if ci > 0 {
                    out.push(',');
                }
                out.push_str(&json_escape(col));
                out.push(':');
                let val = row.get(ci).unwrap_or(&SqlValue::Null);
                out.push_str(&val.to_json());
            }
            out.push('}');
        }
        out.push(']');
        out
    }
}

#[derive(Debug, Clone)]
struct ViewTable {
    columns: Vec<String>,
    rows: Vec<Vec<SqlValue>>,
}

/// Materialized read-only SQL database over Palimpsest & Ledger diagnostic views.
#[derive(Debug, Clone, Default)]
pub struct PalimpsestSqlDb {
    views: BTreeMap<String, ViewTable>,
}

impl PalimpsestSqlDb {
    /// Materialize all 6 canonical diagnostic views + `sqlite_master` from
    /// live Palimpsest [`TraceRecord`]s and an optional [`CausalProofGraph`].
    pub fn from_records(records: &[TraceRecord], graph: Option<&CausalProofGraph>) -> Self {
        let mut db = Self::default();

        // 1. v_slowest_decls: aggregate per (decl, module, phase)
        let mut decl_stats = DeclStats::new();
        for r in records {
            let decl = r
                .decl
                .as_ref()
                .map(Name::to_display_string)
                .unwrap_or_else(|| "<module>".to_owned());
            let module = r
                .module_name
                .clone()
                .unwrap_or_else(|| "<source>".to_owned());
            let entry = decl_stats
                .entry((decl, module))
                .or_insert_with(|| (0, 0, "observed".to_owned(), r.phase.as_str().to_owned(), 0));
            entry.0 = entry.0.saturating_add(r.elapsed_us);
            entry.1 = entry.1.saturating_add(r.heartbeats);
            if r.kind == TraceEventKind::KernelVerdict {
                entry.2 = match r.accepted {
                    Some(true) => "accepted",
                    Some(false) => "rejected",
                    None => match r.detail.as_str() {
                        "inconclusive" => "inconclusive",
                        "internal_fault" => "internal_fault",
                        "admission_error" => "admission_error",
                        _ => "unknown",
                    },
                }
                .to_owned();
                entry.3 = r.phase.as_str().to_owned();
            }
            if r.kind == TraceEventKind::TacticStep {
                entry.4 = entry.4.saturating_add(1);
            }
        }

        let mut slowest_rows: Vec<Vec<SqlValue>> = decl_stats
            .iter()
            .map(|((decl, module), (elapsed_us, hb, verdict, phase, _))| {
                vec![
                    SqlValue::Text(decl.clone()),
                    SqlValue::Text(module.clone()),
                    SqlValue::Int(*elapsed_us as i64),
                    SqlValue::Int(*hb as i64),
                    SqlValue::Text(verdict.clone()),
                    SqlValue::Text(phase.clone()),
                ]
            })
            .collect();
        slowest_rows.sort_by(|a, b| {
            b[2].cmp_canonical(&a[2])
                .then_with(|| b[3].cmp_canonical(&a[3]))
                .then_with(|| a[0].cmp_canonical(&b[0]))
        });
        db.views.insert(
            "v_slowest_decls".to_owned(),
            ViewTable {
                columns: vec![
                    "decl_name".into(),
                    "module_name".into(),
                    "elapsed_us".into(),
                    "heartbeats".into(),
                    "verdict".into(),
                    "phase".into(),
                ],
                rows: slowest_rows,
            },
        );

        // 2. v_heartbeat_hotspots
        let total_hb: u64 = decl_stats.values().map(|v| v.1).sum::<u64>().max(1);
        let mut hb_rows: Vec<Vec<SqlValue>> = decl_stats
            .iter()
            .map(|((decl, _), (_, hb, _, phase, tactics))| {
                let share = (*hb as f64) * 100.0 / (total_hb as f64);
                vec![
                    SqlValue::Text(decl.clone()),
                    SqlValue::Text(phase.clone()),
                    SqlValue::Int(*hb as i64),
                    SqlValue::Int(*tactics as i64),
                    SqlValue::Float(share),
                ]
            })
            .collect();
        hb_rows.sort_by(|a, b| {
            b[2].cmp_canonical(&a[2])
                .then_with(|| a[0].cmp_canonical(&b[0]))
        });
        db.views.insert(
            "v_heartbeat_hotspots".to_owned(),
            ViewTable {
                columns: vec![
                    "decl_name".into(),
                    "phase".into(),
                    "heartbeats".into(),
                    "tactic_steps".into(),
                    "share_pct".into(),
                ],
                rows: hb_rows,
            },
        );

        // 3. v_instance_search_costs
        let mut inst_rows = Vec::new();
        for r in records {
            if r.kind == TraceEventKind::InstanceSearch {
                inst_rows.push(vec![
                    SqlValue::Text(
                        r.decl
                            .as_ref()
                            .map(Name::to_display_string)
                            .unwrap_or_else(|| "<goal>".to_owned()),
                    ),
                    SqlValue::Text(r.detail.clone()),
                    SqlValue::Text(
                        r.target
                            .as_ref()
                            .map(Name::to_display_string)
                            .unwrap_or_else(|| "<none>".to_owned()),
                    ),
                    SqlValue::Bool(r.accepted.unwrap_or(false)),
                    SqlValue::Int(r.heartbeats as i64),
                ]);
            }
        }
        db.views.insert(
            "v_instance_search_costs".to_owned(),
            ViewTable {
                columns: vec![
                    "decl_name".into(),
                    "class_name".into(),
                    "instance_name".into(),
                    "selected".into(),
                    "heartbeats".into(),
                ],
                rows: inst_rows,
            },
        );

        // 4. v_cache_hit_rates
        let mut cache_by_mod: BTreeMap<String, (i64, i64, i64)> = BTreeMap::new();
        for r in records {
            if r.kind == TraceEventKind::BuildFacet {
                let m = r
                    .module_name
                    .clone()
                    .unwrap_or_else(|| "<workspace>".to_owned());
                let entry = cache_by_mod.entry(m).or_insert((0, 0, 0));
                entry.2 += 1;
                if r.accepted.unwrap_or(false) {
                    entry.0 += 1;
                } else {
                    entry.1 += 1;
                }
            }
        }
        let cache_rows: Vec<Vec<SqlValue>> = cache_by_mod
            .into_iter()
            .map(|(m, (hits, misses, facets))| {
                let denom = (hits + misses).max(1) as f64;
                vec![
                    SqlValue::Text(m),
                    SqlValue::Int(hits),
                    SqlValue::Int(misses),
                    SqlValue::Float((hits as f64) * 100.0 / denom),
                    SqlValue::Int(facets),
                ]
            })
            .collect();
        db.views.insert(
            "v_cache_hit_rates".to_owned(),
            ViewTable {
                columns: vec![
                    "module_name".into(),
                    "cache_hits".into(),
                    "cache_misses".into(),
                    "hit_rate_pct".into(),
                    "build_facets".into(),
                ],
                rows: cache_rows,
            },
        );

        // 5. v_invalidation_cones & 6. v_trust_surface
        let mut inv_rows = Vec::new();
        let mut trust_rows = Vec::new();
        let mut seen_trust: BTreeSet<(String, String)> = BTreeSet::new();

        if let Some(g) = graph {
            // Welding Law: ONLY Complete/Conservative edges from `authoritative_view()`
            // may populate `v_invalidation_cones` and `v_trust_surface`.
            for edge in g.authoritative_view().edges() {
                let from_name = g
                    .node(edge.from())
                    .map(node_label)
                    .unwrap_or_else(|| format!("node#{}", edge.from().0));
                let to_name = g
                    .node(edge.to())
                    .map(node_label)
                    .unwrap_or_else(|| format!("node#{}", edge.to().0));
                let comp = format!("{:?}", edge.completeness());
                let fam = format!("{:?}", edge.family());
                inv_rows.push(vec![
                    SqlValue::Text(from_name.clone()),
                    SqlValue::Text(to_name.clone()),
                    SqlValue::Text(fam.clone()),
                    SqlValue::Text(comp.clone()),
                    SqlValue::Int(1),
                ]);
                if matches!(
                    edge.family(),
                    EdgeFamily::CheckedBy
                        | EdgeFamily::CrossCheckedBy
                        | EdgeFamily::LoadsLibrary
                        | EdgeFamily::SpawnsTool
                ) && seen_trust.insert((from_name.clone(), to_name.clone()))
                {
                    let native = to_name.contains("ofReduceBool")
                        || to_name.contains("trustCompiler")
                        || to_name.contains("native_decide");
                    trust_rows.push(vec![
                        SqlValue::Text(from_name),
                        SqlValue::Text(to_name),
                        SqlValue::Text(fam),
                        SqlValue::Text(comp),
                        SqlValue::Bool(native),
                    ]);
                }
            }
        }
        for r in records {
            if r.kind == TraceEventKind::KernelVerdict
                || r.kind == TraceEventKind::CapabilityBoundary
            {
                let d = r
                    .decl
                    .as_ref()
                    .map(Name::to_display_string)
                    .unwrap_or_else(|| "<module>".to_owned());
                let dep = r
                    .target
                    .as_ref()
                    .map(Name::to_display_string)
                    .unwrap_or_else(|| r.detail.clone());
                if seen_trust.insert((d.clone(), dep.clone())) {
                    let native = dep.contains("ofReduceBool")
                        || dep.contains("trustCompiler")
                        || r.detail.contains("native_decide");
                    trust_rows.push(vec![
                        SqlValue::Text(d),
                        SqlValue::Text(dep),
                        SqlValue::Text(r.kind.as_str().to_owned()),
                        SqlValue::Text(r.completeness.as_str().to_owned()),
                        SqlValue::Bool(native),
                    ]);
                }
            }
        }

        db.views.insert(
            "v_invalidation_cones".to_owned(),
            ViewTable {
                columns: vec![
                    "root_decl".into(),
                    "impacted_decl".into(),
                    "cone_kind".into(),
                    "completeness".into(),
                    "edge_depth".into(),
                ],
                rows: inv_rows,
            },
        );
        db.views.insert(
            "v_trust_surface".to_owned(),
            ViewTable {
                columns: vec![
                    "decl_name".into(),
                    "axiom_or_dep".into(),
                    "edge_family".into(),
                    "completeness".into(),
                    "uses_native_decide".into(),
                ],
                rows: trust_rows,
            },
        );

        let master_rows: Vec<Vec<SqlValue>> = SHIPPED_VIEWS
            .iter()
            .map(|v| {
                let count = db.views.get(*v).map_or(0, |t| t.rows.len() as i64);
                vec![
                    SqlValue::Text("view".to_owned()),
                    SqlValue::Text((*v).to_owned()),
                    SqlValue::Text((*v).to_owned()),
                    SqlValue::Int(count),
                ]
            })
            .collect();
        db.views.insert(
            "sqlite_master".to_owned(),
            ViewTable {
                columns: vec![
                    "type".into(),
                    "name".into(),
                    "tbl_name".into(),
                    "row_count".into(),
                ],
                rows: master_rows,
            },
        );

        db
    }

    /// Return summary `(view_name, row_count)` pairs for all 6 shipped views.
    pub fn view_summaries(&self) -> Vec<(String, usize)> {
        SHIPPED_VIEWS
            .iter()
            .map(|v| {
                let count = self.views.get(*v).map_or(0, |t| t.rows.len());
                ((*v).to_owned(), count)
            })
            .collect()
    }

    /// Execute a strictly read-only SQL query over the materialized diagnostic views.
    pub fn query_read_only(&self, raw_sql: &str) -> Result<SqlQueryResult, SqlError> {
        let sql = raw_sql.trim();
        if sql.is_empty() {
            return Err(SqlError::ParseError("empty SQL query".to_owned()));
        }
        enforce_strict_read_only(sql)?;

        let sql_no_semi = sql.trim_end_matches(';').trim();
        let upper = sql_no_semi.to_ascii_uppercase();
        if upper == "SHOW TABLES" || upper == "SHOW VIEWS" {
            return self.query_read_only("SELECT name, row_count FROM sqlite_master ORDER BY name");
        }
        if !upper.starts_with("SELECT ") {
            return Err(SqlError::ReadOnlyViolation(
                "only read-only SELECT and SHOW VIEWS/TABLES statements are permitted".to_owned(),
            ));
        }

        let tokens = tokenize_sql(sql_no_semi)?;
        execute_select(self, &tokens)
    }
}

fn node_label(node: &crate::ProofGraphNode) -> String {
    match &node.kind {
        ProofGraphNodeKind::Declaration { name } | ProofGraphNodeKind::Command { name } => {
            name.to_display_string()
        }
        ProofGraphNodeKind::MacroExpansion { macro_name } => macro_name.to_display_string(),
        ProofGraphNodeKind::InstanceSelection { instance, .. } => instance.to_display_string(),
        ProofGraphNodeKind::TacticStep { tactic } => tactic.to_display_string(),
        ProofGraphNodeKind::KernelVerdict { declaration, .. } => declaration.to_display_string(),
        ProofGraphNodeKind::SimpFiring { rule } => rule.to_display_string(),
        ProofGraphNodeKind::BuildFacet { target } => target.to_display_string(),
        ProofGraphNodeKind::SearchStep { query } => query.clone(),
        ProofGraphNodeKind::SourceRange { file, .. } => file.clone(),
        ProofGraphNodeKind::CapabilitySession { session_id } => format!("cap#{session_id}"),
    }
}

/// Fail-closed lexical guard refusing any mutating/DDL/ATTACH/PRAGMA/multi-statement SQL.
fn enforce_strict_read_only(sql: &str) -> Result<(), SqlError> {
    const FORBIDDEN: &[&str] = &[
        "DELETE",
        "DROP",
        "INSERT",
        "UPDATE",
        "ALTER",
        "CREATE",
        "ATTACH",
        "DETACH",
        "PRAGMA",
        "VACUUM",
        "REPLACE",
        "TRUNCATE",
        "BEGIN",
        "COMMIT",
        "ROLLBACK",
        "SAVEPOINT",
        "RELEASE",
        "REINDEX",
        "ANALYZE",
        "GRANT",
        "REVOKE",
        "EXEC",
        "EXECUTE",
        "LOAD_EXTENSION",
    ];
    let bytes = sql.as_bytes();
    let mut i = 0;
    let mut in_single = false;
    let mut in_double = false;
    let mut saw_semicolon = false;

    while i < bytes.len() {
        let b = bytes[i];
        if in_single {
            if b == b'\'' {
                in_single = false;
            }
            i += 1;
            continue;
        }
        if in_double {
            if b == b'"' {
                in_double = false;
            }
            i += 1;
            continue;
        }
        if b == b'\'' {
            in_single = true;
            i += 1;
            continue;
        }
        if b == b'"' {
            in_double = true;
            i += 1;
            continue;
        }
        if b == b';' {
            saw_semicolon = true;
            i += 1;
            continue;
        }
        if saw_semicolon && !b.is_ascii_whitespace() {
            return Err(SqlError::ReadOnlyViolation(
                "multi-statement SQL batches are forbidden in read-only mode".to_owned(),
            ));
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let word = sql[start..i].to_ascii_uppercase();
            if FORBIDDEN.contains(&word.as_str()) {
                return Err(SqlError::ReadOnlyViolation(format!(
                    "keyword `{word}` is prohibited in read-only `fln doctor --sql` mode"
                )));
            }
            continue;
        }
        i += 1;
    }
    if in_single || in_double {
        return Err(SqlError::ParseError(
            "unterminated string literal".to_owned(),
        ));
    }
    Ok(())
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    Word(String),
    Str(String),
    Num(String),
    Star,
    Comma,
    LParen,
    RParen,
    Op(String),
}

fn tokenize_sql(sql: &str) -> Result<Vec<Tok>, SqlError> {
    let mut out = Vec::new();
    let bytes = sql.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        match b {
            b'*' => {
                out.push(Tok::Star);
                i += 1;
            }
            b',' => {
                out.push(Tok::Comma);
                i += 1;
            }
            b'(' => {
                out.push(Tok::LParen);
                i += 1;
            }
            b')' => {
                out.push(Tok::RParen);
                i += 1;
            }
            b'\'' => {
                i += 1;
                let mut s = String::new();
                while i < bytes.len() {
                    if bytes[i] == b'\'' {
                        if i + 1 < bytes.len() && bytes[i + 1] == b'\'' {
                            s.push('\'');
                            i += 2;
                            continue;
                        }
                        i += 1;
                        break;
                    }
                    s.push(bytes[i] as char);
                    i += 1;
                }
                out.push(Tok::Str(s));
            }
            b'=' | b'!' | b'<' | b'>' => {
                let start = i;
                i += 1;
                if i < bytes.len() && matches!(bytes[i], b'=' | b'>') {
                    i += 1;
                }
                out.push(Tok::Op(sql[start..i].to_owned()));
            }
            b'0'..=b'9' | b'-' => {
                let start = i;
                i += 1;
                while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'.') {
                    i += 1;
                }
                out.push(Tok::Num(sql[start..i].to_owned()));
            }
            c if c.is_ascii_alphabetic() || c == b'_' => {
                let start = i;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                out.push(Tok::Word(sql[start..i].to_owned()));
            }
            other => {
                return Err(SqlError::ParseError(format!(
                    "unexpected character `{}` in SQL query",
                    other as char
                )));
            }
        }
    }
    Ok(out)
}

fn is_kw(tok: Option<&Tok>, kw: &str) -> bool {
    matches!(tok, Some(Tok::Word(w)) if w.eq_ignore_ascii_case(kw))
}

#[derive(Debug, Clone)]
enum SelectItem {
    All,
    Col(String, Option<String>),
    Agg {
        func: String,
        arg: String,
        alias: String,
    },
}

#[derive(Debug, Clone)]
struct WhereClause {
    col: String,
    op: String,
    val: SqlValue,
}

fn execute_select(db: &PalimpsestSqlDb, toks: &[Tok]) -> Result<SqlQueryResult, SqlError> {
    let mut pos = 0usize;
    if !is_kw(toks.get(pos), "SELECT") {
        return Err(SqlError::ParseError("expected SELECT".to_owned()));
    }
    pos += 1;

    let mut items = Vec::new();
    while pos < toks.len() && !is_kw(toks.get(pos), "FROM") {
        match toks.get(pos) {
            Some(Tok::Star) => {
                items.push(SelectItem::All);
                pos += 1;
            }
            Some(Tok::Word(w)) => {
                if matches!(toks.get(pos + 1), Some(Tok::LParen)) {
                    let func = w.to_ascii_uppercase();
                    pos += 2;
                    let arg = match toks.get(pos) {
                        Some(Tok::Star) => {
                            pos += 1;
                            "*".to_owned()
                        }
                        Some(Tok::Word(col)) => {
                            pos += 1;
                            col.clone()
                        }
                        _ => {
                            return Err(SqlError::ParseError(format!(
                                "expected column or `*` inside `{func}(...)`"
                            )));
                        }
                    };
                    if !matches!(toks.get(pos), Some(Tok::RParen)) {
                        return Err(SqlError::ParseError("expected `)`".to_owned()));
                    }
                    pos += 1;
                    let mut alias = format!("{}({})", func.to_ascii_lowercase(), arg);
                    if is_kw(toks.get(pos), "AS") {
                        pos += 1;
                        if let Some(Tok::Word(a)) = toks.get(pos) {
                            alias = a.clone();
                            pos += 1;
                        }
                    }
                    items.push(SelectItem::Agg { func, arg, alias });
                } else {
                    let col = w.clone();
                    pos += 1;
                    let mut alias = None;
                    if is_kw(toks.get(pos), "AS") {
                        pos += 1;
                        if let Some(Tok::Word(a)) = toks.get(pos) {
                            alias = Some(a.clone());
                            pos += 1;
                        }
                    }
                    items.push(SelectItem::Col(col, alias));
                }
            }
            _ => {
                return Err(SqlError::ParseError(
                    "expected projection column or `*`".to_owned(),
                ));
            }
        }
        if matches!(toks.get(pos), Some(Tok::Comma)) {
            pos += 1;
        }
    }

    if !is_kw(toks.get(pos), "FROM") {
        return Err(SqlError::ParseError("expected FROM <view>".to_owned()));
    }
    pos += 1;
    let Some(Tok::Word(view_name)) = toks.get(pos) else {
        return Err(SqlError::ParseError(
            "expected view name after FROM".to_owned(),
        ));
    };
    let view_key = view_name.to_ascii_lowercase();
    pos += 1;

    let table = db
        .views
        .get(&view_key)
        .ok_or_else(|| SqlError::UnknownView(view_name.clone()))?;

    // Optional WHERE col op val [AND col op val ...]
    let mut predicates: Vec<(bool, WhereClause)> = Vec::new(); // (is_or, clause)
    if is_kw(toks.get(pos), "WHERE") {
        pos += 1;
        let mut next_is_or = false;
        loop {
            let Some(Tok::Word(col)) = toks.get(pos) else {
                return Err(SqlError::ParseError("expected column in WHERE".to_owned()));
            };
            pos += 1;
            let op = match toks.get(pos) {
                Some(Tok::Op(o)) => {
                    pos += 1;
                    o.clone()
                }
                Some(Tok::Word(w)) if w.eq_ignore_ascii_case("LIKE") => {
                    pos += 1;
                    "LIKE".to_owned()
                }
                _ => {
                    return Err(SqlError::ParseError(
                        "expected comparison operator in WHERE".to_owned(),
                    ));
                }
            };
            let val = match toks.get(pos) {
                Some(Tok::Str(s)) => {
                    pos += 1;
                    SqlValue::Text(s.clone())
                }
                Some(Tok::Num(n)) => {
                    pos += 1;
                    if let Ok(i) = n.parse::<i64>() {
                        SqlValue::Int(i)
                    } else if let Ok(f) = n.parse::<f64>() {
                        SqlValue::Float(f)
                    } else {
                        return Err(SqlError::ParseError(format!(
                            "invalid numeric literal `{n}`"
                        )));
                    }
                }
                Some(Tok::Word(w)) if w.eq_ignore_ascii_case("TRUE") => {
                    pos += 1;
                    SqlValue::Bool(true)
                }
                Some(Tok::Word(w)) if w.eq_ignore_ascii_case("FALSE") => {
                    pos += 1;
                    SqlValue::Bool(false)
                }
                Some(Tok::Word(w)) if w.eq_ignore_ascii_case("NULL") => {
                    pos += 1;
                    SqlValue::Null
                }
                _ => {
                    return Err(SqlError::ParseError(
                        "expected literal value in WHERE".to_owned(),
                    ));
                }
            };
            predicates.push((
                next_is_or,
                WhereClause {
                    col: col.clone(),
                    op,
                    val,
                },
            ));
            if is_kw(toks.get(pos), "AND") {
                pos += 1;
                next_is_or = false;
            } else if is_kw(toks.get(pos), "OR") {
                pos += 1;
                next_is_or = true;
            } else {
                break;
            }
        }
    }

    // Optional ORDER BY col [ASC|DESC]
    let mut order_by: Option<(String, bool)> = None;
    if is_kw(toks.get(pos), "ORDER") && is_kw(toks.get(pos + 1), "BY") {
        pos += 2;
        let Some(Tok::Word(col)) = toks.get(pos) else {
            return Err(SqlError::ParseError(
                "expected column after ORDER BY".to_owned(),
            ));
        };
        pos += 1;
        let mut desc = false;
        if is_kw(toks.get(pos), "DESC") {
            desc = true;
            pos += 1;
        } else if is_kw(toks.get(pos), "ASC") {
            pos += 1;
        }
        order_by = Some((col.clone(), desc));
    }

    // Optional LIMIT N [OFFSET M]
    let mut limit: Option<usize> = None;
    if is_kw(toks.get(pos), "LIMIT") {
        pos += 1;
        let Some(Tok::Num(n)) = toks.get(pos) else {
            return Err(SqlError::ParseError(
                "expected integer after LIMIT".to_owned(),
            ));
        };
        limit = Some(
            n.parse::<usize>()
                .map_err(|_| SqlError::ParseError(format!("invalid LIMIT `{n}`")))?,
        );
        pos += 1;
    }
    let mut offset: usize = 0;
    if is_kw(toks.get(pos), "OFFSET") {
        pos += 1;
        let Some(Tok::Num(n)) = toks.get(pos) else {
            return Err(SqlError::ParseError(
                "expected integer after OFFSET".to_owned(),
            ));
        };
        offset = n
            .parse::<usize>()
            .map_err(|_| SqlError::ParseError(format!("invalid OFFSET `{n}`")))?;
        pos += 1;
    }
    if pos < toks.len() {
        return Err(SqlError::ParseError(format!(
            "unexpected trailing SQL token `{:?}`",
            toks[pos]
        )));
    }

    let col_idx = |name: &str| -> Result<usize, SqlError> {
        table
            .columns
            .iter()
            .position(|c| c.eq_ignore_ascii_case(name))
            .ok_or_else(|| SqlError::UnknownColumn(name.to_owned()))
    };

    // Filter rows
    let mut filtered: Vec<&Vec<SqlValue>> = Vec::new();
    for row in &table.rows {
        let mut keep = true;
        for (idx, (is_or, clause)) in predicates.iter().enumerate() {
            let ci = col_idx(&clause.col)?;
            let matched = eval_predicate(&row[ci], &clause.op, &clause.val);
            if idx == 0 {
                keep = matched;
            } else if *is_or {
                keep = keep || matched;
            } else {
                keep = keep && matched;
            }
        }
        if keep {
            filtered.push(row);
        }
    }

    let has_agg = items.iter().any(|it| matches!(it, SelectItem::Agg { .. }));
    if has_agg {
        let mut out_cols = Vec::new();
        let mut out_row = Vec::new();
        for item in &items {
            match item {
                SelectItem::Agg { func, arg, alias } => {
                    out_cols.push(alias.clone());
                    let val = match func.as_str() {
                        "COUNT" => SqlValue::Int(filtered.len() as i64),
                        "SUM" => {
                            let ci = col_idx(arg)?;
                            let sum: f64 = filtered.iter().filter_map(|r| r[ci].as_f64()).sum();
                            SqlValue::Float(sum)
                        }
                        "AVG" => {
                            let ci = col_idx(arg)?;
                            let nums: Vec<f64> =
                                filtered.iter().filter_map(|r| r[ci].as_f64()).collect();
                            if nums.is_empty() {
                                SqlValue::Null
                            } else {
                                SqlValue::Float(nums.iter().sum::<f64>() / (nums.len() as f64))
                            }
                        }
                        "MAX" => {
                            let ci = col_idx(arg)?;
                            filtered
                                .iter()
                                .map(|r| &r[ci])
                                .max_by(|a, b| a.cmp_canonical(b))
                                .cloned()
                                .unwrap_or(SqlValue::Null)
                        }
                        "MIN" => {
                            let ci = col_idx(arg)?;
                            filtered
                                .iter()
                                .map(|r| &r[ci])
                                .min_by(|a, b| a.cmp_canonical(b))
                                .cloned()
                                .unwrap_or(SqlValue::Null)
                        }
                        other => {
                            return Err(SqlError::ParseError(format!(
                                "unsupported aggregate `{other}`"
                            )));
                        }
                    };
                    out_row.push(val);
                }
                SelectItem::Col(c, alias) => {
                    let ci = col_idx(c)?;
                    out_cols.push(alias.clone().unwrap_or_else(|| c.clone()));
                    out_row.push(filtered.first().map_or(SqlValue::Null, |r| r[ci].clone()));
                }
                SelectItem::All => {
                    return Err(SqlError::ParseError(
                        "cannot mix `*` with aggregate functions".to_owned(),
                    ));
                }
            }
        }
        return Ok(SqlQueryResult {
            view_name: view_key,
            columns: out_cols,
            rows: vec![out_row],
        });
    }

    // Order rows before projection
    if let Some((ord_col, desc)) = &order_by {
        let oi = col_idx(ord_col)?;
        filtered.sort_by(|a, b| {
            let ord = a[oi].cmp_canonical(&b[oi]);
            if *desc { ord.reverse() } else { ord }
        });
    }

    // Projection
    let mut proj_indices = Vec::new();
    let mut out_cols = Vec::new();
    for item in &items {
        match item {
            SelectItem::All => {
                for (i, c) in table.columns.iter().enumerate() {
                    proj_indices.push(i);
                    out_cols.push(c.clone());
                }
            }
            SelectItem::Col(c, alias) => {
                let ci = col_idx(c)?;
                proj_indices.push(ci);
                out_cols.push(alias.clone().unwrap_or_else(|| table.columns[ci].clone()));
            }
            SelectItem::Agg { .. } => unreachable!(),
        }
    }

    let mut out_rows = Vec::new();
    let iter = filtered.into_iter().skip(offset);
    let rows_slice: Vec<&Vec<SqlValue>> = match limit {
        Some(n) => iter.take(n).collect(),
        None => iter.collect(),
    };
    for r in rows_slice {
        out_rows.push(proj_indices.iter().map(|&ci| r[ci].clone()).collect());
    }

    Ok(SqlQueryResult {
        view_name: view_key,
        columns: out_cols,
        rows: out_rows,
    })
}

fn eval_predicate(cell: &SqlValue, op: &str, target: &SqlValue) -> bool {
    match op {
        "=" => cell.cmp_canonical(target) == std::cmp::Ordering::Equal,
        "!=" | "<>" => cell.cmp_canonical(target) != std::cmp::Ordering::Equal,
        "<" => cell.cmp_canonical(target) == std::cmp::Ordering::Less,
        "<=" => cell.cmp_canonical(target) != std::cmp::Ordering::Greater,
        ">" => cell.cmp_canonical(target) == std::cmp::Ordering::Greater,
        ">=" => cell.cmp_canonical(target) != std::cmp::Ordering::Less,
        "LIKE" => {
            let hay = cell.to_display();
            let pat = target.to_display();
            like_match(&hay, &pat)
        }
        _ => false,
    }
}

fn like_match(text: &str, pattern: &str) -> bool {
    let t: Vec<char> = text.chars().collect();
    let p: Vec<char> = pattern.chars().collect();
    let (mut ti, mut pi) = (0usize, 0usize);
    let (mut star_pi, mut star_ti) = (None, 0usize);
    while ti < t.len() {
        if pi < p.len() && (p[pi] == '_' || p[pi] == t[ti]) {
            ti += 1;
            pi += 1;
        } else if pi < p.len() && p[pi] == '%' {
            star_pi = Some(pi);
            star_ti = ti;
            pi += 1;
        } else if let Some(sp) = star_pi {
            pi = sp + 1;
            star_ti += 1;
            ti = star_ti;
        } else {
            return false;
        }
    }
    while pi < p.len() && p[pi] == '%' {
        pi += 1;
    }
    pi == p.len()
}

fn json_escape(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len() + 2);
    out.push('"');
    for ch in raw.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::trace_port::{TraceCompleteness, TracePhaseTag};

    fn sample_db() -> PalimpsestSqlDb {
        let recs = vec![
            TraceRecord::new(
                TracePhaseTag::KernelCheck,
                TraceEventKind::KernelVerdict,
                TraceCompleteness::Complete,
                "checked fast",
            )
            .with_module("Demo")
            .with_decl(Name::str(Name::anonymous(), "fast"))
            .with_cost(10, 120)
            .with_accepted(true),
            TraceRecord::new(
                TracePhaseTag::KernelCheck,
                TraceEventKind::KernelVerdict,
                TraceCompleteness::Complete,
                "checked slow",
            )
            .with_module("Demo")
            .with_decl(Name::str(Name::anonymous(), "slow"))
            .with_cost(900, 8500)
            .with_accepted(true),
        ];
        PalimpsestSqlDb::from_records(&recs, None)
    }

    #[test]
    fn select_from_shipped_views_works() {
        let db = sample_db();
        let res = db
            .query_read_only("SELECT decl_name, elapsed_us FROM v_slowest_decls ORDER BY elapsed_us DESC LIMIT 1")
            .expect("valid read-only select");
        assert_eq!(res.rows.len(), 1);
        assert_eq!(res.rows[0][0], SqlValue::Text("slow".to_owned()));
        assert_eq!(res.rows[0][1], SqlValue::Int(8500));

        let cnt = db
            .query_read_only("SELECT COUNT(*) FROM v_slowest_decls")
            .expect("count query");
        assert_eq!(cnt.rows[0][0], SqlValue::Int(2));
    }

    #[test]
    fn write_ddl_attach_and_multistatement_are_strictly_refused() {
        let db = sample_db();
        for bad in [
            "DELETE FROM v_slowest_decls",
            "DROP TABLE v_slowest_decls",
            "ATTACH DATABASE '/tmp/pwn.db' AS pwn",
            "INSERT INTO v_slowest_decls VALUES ('x','m',1,1,'a','p')",
            "UPDATE v_slowest_decls SET elapsed_us = 0",
            "PRAGMA writable_schema = ON",
            "SELECT * FROM v_slowest_decls; DROP TABLE v_slowest_decls",
        ] {
            assert!(
                matches!(db.query_read_only(bad), Err(SqlError::ReadOnlyViolation(_))),
                "expected ReadOnlyViolation for `{bad}`"
            );
        }
    }
}
