//! Real read-only `fln doctor --sql` CLI backed by Palimpsest (`fln-trace::sql`,
//! plan §15.3d, bead `fln-rc1218-bridge-program-gtxv.27`).
//!
//! Exposes all 6 canonical diagnostic SQL views:
//!   `v_slowest_decls`, `v_invalidation_cones`, `v_heartbeat_hotspots`,
//!   `v_instance_search_costs`, `v_cache_hit_rates`, `v_trust_surface`
//! plus `sqlite_master` (`type='view'`).
//!
//! Enforces strict fail-closed read-only mode: any write, DDL, `ATTACH`,
//! `PRAGMA`, or multi-statement query exits with code 2.

use std::ffi::OsString;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use fln::source_check::modules::reuse::ImportPosture;
use fln_core::galaxy_brain::GalaxyBrainConfig;
use fln_core::name::Name;
use fln_core::trace_port::{BoundedRingTraceSink, TraceRecord, TraceSink, TraceSinkHandle};
use fln_server::json_string;
use fln_trace::{
    PalimpsestSqlDb, SqlError, TraceLimits, decode_records_ndjson, encode_records_ndjson,
    project_records_to_graph,
};

use crate::source_check::checked_module::{self, CheckedModuleOptions};
use crate::{MultiplexerOutput, SOURCE_RUN_DEFAULT_MAX_BYTES, UsageError, read_bounded};

const DOCTOR_SQL_SCHEMA: &str = "fln.doctor.sql/1";
const DEFAULT_TRACE_FILE_MAX_BYTES: usize = 32 * 1024 * 1024;

pub(crate) const DOCTOR_SQL_USAGE: &str = concat!(
    "Usage:\n",
    "  fln doctor --sql [--db PATH] [--query SQL] [--json]\n",
    "\n",
    "Queries Palimpsest & Ledger diagnostic views in strict read-only SQL mode.\n",
    "Shipped views: v_slowest_decls, v_invalidation_cones, v_heartbeat_hotspots,\n",
    "  v_instance_search_costs, v_cache_hit_rates, v_trust_surface.\n",
);

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DoctorSqlCommand {
    pub(crate) help: bool,
    pub(crate) db_path: Option<PathBuf>,
    pub(crate) query: Option<String>,
    pub(crate) json: bool,
    pub(crate) galaxy_brain: GalaxyBrainConfig,
}

pub(crate) fn parse_args(
    arguments: Vec<OsString>,
    galaxy_brain: GalaxyBrainConfig,
) -> Result<DoctorSqlCommand, UsageError> {
    let mut json = false;
    let mut db_path = None;
    let mut query = None;
    let mut iter = arguments.into_iter();

    while let Some(arg) = iter.next() {
        let Some(text) = arg.to_str() else {
            return Err(UsageError(
                "doctor --sql arguments must be valid UTF-8".to_owned(),
            ));
        };
        if text == "--help" || text == "-h" || text == "help" {
            return Ok(DoctorSqlCommand {
                help: true,
                db_path,
                query,
                json,
                galaxy_brain,
            });
        }
        if text == "--sql" {
            continue;
        }
        if text == "--json" || text == "-J" {
            json = true;
            continue;
        }
        if text == "--query" || text == "-q" {
            let val = iter
                .next()
                .ok_or_else(|| UsageError("--query requires a SQL string".to_owned()))?;
            let s = val
                .to_str()
                .ok_or_else(|| UsageError("--query must be valid UTF-8".to_owned()))?;
            query = Some(s.to_owned());
            continue;
        }
        if let Some(val) = text.strip_prefix("--query=") {
            query = Some(val.to_owned());
            continue;
        }
        if text == "--db" {
            let val = iter
                .next()
                .ok_or_else(|| UsageError("--db requires a path".to_owned()))?;
            db_path = Some(PathBuf::from(val));
            continue;
        }
        if let Some(val) = text.strip_prefix("--db=") {
            db_path = Some(PathBuf::from(val));
            continue;
        }
        return Err(UsageError(format!(
            "doctor --sql: unknown option `{text}` (expected --query SQL, --db PATH, --json)"
        )));
    }

    Ok(DoctorSqlCommand {
        help: false,
        db_path,
        query,
        json,
        galaxy_brain,
    })
}

/// Persist live observer-only trace records to `<dir>/events.ndjson` (best-effort,
/// never alters compiler semantics or exits non-zero on telemetry I/O failure).
pub(crate) fn persist_trace_records(dir: &Path, records: &[TraceRecord]) {
    if records.is_empty() {
        return;
    }
    if std::fs::create_dir_all(dir).is_err() {
        return;
    }
    let path = dir.join("events.ndjson");
    let encoded = encode_records_ndjson(records);
    use std::io::Write;
    if let Ok(mut fh) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(&path)
    {
        let _ = fh.write_all(encoded.as_bytes());
    }
}

/// Locate an existing Palimpsest NDJSON trace archive in the current workspace
/// (or `$FLN_TRACE_DIR`), searching `.fln/palimpsest/events.ndjson` and
/// `.lake/build/palimpsest/events.ndjson`.
pub(crate) fn discover_trace_archive(cwd: &Path) -> Option<PathBuf> {
    if let Some(env_dir) = std::env::var_os("FLN_TRACE_DIR") {
        let p = PathBuf::from(env_dir).join("events.ndjson");
        if p.is_file() {
            return Some(p);
        }
    }
    let mut cur = Some(cwd);
    while let Some(dir) = cur {
        for rel in [
            ".fln/palimpsest/events.ndjson",
            ".lake/build/palimpsest/events.ndjson",
        ] {
            let cand = dir.join(rel);
            if cand.is_file() {
                return Some(cand);
            }
        }
        cur = dir.parent();
    }
    None
}

/// Run a live bounded smoke elaboration with a `BoundedRingTraceSink` so fresh
/// workspaces without a prior archive still yield real pipeline rows.
fn collect_live_smoke_records() -> (Vec<TraceRecord>, u64) {
    let sink = Arc::new(BoundedRingTraceSink::with_defaults());
    let handle = TraceSinkHandle::new(sink.clone());
    let smoke_source = concat!(
        "prelude\n",
        "inductive FlnDoctorEq {α : Type} (a : α) : α → Prop where\n",
        "  | refl : FlnDoctorEq a a\n",
        "inductive FlnDoctorBool : Type where\n",
        "  | ff : FlnDoctorBool\n",
        "  | tt : FlnDoctorBool\n",
        "def flnDoctorId (b : FlnDoctorBool) : FlnDoctorBool := b\n",
        "theorem flnDoctorSmoke : FlnDoctorEq (flnDoctorId FlnDoctorBool.tt) FlnDoctorBool.tt := FlnDoctorEq.refl\n",
    );
    let opts = CheckedModuleOptions {
        max_bytes: SOURCE_RUN_DEFAULT_MAX_BYTES,
        jobs: NonZeroUsize::new(1).expect("nonzero"),
        posture: ImportPosture::Recheck,
        cancellation: None,
    };
    let _ = checked_module::check_inline_with_trace(
        smoke_source,
        Name::from_components(["FlnDoctorProbe"]),
        opts,
        Some(handle),
    );
    (sink.snapshot(), sink.dropped_events())
}

/// Trace records, the label of their source, and the number of dropped events.
type LoadedRecords = (Vec<TraceRecord>, String, u64);

/// Exit code, error class and message.
type LoadFailure = (u8, String, String);

fn load_records(db_path: Option<&Path>) -> Result<LoadedRecords, LoadFailure> {
    if let Some(path) = db_path {
        let actual = if path.is_dir() {
            path.join("events.ndjson")
        } else {
            path.to_path_buf()
        };
        let bytes = read_bounded(
            &actual,
            DEFAULT_TRACE_FILE_MAX_BYTES,
            "Palimpsest SQL trace",
        )
        .map_err(|e| (e.exit_code(), e.class().to_owned(), e.to_string()))?;
        let text = String::from_utf8(bytes).map_err(|_| {
            (
                1,
                "malformed-trace".to_owned(),
                format!(
                    "{}: expected UTF-8 Palimpsest NDJSON archive",
                    actual.display()
                ),
            )
        })?;
        return Ok((
            decode_records_ndjson(&text),
            actual.display().to_string(),
            0,
        ));
    }

    if let Ok(cwd) = std::env::current_dir()
        && let Some(found) = discover_trace_archive(&cwd)
        && let Ok(bytes) =
            read_bounded(&found, DEFAULT_TRACE_FILE_MAX_BYTES, "Palimpsest SQL trace")
        && let Ok(text) = String::from_utf8(bytes)
    {
        let recs = decode_records_ndjson(&text);
        if !recs.is_empty() {
            return Ok((recs, found.display().to_string(), 0));
        }
    }

    let (recs, dropped) = collect_live_smoke_records();
    Ok((recs, "<live-pipeline-probe>".to_owned(), dropped))
}

fn sql_error_output(err: SqlError, json: bool) -> MultiplexerOutput {
    let (class, code) = match &err {
        SqlError::ReadOnlyViolation(_) => ("read-only-violation", 2),
        SqlError::ParseError(_) => ("sql-parse-error", 2),
        SqlError::UnknownView(_) => ("unknown-view", 2),
        SqlError::UnknownColumn(_) => ("unknown-column", 2),
    };
    if json {
        let out = format!(
            "{{\"schema\":{},\"outcome\":\"failed\",\"read_only\":true,\"class\":{},\"detail\":{}}}\n",
            json_string(DOCTOR_SQL_SCHEMA),
            json_string(class),
            json_string(&err.to_string()),
        );
        MultiplexerOutput {
            stdout: out,
            stderr: String::new(),
            exit_code: code,
        }
    } else {
        MultiplexerOutput::failure(format!("fln doctor --sql: {class}: {err}\n"), code)
    }
}

pub(crate) fn run(cmd: DoctorSqlCommand) -> MultiplexerOutput {
    if cmd.help {
        return MultiplexerOutput::success(DOCTOR_SQL_USAGE.to_owned());
    }

    let (records, source_label, dropped) = match load_records(cmd.db_path.as_deref()) {
        Ok(v) => v,
        Err((code, class, detail)) => {
            if cmd.json {
                return MultiplexerOutput {
                    stdout: format!(
                        "{{\"schema\":{},\"outcome\":\"failed\",\"read_only\":true,\"class\":{},\"detail\":{}}}\n",
                        json_string(DOCTOR_SQL_SCHEMA),
                        json_string(&class),
                        json_string(&detail),
                    ),
                    stderr: String::new(),
                    exit_code: code,
                };
            }
            return MultiplexerOutput::failure(
                format!("fln doctor --sql: {class}: {detail}\n"),
                code,
            );
        }
    };

    let graph = project_records_to_graph(&records, TraceLimits::default()).ok();
    let db = PalimpsestSqlDb::from_records(&records, graph.as_ref());
    let query = cmd
        .query
        .as_deref()
        .unwrap_or("SELECT name, row_count FROM sqlite_master ORDER BY name");

    let res = match db.query_read_only(query) {
        Ok(r) => r,
        Err(err) => return sql_error_output(err, cmd.json),
    };

    if cmd.json {
        let cols_json: Vec<String> = res.columns.iter().map(|c| json_string(c)).collect();
        let views_json: Vec<String> = db
            .view_summaries()
            .into_iter()
            .map(|(name, cnt)| format!("{{\"name\":{},\"rows\":{cnt}}}", json_string(&name)))
            .collect();
        let out = format!(
            "{{\"schema\":{},\"outcome\":\"ok\",\"read_only\":true,\"source\":{},\"query\":{},\"view\":{},\"columns\":[{}],\"rows\":{},\"row_count\":{},\"views\":[{}],\"trace_dropped_events\":{dropped}}}\n",
            json_string(DOCTOR_SQL_SCHEMA),
            json_string(&source_label),
            json_string(query),
            json_string(&res.view_name),
            cols_json.join(","),
            res.to_json_rows(),
            res.rows.len(),
            views_json.join(","),
        );
        return MultiplexerOutput::success(out);
    }

    let mut out = format!(
        "fln doctor --sql (read-only, source={}, view={}, rows={}):\n",
        source_label,
        res.view_name,
        res.rows.len()
    );
    out.push_str(&res.columns.join("\t"));
    out.push('\n');
    for row in &res.rows {
        let cells: Vec<String> = row.iter().map(|v| v.to_display()).collect();
        out.push_str(&cells.join("\t"));
        out.push('\n');
    }
    MultiplexerOutput::success(out)
}
