//! Real `fln replay` CLI backed by `fln_trace` (`FLNRPLY1` replay bundles,
//! `FLNTRCE1` trace streams, and Welding-Law `CausalProofGraph`, plan §15).

use crate::{MultiplexerOutput, UsageError, read_bounded};
use fln_core::name::Name;
use fln_server::json_string;
use fln_syntax::source::{BytePos, SourceText};
use fln_syntax::token::{TokenKind, TokenTable, lex_token};
use fln_trace::{
    CausalProofGraph, ImpactConeKind, REPLAY_BUNDLE_MAGIC, TRACE_WIRE_MAGIC, TraceError, TraceId,
    TraceLimits, decode_events, decode_replay_bundle, journal_digest,
};
use std::ffi::{OsStr, OsString};
use std::path::PathBuf;

const REPLAY_SCHEMA: &str = "fln.replay/1";
const DEFAULT_MAX_BYTES: usize = 32 * 1024 * 1024;

pub(crate) const REPLAY_USAGE: &str = concat!(
    "Usage:\n",
    "  fln replay [--json] [--max-bytes BYTES] [--max-events N] [--blame NODE_ID] [--impact NODE_ID [--impact-kind interface|definitional|instance-search|syntax]] [--trust-cone DECL] PATH\n",
    "\n",
    "Verifies SHA-256 integrity of a Palimpsest replay bundle (FLNRPLY1) or decodes a\n",
    "canonical trace stream (FLNTRCE1), deterministically rebuilds the CausalProofGraph,\n",
    "and evaluates optional blame, Welding-Law impact-cone, or trust-cone queries.\n",
    "Use Lean quotes for a component containing a dot, e.g. --trust-cone 'Demo.«a.b»'.\n",
    "A numeric component is written as A.1, a string of digits as A.«1».\n",
);

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ReplayCommand {
    pub(crate) help: bool,
    pub(crate) path: PathBuf,
    pub(crate) max_bytes: usize,
    pub(crate) max_events: usize,
    pub(crate) blame_node: Option<u64>,
    pub(crate) impact_node: Option<u64>,
    pub(crate) impact_kind: ImpactConeKind,
    pub(crate) trust_cone_decl: Option<Name>,
    pub(crate) json: bool,
}

fn take_opt(
    flag: &str,
    arg: &OsString,
    rest: &mut std::vec::IntoIter<OsString>,
) -> Result<Option<OsString>, UsageError> {
    let Some(text) = arg.to_str() else {
        return Ok(None);
    };
    if text == flag {
        let v = rest
            .next()
            .ok_or_else(|| UsageError(format!("{flag} requires a value")))?;
        Ok(Some(v))
    } else if let Some(val) = text.strip_prefix(flag).and_then(|s| s.strip_prefix('=')) {
        Ok(Some(OsString::from(val)))
    } else {
        Ok(None)
    }
}

fn parse_u64_opt(v: &OsString, flag: &str) -> Result<u64, UsageError> {
    let text = v
        .to_str()
        .ok_or_else(|| UsageError(format!("{flag} must be valid UTF-8")))?;
    text.parse::<u64>()
        .map_err(|_| UsageError(format!("{flag} requires an unsigned integer, got `{text}`")))
}

fn parse_usize_opt(v: &OsString, flag: &str) -> Result<usize, UsageError> {
    let text = v
        .to_str()
        .ok_or_else(|| UsageError(format!("{flag} must be valid UTF-8")))?;
    text.parse::<usize>()
        .map_err(|_| UsageError(format!("{flag} requires an unsigned integer, got `{text}`")))
}

fn declaration_name(value: &OsStr) -> Result<Name, UsageError> {
    let raw = value
        .to_str()
        .ok_or_else(|| UsageError("--trust-cone must be valid UTF-8".to_owned()))?;
    let invalid = || {
        UsageError(format!(
            "--trust-cone requires a declaration name, got `{raw}`"
        ))
    };
    // The source lexer stops before numeric projections. Replay names also
    // contain numeric components, which must stay distinct from quoted digits.
    let text = SourceText::from_utf8(raw.as_bytes()).map_err(|_| invalid())?;
    let tokens = TokenTable::new();
    let mut at = 0;
    let mut name = Name::anonymous();
    loop {
        let rest = &raw[at..];
        if rest.starts_with('«') {
            let token = lex_token(&text, &tokens, BytePos(at)).map_err(|_| invalid())?;
            let TokenKind::Ident(part) = token.kind else {
                return Err(invalid());
            };
            name = name.append_core(&part);
            at = token.extent.end().0;
        } else {
            let part = rest.split_once('.').map_or(rest, |(part, _)| part);
            if part.is_empty() || part.contains(['«', '»']) {
                return Err(invalid());
            }
            name = if part.bytes().all(|b| b.is_ascii_digit()) {
                Name::num(name, part.parse().map_err(|_| invalid())?)
            } else {
                Name::str(name, part)
            };
            at += part.len();
        }
        match raw.as_bytes().get(at) {
            None => return Ok(name),
            Some(b'.') => at += 1,
            _ => return Err(invalid()),
        }
    }
}

fn display_name(name: &Name) -> String {
    fln_core::name::identifier::to_identifier_string(name, usize::MAX)
        .unwrap_or_else(|_| name.to_display_string())
}

fn parse_impact_kind(raw: &str) -> Result<ImpactConeKind, UsageError> {
    match raw {
        "interface" => Ok(ImpactConeKind::Interface),
        "definitional" => Ok(ImpactConeKind::Definitional),
        "instance-search" => Ok(ImpactConeKind::InstanceSearch),
        "syntax" => Ok(ImpactConeKind::Syntax),
        _ => Err(UsageError(format!(
            "unknown --impact-kind `{raw}`; expected interface, definitional, instance-search, or syntax"
        ))),
    }
}

pub(crate) fn parse(arguments: Vec<OsString>) -> Result<ReplayCommand, UsageError> {
    let mut iter = arguments.into_iter();
    let mut max_bytes = DEFAULT_MAX_BYTES;
    let mut max_events = TraceLimits::default().max_events;
    let mut blame_node = None;
    let mut impact_node = None;
    let mut impact_kind = None;
    let mut trust_cone_decl = None;
    let mut json = false;
    let mut positional: Vec<PathBuf> = Vec::new();
    let mut options = true;

    while let Some(arg) = iter.next() {
        if options && arg == "--" {
            options = false;
            continue;
        }
        if options && (arg == "--help" || arg == "-h") {
            return Ok(ReplayCommand {
                help: true,
                path: PathBuf::new(),
                max_bytes,
                max_events,
                blame_node,
                impact_node,
                impact_kind: impact_kind.unwrap_or(ImpactConeKind::Definitional),
                trust_cone_decl,
                json,
            });
        }
        if options && arg == "--json" {
            json = true;
            continue;
        }
        if options {
            if let Some(v) = take_opt("--max-bytes", &arg, &mut iter)? {
                max_bytes = parse_usize_opt(&v, "--max-bytes")?;
                if max_bytes == 0 {
                    return Err(UsageError("--max-bytes must be positive".to_owned()));
                }
                continue;
            }
            if let Some(v) = take_opt("--max-events", &arg, &mut iter)? {
                max_events = parse_usize_opt(&v, "--max-events")?;
                continue;
            }
            if let Some(v) = take_opt("--blame", &arg, &mut iter)? {
                blame_node = Some(parse_u64_opt(&v, "--blame")?);
                continue;
            }
            if let Some(v) = take_opt("--impact", &arg, &mut iter)? {
                impact_node = Some(parse_u64_opt(&v, "--impact")?);
                continue;
            }
            if let Some(v) = take_opt("--impact-kind", &arg, &mut iter)? {
                impact_kind = Some(parse_impact_kind(&v.to_string_lossy())?);
                continue;
            }
            if let Some(v) = take_opt("--trust-cone", &arg, &mut iter)? {
                trust_cone_decl = Some(declaration_name(&v)?);
                continue;
            }
            if arg.as_encoded_bytes().first() == Some(&b'-') {
                return Err(UsageError(format!(
                    "unknown option `{}` for `fln replay`",
                    arg.to_string_lossy()
                )));
            }
        }
        positional.push(PathBuf::from(arg));
    }

    if positional.len() != 1 {
        return Err(UsageError(
            "fln replay requires exactly one replay bundle or trace PATH".to_owned(),
        ));
    }

    if impact_kind.is_some() && impact_node.is_none() {
        return Err(UsageError(
            "--impact-kind requires --impact NODE_ID".to_owned(),
        ));
    }
    Ok(ReplayCommand {
        help: false,
        path: positional.remove(0),
        max_bytes,
        max_events,
        blame_node,
        impact_node,
        impact_kind: impact_kind.unwrap_or(ImpactConeKind::Definitional),
        trust_cone_decl,
        json,
    })
}

fn hex32(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn replay_error(class: &str, detail: &str, code: u8, json: bool) -> MultiplexerOutput {
    if json {
        let out = format!(
            "{{\"schema\":{},\"outcome\":\"failed\",\"class\":{},\"detail\":{}}}\n",
            json_string(REPLAY_SCHEMA),
            json_string(class),
            json_string(detail),
        );
        MultiplexerOutput {
            stdout: out,
            stderr: String::new(),
            exit_code: code,
        }
    } else {
        MultiplexerOutput::failure(format!("fln replay: {class}: {detail}\n"), code)
    }
}

fn trace_err_to_output(err: TraceError, json: bool) -> MultiplexerOutput {
    let (class, code) = match err {
        TraceError::Inconclusive(_) => ("inconclusive", 3),
        TraceError::HashMismatch { .. } => ("hash-mismatch", 1),
        TraceError::UnsupportedVersion(_) => ("unsupported-version", 1),
        TraceError::Encoding(_) => ("malformed-trace", 1),
        TraceError::UnknownNode(_) => ("unknown-node", 1),
        TraceError::UnknownDeclaration(_) => ("unknown-declaration", 1),
    };
    replay_error(class, &err.to_string(), code, json)
}

pub(crate) fn run(cmd: ReplayCommand) -> MultiplexerOutput {
    if cmd.help {
        return MultiplexerOutput::success(REPLAY_USAGE.to_owned());
    }
    let bytes = match read_bounded(&cmd.path, cmd.max_bytes, "Palimpsest replay bundle") {
        Ok(b) => b,
        Err(e) => return replay_error(e.class(), &e.to_string(), e.exit_code(), cmd.json),
    };
    let limits = TraceLimits {
        max_bytes: cmd.max_bytes,
        max_events: cmd.max_events,
        ..TraceLimits::default()
    };

    let (format_kind, bundle_hash, bundle_decls, events) = if bytes.starts_with(REPLAY_BUNDLE_MAGIC)
    {
        match decode_replay_bundle(&bytes, limits) {
            Ok((bundle, evs)) => (
                "replay-bundle",
                Some(bundle.hash),
                bundle
                    .declarations
                    .iter()
                    .map(display_name)
                    .collect::<Vec<_>>(),
                evs,
            ),
            Err(e) => return trace_err_to_output(e, cmd.json),
        }
    } else if bytes.starts_with(TRACE_WIRE_MAGIC) {
        match decode_events(&bytes, limits) {
            Ok(evs) => ("trace-stream", None, Vec::new(), evs),
            Err(e) => return trace_err_to_output(e, cmd.json),
        }
    } else {
        return replay_error(
            "malformed-trace",
            "input does not start with FLNRPLY1 (replay bundle) or FLNTRCE1 (trace stream)",
            1,
            cmd.json,
        );
    };

    let digest = journal_digest(&events);
    let graph = match CausalProofGraph::rebuild_from_journal(&events, limits) {
        Ok(g) => g,
        Err(e) => return trace_err_to_output(e, cmd.json),
    };
    let auth = graph.authoritative_view();

    let mut never_cancel = || false;
    let blame = match cmd.blame_node {
        Some(id) => match graph.compute_blame_slice(TraceId(id), limits, &mut never_cancel) {
            Ok(slice) => Some(slice),
            Err(e) => return trace_err_to_output(e, cmd.json),
        },
        None => None,
    };
    let impact = match cmd.impact_node {
        Some(id) => {
            match auth.compute_impact_cone(TraceId(id), cmd.impact_kind, limits, &mut never_cancel)
            {
                Ok(cone) => Some(cone),
                Err(e) => return trace_err_to_output(e, cmd.json),
            }
        }
        None => None,
    };
    let trust_cone = match &cmd.trust_cone_decl {
        Some(decl) => match auth.compute_trust_cone(decl, limits, &mut never_cancel) {
            Ok(cone) => Some(cone),
            Err(e) => return trace_err_to_output(e, cmd.json),
        },
        None => None,
    };

    if cmd.json {
        let bundle_hash_json = bundle_hash
            .as_ref()
            .map_or_else(|| "null".to_owned(), |h| json_string(&hex32(h)));
        let decls_json: Vec<String> = bundle_decls.iter().map(|d| json_string(d)).collect();
        let blame_json = match &blame {
            Some(b) => {
                let ids: Vec<String> = b.nodes.iter().map(|n| n.id.0.to_string()).collect();
                format!(
                    "{{\"target\":{},\"nodeCount\":{},\"edgeCount\":{},\"nodeIds\":[{}]}}",
                    b.target.0,
                    b.nodes.len(),
                    b.edges.len(),
                    ids.join(","),
                )
            }
            None => "null".to_owned(),
        };
        let impact_json = match &impact {
            Some(c) => {
                let names: Vec<String> = c
                    .affected
                    .iter()
                    .map(|n| json_string(&display_name(n)))
                    .collect();
                format!(
                    "{{\"root\":{},\"kind\":{},\"affected\":[{}]}}",
                    c.root.0,
                    json_string(&c.kind.to_string()),
                    names.join(","),
                )
            }
            None => "null".to_owned(),
        };
        let trust_json = match &trust_cone {
            Some(t) => {
                let entries: Vec<String> = t
                    .path
                    .iter()
                    .map(|e| {
                        format!(
                            "{{\"name\":{},\"edge\":{},\"completeness\":{}}}",
                            json_string(&display_name(&e.name)),
                            json_string(&e.edge.to_string()),
                            json_string(&e.completeness.to_string()),
                        )
                    })
                    .collect();
                format!(
                    "{{\"root\":{},\"entries\":[{}]}}",
                    json_string(&display_name(&t.root)),
                    entries.join(","),
                )
            }
            None => "null".to_owned(),
        };
        let out = format!(
            "{{\"schema\":{},\"outcome\":\"replayed\",\"path\":{},\"format\":{},\"bundleSha256\":{bundle_hash_json},\"journalDigest\":{},\"events\":{},\"nodes\":{},\"edges\":{},\"authoritativeEdges\":{},\"declarations\":[{}],\"blame\":{blame_json},\"impact\":{impact_json},\"trustCone\":{trust_json}}}\n",
            json_string(REPLAY_SCHEMA),
            json_string(&cmd.path.display().to_string()),
            json_string(format_kind),
            json_string(&hex32(&digest)),
            events.len(),
            graph.node_count(),
            graph.edge_count(),
            auth.authoritative_edge_count(),
            decls_json.join(","),
        );
        MultiplexerOutput::success(out)
    } else {
        let mut out = format!(
            "fln replay: replayed {} ({format_kind})\n  journal digest: {}\n  events: {}\n  graph: {} nodes, {} edges ({} authoritative)\n",
            cmd.path.display(),
            hex32(&digest),
            events.len(),
            graph.node_count(),
            graph.edge_count(),
            auth.authoritative_edge_count(),
        );
        if let Some(h) = &bundle_hash {
            out.push_str(&format!("  bundle sha256: {} (verified)\n", hex32(h)));
        }
        if let Some(b) = &blame {
            out.push_str(&format!(
                "  blame(trace:{}): {} nodes, {} edges\n",
                b.target.0,
                b.nodes.len(),
                b.edges.len(),
            ));
        }
        if let Some(c) = &impact {
            let names: Vec<String> = c.affected.iter().map(display_name).collect();
            out.push_str(&format!(
                "  impact(trace:{}, {}): [{}]\n",
                c.root.0,
                c.kind,
                names.join(", "),
            ));
        }
        if let Some(t) = &trust_cone {
            out.push_str(&format!(
                "  trust-cone({}): {} authoritative entries\n",
                display_name(&t.root),
                t.path.len(),
            ));
        }
        MultiplexerOutput::success(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trust_names_preserve_quoted_components_and_consume_the_entire_option() {
        assert_eq!(
            declaration_name(&OsString::from("Demo.«x..y».z")).unwrap(),
            Name::from_components(["Demo", "x..y", "z"])
        );
        for name in [
            Name::num(Name::from_components(["Demo", "x.y"]), 42),
            Name::from_components(["Demo", "42"]),
            Name::str(Name::num(Name::anonymous(), u64::MAX), "x.y"),
        ] {
            assert_eq!(
                declaration_name(OsStr::new(&display_name(&name))).unwrap(),
                name
            );
        }
        for invalid in [
            "",
            ".A",
            "A..B",
            "A.",
            "«open",
            "A.«x»extra",
            "A.«x».",
            "A»",
            "A.18446744073709551616",
        ] {
            assert!(
                declaration_name(&OsString::from(invalid)).is_err(),
                "{invalid}"
            );
        }
    }

    #[test]
    fn impact_kind_requires_an_impact_query_in_either_option_order() {
        assert!(parse(vec!["--impact-kind=syntax".into(), "trace".into()]).is_err());
        for opts in [
            ["--impact-kind=syntax", "--impact=4", "trace"],
            ["--impact=4", "--impact-kind=syntax", "trace"],
        ] {
            let command = parse(opts.into_iter().map(OsString::from).collect()).unwrap();
            assert_eq!(command.impact_kind, ImpactConeKind::Syntax);
            assert_eq!(command.impact_node, Some(4));
        }
    }

    #[test]
    fn parse_rejects_zero_max_bytes_and_allows_file_named_help() {
        let err = parse(vec![
            OsString::from("--max-bytes"),
            OsString::from("0"),
            OsString::from("bundle.flnrply"),
        ])
        .expect_err("zero --max-bytes must be refused");
        assert!(err.0.contains("positive"), "{err:?}");

        let cmd = parse(vec![OsString::from("help")]).expect("bare `help` is a path");
        assert!(!cmd.help);
        assert_eq!(cmd.path, PathBuf::from("help"));
    }
}
