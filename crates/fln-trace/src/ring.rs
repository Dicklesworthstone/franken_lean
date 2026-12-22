//! Palimpsest live ring-buffer projection, NDJSON persistence, and IFC
//! non-interference repro bundle packing (`fln-core::trace_port` -> `fln-trace`,
//! plan §15, bead `fln-rc1218-bridge-program-gtxv.27`).

use std::collections::BTreeMap;

use fln_core::name::Name;
use fln_core::pos::Position;
use fln_core::trace_port::{
    TaintLevel, TraceCompleteness, TraceEventKind, TracePhaseTag, TraceRecord, scrub_record_for_ifc,
};

use crate::graph::CausalProofGraph;
use crate::journal::{
    EdgeMetadata, JournalEvent, JournalEventPayload, RedactionPolicy, TraceError, TraceLimits,
    TracePhase, encode_replay_bundle, pack_replay_bundle,
};
use crate::{
    CompletenessClass, EdgeFamily, ProofGraphEdge, ProofGraphNode, ProofGraphNodeKind, TraceId,
};

pub fn map_completeness(c: TraceCompleteness) -> CompletenessClass {
    match c {
        TraceCompleteness::Complete => CompletenessClass::Complete,
        TraceCompleteness::Conservative => CompletenessClass::Conservative,
        TraceCompleteness::Observed => CompletenessClass::Observed,
        TraceCompleteness::Opaque => CompletenessClass::Opaque,
        TraceCompleteness::Inferred => CompletenessClass::Inferred,
    }
}

pub fn map_phase(p: TracePhaseTag) -> TracePhase {
    TracePhase::from_tag(p.as_u8()).unwrap_or(TracePhase::Elaborate)
}

/// Deterministically project Rank-0 [`TraceRecord`]s into canonical Palimpsest
/// [`JournalEvent`]s while preserving Welding-Law completeness classes and
/// secret-taint flags.
pub fn project_records_to_journal(records: &[TraceRecord]) -> Vec<JournalEvent> {
    let mut events = Vec::with_capacity(records.len().saturating_mul(2));
    let mut decl_node_ids: BTreeMap<Name, TraceId> = BTreeMap::new();
    let mut next_id: u64 = 1;
    let mut next_seq: u64 = 0;

    let mut alloc_id = || {
        let id = TraceId(next_id);
        next_id = next_id.saturating_add(1);
        id
    };

    for rec in records {
        // The graph has only Boolean kernel verdicts. Keep non-answers in
        // the trace and SQL views without creating a declaration or a
        // CheckedBy edge for them, or consuming journal sequence numbers.
        let accepted = match (rec.kind, rec.accepted) {
            (TraceEventKind::KernelVerdict, None) => continue,
            (_, decision) => decision == Some(true),
        };
        let secret_tainted = rec.taint >= TaintLevel::Secret;
        let completeness = map_completeness(rec.completeness);
        let phase = map_phase(rec.phase);
        let decl_name = rec
            .decl
            .clone()
            .unwrap_or_else(|| Name::str(Name::anonymous(), "anonymous"));
        let target_name = rec
            .target
            .clone()
            .unwrap_or_else(|| Name::str(Name::anonymous(), &rec.detail));

        let decl_id = if let Some(&existing) = decl_node_ids.get(&decl_name) {
            existing
        } else {
            let id = alloc_id();
            decl_node_ids.insert(decl_name.clone(), id);
            events.push(JournalEvent {
                seq: next_seq,
                payload: JournalEventPayload::Node(ProofGraphNode {
                    id,
                    kind: ProofGraphNodeKind::Declaration {
                        name: decl_name.clone(),
                    },
                    completeness: CompletenessClass::Complete,
                    timestamp_ns: rec.elapsed_us.saturating_mul(1_000),
                }),
                secret_tainted,
            });
            next_seq = next_seq.saturating_add(1);
            id
        };

        let event_id = alloc_id();
        let (node_kind, edge_family) = match rec.kind {
            TraceEventKind::ParseCommand => (
                ProofGraphNodeKind::Command {
                    name: decl_name.clone(),
                },
                EdgeFamily::ReadsFile,
            ),
            TraceEventKind::MacroExpand => (
                ProofGraphNodeKind::MacroExpansion {
                    macro_name: target_name.clone(),
                },
                EdgeFamily::ExpandsFrom,
            ),
            TraceEventKind::ElabConstraint | TraceEventKind::UnifyStep => (
                ProofGraphNodeKind::SearchStep {
                    query: rec.detail.clone(),
                },
                EdgeFamily::ReadsType,
            ),
            TraceEventKind::InstanceSearch => (
                ProofGraphNodeKind::InstanceSelection {
                    class: decl_name.clone(),
                    instance: target_name.clone(),
                    selected: accepted,
                },
                if accepted {
                    EdgeFamily::SelectsInstance
                } else {
                    EdgeFamily::RejectsInstance
                },
            ),
            TraceEventKind::TacticStep => (
                ProofGraphNodeKind::TacticStep {
                    tactic: target_name.clone(),
                },
                EdgeFamily::Proves,
            ),
            TraceEventKind::SimpFiring => (
                ProofGraphNodeKind::SimpFiring {
                    rule: target_name.clone(),
                },
                EdgeFamily::UsesSimpRule,
            ),
            TraceEventKind::KernelVerdict => (
                ProofGraphNodeKind::KernelVerdict {
                    declaration: decl_name.clone(),
                    accepted,
                },
                EdgeFamily::CheckedBy,
            ),
            TraceEventKind::BuildFacet => (
                ProofGraphNodeKind::BuildFacet {
                    target: target_name.clone(),
                },
                EdgeFamily::Reuses,
            ),
            TraceEventKind::CapabilityBoundary => (
                ProofGraphNodeKind::CapabilitySession {
                    session_id: rec.seq,
                },
                EdgeFamily::LoadsLibrary,
            ),
        };

        events.push(JournalEvent {
            seq: next_seq,
            payload: JournalEventPayload::Node(ProofGraphNode {
                id: event_id,
                kind: node_kind,
                completeness,
                timestamp_ns: rec.elapsed_us.saturating_mul(1_000),
            }),
            secret_tainted,
        });
        next_seq = next_seq.saturating_add(1);

        events.push(JournalEvent {
            seq: next_seq,
            payload: JournalEventPayload::Edge {
                edge: ProofGraphEdge {
                    from: decl_id,
                    to: event_id,
                    family: edge_family,
                    completeness,
                },
                meta: EdgeMetadata {
                    span: rec.line.map(|line| crate::journal::EdgeSpan {
                        file: rec
                            .module_name
                            .clone()
                            .unwrap_or_else(|| "<source>".to_owned()),
                        start: Position {
                            line: line as usize,
                            column: rec.col.unwrap_or(0) as usize,
                        },
                        end: Position {
                            line: line as usize,
                            column: rec.col.unwrap_or(0) as usize,
                        },
                    }),
                    phase,
                    policy_id: 0,
                    epoch: 0,
                    receipt_id: None,
                },
            },
            secret_tainted,
        });
        next_seq = next_seq.saturating_add(1);
    }

    events
}

/// Project Rank-0 [`TraceRecord`]s into a Welding-Law [`CausalProofGraph`].
pub fn project_records_to_graph(
    records: &[TraceRecord],
    limits: TraceLimits,
) -> Result<CausalProofGraph, TraceError> {
    let events = project_records_to_journal(records);
    CausalProofGraph::rebuild_from_journal(&events, limits)
}

/// Pack live [`TraceRecord`]s into an **IFC-non-interference-redacted**,
/// SHA-256-sealed `FLNRPLY1` repro bundle (`fln replay --pack-repro`).
///
/// Every `Secret` and `Workspace` record (and any embedded credential/home-path
/// pattern) is dropped or scrubbed before wire encoding so 0 secret bytes can
/// survive into the returned `FLNRPLY1` container.
pub fn pack_ifc_repro_bundle(
    records: &[TraceRecord],
    declarations: &[Name],
    pseudonymize_names: bool,
) -> Vec<u8> {
    // 1. Drop `Secret`-tainted records completely and IFC-scrub any remaining
    //    `Workspace` or pattern-matched strings before constructing journal nodes.
    let sanitized: Vec<TraceRecord> = records
        .iter()
        .filter(|r| r.taint < TaintLevel::Secret)
        .map(scrub_record_for_ifc)
        .collect();
    let events = project_records_to_journal(&sanitized);
    let policy = RedactionPolicy {
        pseudonymize_names,
        strip_file_paths: true,
        strip_timestamps: true,
        drop_secret_tainted: true,
        allowed_edge_families: None,
    };
    let bundle = pack_replay_bundle(declarations, &events, Some(&policy));
    encode_replay_bundle(&bundle)
}

// ---------------------------------------------------------------------------
// Zero-dependency canonical NDJSON persistence for `.fln/palimpsest/events.ndjson`
// ---------------------------------------------------------------------------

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
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn opt_json_str(val: Option<&str>) -> String {
    match val {
        Some(s) => json_escape(s),
        None => "null".to_owned(),
    }
}

/// Encode [`TraceRecord`]s as one canonical JSON line per record.
pub fn encode_records_ndjson(records: &[TraceRecord]) -> String {
    let mut out = String::new();
    for r in records {
        let decl_str = r.decl.as_ref().map(Name::to_display_string);
        let target_str = r.target.as_ref().map(Name::to_display_string);
        let accepted_str = match r.accepted {
            Some(true) => "true",
            Some(false) => "false",
            None => "null",
        };
        let line_str = r.line.map_or_else(|| "null".to_owned(), |v| v.to_string());
        let col_str = r.col.map_or_else(|| "null".to_owned(), |v| v.to_string());
        out.push_str(&format!(
            "{{\"schema\":\"fln.trace-record/1\",\"seq\":{},\"phase\":{},\"kind\":{},\"completeness\":{},\"module\":{},\"decl\":{},\"target\":{},\"detail\":{},\"taint\":{},\"heartbeats\":{},\"elapsed_us\":{},\"line\":{},\"col\":{},\"accepted\":{}}}\n",
            r.seq,
            r.phase.as_u8(),
            json_escape(r.kind.as_str()),
            json_escape(r.completeness.as_str()),
            opt_json_str(r.module_name.as_deref()),
            opt_json_str(decl_str.as_deref()),
            opt_json_str(target_str.as_deref()),
            json_escape(&r.detail),
            json_escape(r.taint.as_str()),
            r.heartbeats,
            r.elapsed_us,
            line_str,
            col_str,
            accepted_str,
        ));
    }
    out
}

fn parse_dotted_name(raw: &str) -> Name {
    let mut name = Name::anonymous();
    for part in raw.split('.') {
        if part.is_empty() {
            continue;
        }
        name = Name::str(name, part);
    }
    name
}

fn extract_json_field<'a>(line: &'a str, key: &str) -> Option<&'a str> {
    let needle = format!("\"{key}\":");
    let start = line.find(&needle)? + needle.len();
    let rest = line[start..].trim_start();
    if let Some(after_quote) = rest.strip_prefix('"') {
        let bytes = after_quote.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            if bytes[i] == b'\\' {
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                return Some(&rest[..i + 2]);
            }
            i += 1;
        }
        None
    } else {
        let end = rest.find([',', '}']).unwrap_or(rest.len());
        Some(rest[..end].trim())
    }
}

fn unescape_json_str(token: &str) -> Option<String> {
    if token == "null" {
        return None;
    }
    let inner = token.strip_prefix('"')?.strip_suffix('"')?;
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.next() {
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some('u') => {
                    let hex: String = chars.by_ref().take(4).collect();
                    if let Ok(code) = u32::from_str_radix(&hex, 16)
                        && let Some(c) = char::from_u32(code)
                    {
                        out.push(c);
                    }
                }
                Some(other) => out.push(other),
                None => break,
            }
        } else {
            out.push(ch);
        }
    }
    Some(out)
}

/// Decode canonical NDJSON lines written by [`encode_records_ndjson`].
pub fn decode_records_ndjson(text: &str) -> Vec<TraceRecord> {
    let mut out = Vec::new();
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || !trimmed.starts_with('{') {
            continue;
        }
        let seq = extract_json_field(trimmed, "seq")
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(0);
        let phase = extract_json_field(trimmed, "phase")
            .and_then(|s| s.parse::<u8>().ok())
            .and_then(TracePhaseTag::from_u8)
            .unwrap_or(TracePhaseTag::Elaborate);
        let kind = extract_json_field(trimmed, "kind")
            .and_then(unescape_json_str)
            .and_then(|s| TraceEventKind::parse(&s))
            .unwrap_or(TraceEventKind::ElabConstraint);
        let completeness = extract_json_field(trimmed, "completeness")
            .and_then(unescape_json_str)
            .and_then(|s| TraceCompleteness::parse(&s))
            .unwrap_or(TraceCompleteness::Observed);
        let module_name = extract_json_field(trimmed, "module").and_then(unescape_json_str);
        let decl = extract_json_field(trimmed, "decl")
            .and_then(unescape_json_str)
            .map(|s| parse_dotted_name(&s));
        let target = extract_json_field(trimmed, "target")
            .and_then(unescape_json_str)
            .map(|s| parse_dotted_name(&s));
        let detail = extract_json_field(trimmed, "detail")
            .and_then(unescape_json_str)
            .unwrap_or_default();
        let taint = extract_json_field(trimmed, "taint")
            .and_then(unescape_json_str)
            .and_then(|s| TaintLevel::parse(&s))
            .unwrap_or(TaintLevel::Public);
        let heartbeats = extract_json_field(trimmed, "heartbeats")
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(0);
        let elapsed_us = extract_json_field(trimmed, "elapsed_us")
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(0);
        let line_no = extract_json_field(trimmed, "line").and_then(|s| s.parse::<u32>().ok());
        let col_no = extract_json_field(trimmed, "col").and_then(|s| s.parse::<u32>().ok());
        let accepted = match extract_json_field(trimmed, "accepted") {
            Some("true") => Some(true),
            Some("false") => Some(false),
            _ => None,
        };
        out.push(TraceRecord {
            seq,
            phase,
            kind,
            completeness,
            module_name,
            decl,
            target,
            detail,
            taint,
            heartbeats,
            elapsed_us,
            line: line_no,
            col: col_no,
            accepted,
        });
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::journal::decode_replay_bundle;

    #[test]
    fn ifc_repro_bundle_never_leaks_secret_or_workspace_tokens() {
        let secret_token = "FLN_SECRET_TOKEN=top_secret_987654321";
        let records = vec![
            TraceRecord::new(
                TracePhaseTag::Serve,
                TraceEventKind::CapabilityBoundary,
                TraceCompleteness::Observed,
                secret_token,
            )
            .with_taint(TaintLevel::Secret)
            .with_decl(Name::str(Name::anonymous(), "SecretHelper")),
            TraceRecord::new(
                TracePhaseTag::Parse,
                TraceEventKind::ParseCommand,
                TraceCompleteness::Observed,
                "/home/alice/private_repo/Secret.lean",
            )
            .with_taint(TaintLevel::Workspace)
            .with_decl(Name::str(Name::anonymous(), "Demo")),
            TraceRecord::new(
                TracePhaseTag::KernelCheck,
                TraceEventKind::KernelVerdict,
                TraceCompleteness::Complete,
                "checked Demo.thm",
            )
            .with_decl(Name::str(Name::anonymous(), "Demo"))
            .with_accepted(true),
        ];

        let bytes = pack_ifc_repro_bundle(&records, &[Name::str(Name::anonymous(), "Demo")], false);
        let raw_lossy = String::from_utf8_lossy(&bytes);
        assert!(
            !raw_lossy.contains("top_secret_987654321"),
            "IFC non-interference violated: secret token leaked into FLNRPLY1 bytes"
        );
        assert!(
            !raw_lossy.contains("alice"),
            "IFC non-interference violated: workspace path leaked into FLNRPLY1 bytes"
        );

        // Must still decode cleanly and pass SHA-256 verification.
        let (bundle, decoded_events) =
            decode_replay_bundle(&bytes, TraceLimits::default()).expect("valid sealed bundle");
        assert!(!decoded_events.is_empty());
        assert_eq!(bundle.declarations.len(), 1);

        // Tampering 1 byte must fail with HashMismatch!
        let mut tampered = bytes;
        let idx = tampered.len() - 1;
        tampered[idx] ^= 0x01;
        assert!(matches!(
            decode_replay_bundle(&tampered, TraceLimits::default()),
            Err(TraceError::HashMismatch { .. })
        ));
    }

    #[test]
    fn ndjson_roundtrip_preserves_records() {
        let recs = vec![
            TraceRecord::new(
                TracePhaseTag::KernelCheck,
                TraceEventKind::KernelVerdict,
                TraceCompleteness::Complete,
                "admitted \"Demo.thm\"\nline2",
            )
            .with_module("Demo")
            .with_decl(Name::str(Name::str(Name::anonymous(), "Demo"), "thm"))
            .with_cost(42, 1234)
            .with_pos(12, 4)
            .with_accepted(true),
        ];
        let encoded = encode_records_ndjson(&recs);
        let decoded = decode_records_ndjson(&encoded);
        assert_eq!(decoded.len(), 1);
        assert_eq!(decoded[0].detail, recs[0].detail);
        assert_eq!(decoded[0].heartbeats, 42);
        assert_eq!(decoded[0].elapsed_us, 1234);
        assert_eq!(decoded[0].line, Some(12));
        assert_eq!(decoded[0].accepted, Some(true));
    }
}
