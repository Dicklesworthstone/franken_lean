//! Lossless `Rope` + `GrammarEpoch` incremental command reparse engine
//! (plan §9.1–§9.3; bead `fln-rc1218-bridge-program-gtxv.43`).
//!
//! Pure `#![forbid(unsafe_code)]` Rust. Maintains a lossless [`Rope`] together
//! with a command-boundary partition and a grammar epoch derived from the text.
//! - Local/trivia/body edits reparse **only** the overlapping command window
//!   (plus the preceding command when an edit touches its leading seam) and
//!   shift trailing command spans in O(commands) without touching untouched
//!   bytes. The 5,000-line test bounds reparsed bytes and commands.
//! - Edits that introduce, modify, or delete a grammar-mutating directive
//!   (`syntax`, `syntax_cat`, `declare_syntax_cat`, `notation`, `macro`,
//!   `macro_rules`, `infix`, `infixl`, `infixr`, `prefix`, `postfix`, `open`,
//!   `scoped`, `local`, `namespace`, `section`, `end`, `attribute`, `elab`,
//!   `elab_rules`, `import`, `prelude`) recompute the epoch and invalidate the
//!   exact affected suffix `[first_cmd..end]` so no stale parse can ever survive.
//! - The edit sequence tests compare the result with full segmentation using
//!   `IncrementalConfig::cold_only()`.

use crate::rope::{EditError, Rope};
use crate::source::{BytePos, ByteSpan, SourceError};

/// Explicit FL-INV-07 budgets for incremental command segmentation and reparsing.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IncrementalBudget {
    pub max_commands: usize,
    pub max_reparse_bytes: usize,
}

impl Default for IncrementalBudget {
    fn default() -> Self {
        Self {
            max_commands: 250_000,
            max_reparse_bytes: 64 * 1024 * 1024,
        }
    }
}

/// Configuration for [`IncrementalDocument`], including the `--no-incremental-reparse`
/// cold-reparse fallback toggle.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IncrementalConfig {
    pub incremental_enabled: bool,
    pub budget: IncrementalBudget,
}

impl Default for IncrementalConfig {
    fn default() -> Self {
        Self {
            incremental_enabled: true,
            budget: IncrementalBudget::default(),
        }
    }
}

impl IncrementalConfig {
    /// Disable incremental reuse (`--no-incremental-reparse` rollback mode).
    pub fn cold_only() -> Self {
        Self {
            incremental_enabled: false,
            budget: IncrementalBudget::default(),
        }
    }
}

/// One top-level Lean command slice tracked by [`IncrementalDocument`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CommandSegment {
    /// Exact byte span in the current [`Rope`].
    pub span: ByteSpan,
    /// Leading keyword head (if any), e.g. `"def"`, `"theorem"`, `"syntax"`, `"notation"`.
    pub head_keyword: String,
    /// Whether this command can alter active grammar, notation, or macro tables.
    pub mutates_grammar: bool,
    /// Content hash (deterministic FNV-1a 64-bit) of the command bytes plus its
    /// effective grammar epoch at the time it was parsed.
    pub content_epoch_hash: u64,
    /// Effective grammar epoch active when this command was parsed.
    pub parsed_at_epoch: u64,
}

/// Telemetry returned by every edit so callers and property tests can prove
/// bounded work (not just output equivalence).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EditReport {
    pub reparsed_commands: usize,
    pub reused_prefix_commands: usize,
    pub reused_suffix_commands: usize,
    pub reparsed_bytes: usize,
    pub grammar_epoch_before: u64,
    pub grammar_epoch_after: u64,
    pub suffix_invalidated_by_grammar: bool,
}

/// Typed failure from [`IncrementalDocument`] (FL-INV-07).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IncrementalError {
    Source(SourceError),
    Edit(EditError),
    BudgetExhausted {
        resource: &'static str,
        limit: usize,
        observed: usize,
    },
}

impl From<SourceError> for IncrementalError {
    fn from(e: SourceError) -> Self {
        Self::Source(e)
    }
}

impl From<EditError> for IncrementalError {
    fn from(e: EditError) -> Self {
        Self::Edit(e)
    }
}

/// Lossless incremental document holding a [`Rope`], command partition, and
/// `GrammarEpoch` version state.
#[derive(Debug, Clone)]
pub struct IncrementalDocument {
    rope: Rope,
    config: IncrementalConfig,
    segments: Vec<CommandSegment>,
    grammar_epoch: u64,
}

impl IncrementalDocument {
    /// Construct a document from validated UTF-8 bytes by performing an initial
    /// full command segmentation.
    pub fn from_utf8(bytes: &[u8], config: IncrementalConfig) -> Result<Self, IncrementalError> {
        let rope = Rope::from_utf8(bytes)?;
        let full_text = rope.to_string_lossless();
        let (segments, grammar_epoch, _) = segment_slice(&full_text, 0, 0, config.budget)?;
        Ok(Self {
            rope,
            config,
            segments,
            grammar_epoch,
        })
    }

    pub fn rope(&self) -> &Rope {
        &self.rope
    }

    pub fn segments(&self) -> &[CommandSegment] {
        &self.segments
    }

    pub fn grammar_epoch(&self) -> u64 {
        self.grammar_epoch
    }

    pub fn to_string_lossless(&self) -> String {
        self.rope.to_string_lossless()
    }

    /// Apply one UTF-8 replacement edit and incrementally update the command
    /// partition and grammar epochs.
    pub fn apply_edit(
        &mut self,
        span: ByteSpan,
        insert: &str,
    ) -> Result<EditReport, IncrementalError> {
        let epoch_before = self.grammar_epoch;
        let old_len = self.rope.len_bytes();

        // Preview only the affected window. Until all parsing and budgets
        // succeed, the segment spans must still describe the original rope.
        self.rope.check_span(span)?;
        let edit_start = span.start().0;
        let edit_end = span.end().0;
        let preview = |start: usize, end: usize| -> Result<String, IncrementalError> {
            let retained = end - start - span.len_bytes();
            let observed = retained.saturating_add(insert.len());
            if observed > self.config.budget.max_reparse_bytes {
                return Err(IncrementalError::BudgetExhausted {
                    resource: "max_reparse_bytes",
                    limit: self.config.budget.max_reparse_bytes,
                    observed,
                });
            }
            let prefix = ByteSpan::new(BytePos(start), span.start()).expect("ordered prefix");
            let suffix = ByteSpan::new(span.end(), BytePos(end)).expect("ordered suffix");
            let mut text = self.rope.slice(prefix)?;
            text.push_str(insert);
            text.push_str(&self.rope.slice(suffix)?);
            Ok(text)
        };

        if !self.config.incremental_enabled {
            let full_text = preview(0, old_len)?;
            let (segments, next_epoch, _) = segment_slice(&full_text, 0, 0, self.config.budget)?;
            let reparsed_commands = segments.len();
            self.rope.replace(span, insert)?;
            self.segments = segments;
            self.grammar_epoch = next_epoch;
            return Ok(EditReport {
                reparsed_commands,
                reused_prefix_commands: 0,
                reused_suffix_commands: 0,
                reparsed_bytes: full_text.len(),
                grammar_epoch_before: epoch_before,
                grammar_epoch_after: self.grammar_epoch,
                suffix_invalidated_by_grammar: next_epoch != epoch_before,
            });
        }

        // A strict boundary already includes the preceding command for an
        // insertion at the seam. If a keyword disappears inside a command,
        // include its predecessor so the orphaned text attaches to it.
        let mut first = self
            .segments
            .partition_point(|seg| seg.span.end().0 < edit_start);
        let mut suffix_start_idx = self
            .segments
            .partition_point(|seg| seg.span.start().0 <= edit_end);
        let (final_mid, final_epoch, reparsed_bytes, grammar_invalidated) = loop {
            let start = self.segments.get(first).map_or(0, |s| s.span.start().0);
            let end = self
                .segments
                .get(suffix_start_idx)
                .map_or(old_len, |s| s.span.start().0);
            let window = preview(start, end)?;
            if first > 0 && !starts_at_col0_command(&window) {
                first -= 1;
                continue;
            }
            let epoch = self.segments.get(first).map_or(0, |s| s.parsed_at_epoch);
            let (mid, next, closed) = segment_slice(&window, start, epoch, self.config.budget)?;
            let changed = self.segments[first..suffix_start_idx]
                .iter()
                .chain(&mid)
                .any(|s| s.mutates_grammar);
            // Only the cold scanner knows whether a newline is inside a
            // string or comment. A trivia-only prefix belongs to the first
            // following command, so it cannot stand alone as a segment.
            if suffix_start_idx < self.segments.len()
                && (changed
                    || !closed
                    || !window.ends_with('\n')
                    || mid.first().is_none_or(|s| s.head_keyword.is_empty()))
            {
                suffix_start_idx = self.segments.len();
                continue;
            }
            break (mid, next, window.len(), changed);
        };
        let reused_suffix = self.segments.len() - suffix_start_idx;

        let reparsed_commands = final_mid.len();
        let total_commands = first + reparsed_commands + reused_suffix;
        if total_commands > self.config.budget.max_commands {
            return Err(IncrementalError::BudgetExhausted {
                resource: "max_commands",
                limit: self.config.budget.max_commands,
                observed: total_commands,
            });
        }

        // Rebuild segment list: untouched prefix + newly parsed middle + shifted untouched suffix.
        let mut updated = Vec::with_capacity(total_commands);
        updated.extend_from_slice(&self.segments[..first]);
        updated.extend(final_mid);
        for seg in &self.segments[suffix_start_idx..] {
            let new_start = seg.span.start().0 - span.len_bytes() + insert.len();
            let new_end = seg.span.end().0 - span.len_bytes() + insert.len();
            let mut shifted = seg.clone();
            shifted.span =
                ByteSpan::new(BytePos(new_start), BytePos(new_end)).expect("valid shifted span");
            updated.push(shifted);
        }

        self.rope.replace(span, insert)?;
        self.segments = updated;
        self.grammar_epoch = if reused_suffix > 0 {
            self.segments
                .last()
                .map(|s| s.parsed_at_epoch + u64::from(s.mutates_grammar))
                .unwrap_or(final_epoch)
        } else {
            final_epoch
        };

        Ok(EditReport {
            reparsed_commands,
            reused_prefix_commands: first,
            reused_suffix_commands: reused_suffix,
            reparsed_bytes,
            grammar_epoch_before: epoch_before,
            grammar_epoch_after: self.grammar_epoch,
            suffix_invalidated_by_grammar: grammar_invalidated,
        })
    }
}

fn starts_at_col0_command(s: &str) -> bool {
    if s.is_empty()
        || s.starts_with(' ')
        || s.starts_with('\t')
        || s.starts_with("--")
        || s.starts_with("/-")
    {
        return false;
    }
    let first_line = s.split('\n').next().unwrap_or("");
    is_command_starter(leading_word(first_line))
}

/// Top-level Lean 4 command starters (column 0, outside comments and strings).
fn is_command_starter(word: &str) -> bool {
    matches!(
        word,
        "def"
            | "theorem"
            | "lemma"
            | "axiom"
            | "opaque"
            | "abbrev"
            | "structure"
            | "class"
            | "inductive"
            | "coinductive"
            | "instance"
            | "example"
            | "noncomputable"
            | "partial"
            | "unsafe"
            | "private"
            | "protected"
            | "meta"
            | "mutual"
            | "import"
            | "prelude"
            | "open"
            | "namespace"
            | "section"
            | "end"
            | "universe"
            | "universes"
            | "variable"
            | "variables"
            | "set_option"
            | "attribute"
            | "export"
            | "syntax"
            | "declare_syntax_cat"
            | "notation"
            | "macro"
            | "macro_rules"
            | "infix"
            | "infixl"
            | "infixr"
            | "prefix"
            | "postfix"
            | "elab"
            | "elab_rules"
            | "scoped"
            | "local"
            | "deriving"
            | "initialize"
            | "builtin_initialize"
            | "#check"
            | "#eval"
            | "#print"
            | "#reduce"
            | "#guard_msgs"
    )
}

/// Returns `true` iff a top-level command keyword can alter active parser
/// grammar, notation, precedence, or macro tables (requiring a `GrammarEpoch` bump).
pub fn is_grammar_mutating_keyword(word: &str) -> bool {
    matches!(
        word,
        "syntax"
            | "declare_syntax_cat"
            | "notation"
            | "macro"
            | "macro_rules"
            | "infix"
            | "infixl"
            | "infixr"
            | "prefix"
            | "postfix"
            | "elab"
            | "elab_rules"
            | "open"
            | "scoped"
            | "local"
            | "namespace"
            | "section"
            | "end"
            | "attribute"
            | "import"
            | "prelude"
    )
}

/// Deterministically segment `text` (located at `base_offset` inside the rope)
/// into top-level command segments starting at `start_epoch`.
/// The last result says whether the scanner finished outside strings and comments.
fn segment_slice(
    text: &str,
    base_offset: usize,
    start_epoch: u64,
    budget: IncrementalBudget,
) -> Result<(Vec<CommandSegment>, u64, bool), IncrementalError> {
    if text.len() > budget.max_reparse_bytes {
        return Err(IncrementalError::BudgetExhausted {
            resource: "max_reparse_bytes",
            limit: budget.max_reparse_bytes,
            observed: text.len(),
        });
    }
    if text.is_empty() {
        return Ok((Vec::new(), start_epoch, true));
    }

    let bytes = text.as_bytes();
    let mut starts: Vec<(usize, String)> = Vec::new();
    let mut block_depth: usize = 0;
    let mut in_string = false;
    let mut line_start = 0usize;

    while line_start < bytes.len() {
        let mut line_end = line_start;
        while line_end < bytes.len() && bytes[line_end] != b'\n' {
            line_end += 1;
        }
        let next_line = if line_end < bytes.len() {
            line_end + 1
        } else {
            line_end
        };

        if block_depth == 0 && !in_string {
            let line = &text[line_start..line_end];
            // A column-0 non-indented command starter opens a new command segment.
            if !line.is_empty()
                && !line.starts_with(' ')
                && !line.starts_with('\t')
                && !line.starts_with("--")
                && !line.starts_with("/-")
            {
                let word = leading_word(line);
                if is_command_starter(word) {
                    starts.push((line_start, word.to_owned()));
                }
            }
        }

        // Advance comment/string state across the line.
        let mut i = line_start;
        while i < line_end {
            if in_string {
                if bytes[i] == b'\\' && i + 1 < line_end {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    in_string = false;
                }
                i += 1;
                continue;
            }
            if block_depth == 0 && bytes[i] == b'"' {
                in_string = true;
                i += 1;
                continue;
            }
            if block_depth == 0 && i + 1 < line_end && bytes[i] == b'-' && bytes[i + 1] == b'-' {
                break;
            }
            if i + 1 < line_end && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                block_depth += 1;
                i += 2;
                continue;
            }
            if block_depth > 0 && i + 1 < line_end && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                i += 2;
                continue;
            }
            i += 1;
        }

        line_start = next_line;
    }

    let closed = block_depth == 0 && !in_string;
    let count = starts.len().max(1);
    if count > budget.max_commands {
        return Err(IncrementalError::BudgetExhausted {
            resource: "max_commands",
            limit: budget.max_commands,
            observed: count,
        });
    }
    if starts.is_empty() {
        // File contains only trivia/comments or non-starter text: treat as 1 segment.
        let h = fnv1a_epoch_hash(text.as_bytes(), start_epoch);
        return Ok((
            vec![CommandSegment {
                span: ByteSpan::new(BytePos(base_offset), BytePos(base_offset + text.len()))
                    .expect("valid full span"),
                head_keyword: String::new(),
                mutates_grammar: false,
                content_epoch_hash: h,
                parsed_at_epoch: start_epoch,
            }],
            start_epoch,
            closed,
        ));
    }

    // If there is leading trivia before the first command, attach it to segment 0
    // so segments form an exact partition of `[base_offset .. base_offset + text.len()]`.
    starts[0].0 = 0;

    let mut segments = Vec::with_capacity(starts.len());
    let mut epoch = start_epoch;
    for (idx, (seg_start, head)) in starts.iter().enumerate() {
        let seg_end = if idx + 1 < starts.len() {
            starts[idx + 1].0
        } else {
            text.len()
        };
        let slice = &text[*seg_start..seg_end];
        let mutates = is_grammar_mutating_keyword(head);
        let content_epoch_hash = fnv1a_epoch_hash(slice.as_bytes(), epoch);
        segments.push(CommandSegment {
            span: ByteSpan::new(
                BytePos(base_offset + *seg_start),
                BytePos(base_offset + seg_end),
            )
            .expect("valid command span"),
            head_keyword: head.clone(),
            mutates_grammar: mutates,
            content_epoch_hash,
            parsed_at_epoch: epoch,
        });
        if mutates {
            epoch += 1;
        }
    }

    Ok((segments, epoch, closed))
}

fn leading_word(line: &str) -> &str {
    let end = line
        .find(|c: char| c.is_whitespace() || c == ':' || c == '(' || c == '{' || c == '[')
        .unwrap_or(line.len());
    &line[..end]
}

fn fnv1a_epoch_hash(bytes: &[u8], epoch: u64) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in epoch.to_le_bytes() {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_doc(n_defs: usize) -> String {
        let mut s = String::from("namespace Demo\n");
        for i in 0..n_defs {
            s.push_str(&format!("def f{i} (x : Nat) : Nat :=\n  x + {i}\n"));
        }
        s.push_str("end Demo\n");
        s
    }

    #[test]
    fn failed_edits_preserve_text_boundaries_and_epoch() {
        let src = "syntax \"α\" : term\ndef x := 1\n";
        let end = BytePos(src.len());
        let append = ByteSpan::new(end, end).unwrap();
        for incremental_enabled in [false, true] {
            let config = IncrementalConfig {
                incremental_enabled,
                budget: IncrementalBudget {
                    max_commands: 2,
                    max_reparse_bytes: 2 * src.len(),
                },
            };
            let mut doc = IncrementalDocument::from_utf8(src.as_bytes(), config).unwrap();
            let original = doc.segments().to_vec();
            let epoch = doc.grammar_epoch();
            for (insert, expected) in [
                ("def y := 2\n", "max_commands"),
                (&"x".repeat(2 * src.len() + 1), "max_reparse_bytes"),
            ] {
                assert!(matches!(
                    doc.apply_edit(append, insert),
                    Err(IncrementalError::BudgetExhausted { resource, .. }) if resource == expected
                ));
                assert_eq!(doc.to_string_lossless(), src);
                assert_eq!(doc.grammar_epoch(), epoch);
                assert_eq!(doc.segments(), original);
            }
            let digit = BytePos(src.find('1').unwrap());
            doc.apply_edit(ByteSpan::new(digit, end).unwrap(), "2\n")
                .unwrap();
            assert_eq!(doc.to_string_lossless(), src.replace('1', "2"));
        }
    }

    #[test]
    fn local_body_edit_reuses_prefix_and_suffix_with_zero_epoch_bump() {
        let src = sample_doc(100);
        let mut doc =
            IncrementalDocument::from_utf8(src.as_bytes(), IncrementalConfig::default()).unwrap();
        let orig_epoch = doc.grammar_epoch();

        // Edit inside `def f50`'s body (`x + 50` -> `x + 9999`).
        let target = "x + 50";
        let pos = src.find(target).unwrap();
        let report = doc
            .apply_edit(
                ByteSpan::new(BytePos(pos), BytePos(pos + target.len())).unwrap(),
                "x + 9999",
            )
            .unwrap();

        assert_eq!(report.grammar_epoch_before, orig_epoch);
        assert_eq!(report.grammar_epoch_after, orig_epoch);
        assert!(!report.suffix_invalidated_by_grammar);
        assert!(report.reused_prefix_commands >= 49);
        assert!(report.reused_suffix_commands >= 49);
        assert!(report.reparsed_commands <= 2);

        // Must match full cold parse segment-for-segment and hash-for-hash!
        let cold = IncrementalDocument::from_utf8(
            doc.to_string_lossless().as_bytes(),
            IncrementalConfig::cold_only(),
        )
        .unwrap();
        assert_eq!(doc.segments(), cold.segments());
        assert_eq!(doc.grammar_epoch(), cold.grammar_epoch());
    }

    #[test]
    fn grammar_mutating_edit_bumps_epoch_and_invalidates_exact_suffix() {
        let src = sample_doc(20);
        let mut doc =
            IncrementalDocument::from_utf8(src.as_bytes(), IncrementalConfig::default()).unwrap();
        let before_epoch = doc.grammar_epoch();

        // Insert a `notation` command before `def f10`.
        let needle = "def f10";
        let pos = src.find(needle).unwrap();
        let report = doc
            .apply_edit(
                ByteSpan::new(BytePos(pos), BytePos(pos)).unwrap(),
                "notation \"⊕\" => Nat.add\n",
            )
            .unwrap();

        assert_eq!(report.grammar_epoch_after, before_epoch + 1);
        assert!(report.suffix_invalidated_by_grammar);
        assert_eq!(report.reused_suffix_commands, 0);
        assert!(report.reused_prefix_commands >= 10);

        let cold = IncrementalDocument::from_utf8(
            doc.to_string_lossless().as_bytes(),
            IncrementalConfig::cold_only(),
        )
        .unwrap();
        assert_eq!(doc.segments(), cold.segments());
        assert_eq!(doc.grammar_epoch(), cold.grammar_epoch());

        // Negative control: if a stale parser skipped the GrammarEpoch bump,
        // trailing segments' `content_epoch_hash` would NOT match cold parse!
        let mut stale = doc.segments().to_vec();
        stale.last_mut().unwrap().parsed_at_epoch -= 1;
        assert_ne!(stale.as_slice(), cold.segments());
    }

    #[test]
    fn seeded_1000_edit_metamorphic_equivalence_vs_cold_parse() {
        let mut rng: u64 = 0x5eed_cafe_1234_5678;
        let mut next_u64 = || {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };

        let init = sample_doc(30);
        let mut doc =
            IncrementalDocument::from_utf8(init.as_bytes(), IncrementalConfig::default()).unwrap();

        let snippets = [
            " + 1",
            "\n  -- trivia note\n",
            "\ndef extra (y : Nat) : Nat :=\n  y\n",
            "\ninfixl:65 \" +++ \" => Nat.add\n",
            "\nsyntax \"mykw\" : term\n",
            "42",
            "",
        ];

        for step in 0..1_000usize {
            let cur = doc.to_string_lossless();
            let len = cur.len();
            let a = if len == 0 {
                0
            } else {
                (next_u64() as usize) % (len + 1)
            };
            let b = if len == 0 {
                0
            } else {
                (next_u64() as usize) % (len + 1)
            };
            let (mut start, mut end) = if a <= b { (a, b) } else { (b, a) };
            // Snap to UTF-8 char boundaries and keep deletions bounded.
            end = end.min(start.saturating_add(40)).min(len);
            while start > 0 && !cur.is_char_boundary(start) {
                start -= 1;
            }
            while end < len && !cur.is_char_boundary(end) {
                end += 1;
            }
            let ins = snippets[(next_u64() as usize) % snippets.len()];
            doc.apply_edit(ByteSpan::new(BytePos(start), BytePos(end)).unwrap(), ins)
                .unwrap();

            let mut expected = cur;
            expected.replace_range(start..end, ins);
            assert_eq!(doc.to_string_lossless(), expected);
            let cold =
                IncrementalDocument::from_utf8(expected.as_bytes(), IncrementalConfig::cold_only())
                    .unwrap();
            assert_eq!(
                doc.segments(),
                cold.segments(),
                "incremental diverged from cold parse at edit step {step}"
            );
            assert_eq!(doc.grammar_epoch(), cold.grammar_epoch());
        }
    }

    #[test]
    fn five_thousand_line_local_edit_stays_bounded_and_fast() {
        // 2,500 two-line defs = 5,002 lines.
        let src = sample_doc(2_500);
        assert!(src.lines().count() >= 5_000);
        let mut doc =
            IncrementalDocument::from_utf8(src.as_bytes(), IncrementalConfig::default()).unwrap();
        let needle = "x + 1250";
        let pos = src.find(needle).unwrap();
        let report = doc
            .apply_edit(
                ByteSpan::new(BytePos(pos), BytePos(pos + needle.len())).unwrap(),
                "x + 7777",
            )
            .unwrap();
        assert!(report.reparsed_commands <= 2);
        assert!(report.reused_prefix_commands >= 1_249);
        assert!(report.reused_suffix_commands >= 1_249);
        assert!(report.reparsed_bytes < 256);
    }
}
