//! Route captured diagnostics before display, preserving command order.
use fln_parse::command_scope::guard_spec::{Action, GuardSpec, Severity};

pub(super) struct Buffer<'a> {
    pub spec: &'a GuardSpec,
    pub checked: Vec<String>,
    pub from_check: bool,
    /// A checked trace has an actual producer; an expected trace alone does not.
    pub has_trace: bool,
}

pub(super) type Guards<'a> = std::collections::BTreeMap<usize, Buffer<'a>>;

impl<'a> Buffer<'a> {
    pub fn new(spec: &'a GuardSpec) -> Self {
        Self {
            spec,
            checked: Vec::new(),
            from_check: false,
            has_trace: false,
        }
    }

    /// False delegates to the original positioned/import-aware warning sink.
    pub fn warning(&mut self, message: &str) -> bool {
        match self.spec.action(Severity::Warning) {
            Action::Check => {
                self.checked.push(super::guard_message("warning", message));
                true
            }
            Action::Drop => true,
            Action::Pass => false,
        }
    }

    /// An error the engine logged for this guard's command, which it logs only when the
    /// guard checks errors and expects one; a mismatch against it is a non-answer.
    pub fn error(&mut self, message: &str) -> bool {
        match self.spec.action(Severity::Error) {
            Action::Check => {
                self.checked.push(super::guard_message("error", message));
                true
            }
            Action::Drop | Action::Pass => false,
        }
    }

    /// `line` is the original display line, including its final newline.
    pub fn info(&mut self, line: &str, from_check: bool, stdout: &mut String) {
        match self.spec.action(Severity::Info) {
            Action::Check => {
                self.checked
                    .push(super::guard_message("info", line.trim_end_matches('\n')));
                self.from_check |= from_check;
            }
            Action::Drop => {}
            Action::Pass => stdout.push_str(line),
        }
    }

    /// All three policies traverse the bounded formatter. Dropping a message
    /// must not bypass malformed-value checks or formatted-output resource limits.
    pub fn evaluation_target<'b>(
        &'b mut self,
        discarded: &'b mut Vec<String>,
    ) -> Option<&'b mut Vec<String>> {
        match self.spec.action(Severity::Info) {
            Action::Check => Some(&mut self.checked),
            Action::Drop => Some(discarded),
            Action::Pass => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DiffAction {
    Insert,
    Delete,
    Skip,
}

impl DiffAction {
    fn line_prefix(self) -> &'static str {
        match self {
            Self::Delete => "-",
            Self::Insert => "+",
            Self::Skip => " ",
        }
    }
}

const MAX_LCS_DEPTH: usize = 512;

fn histogram_lcs<'a>(left: &[&'a str], right: &[&'a str], depth: usize) -> Vec<&'a str> {
    let mut pref_len = 0;
    while pref_len < left.len() && pref_len < right.len() && left[pref_len] == right[pref_len] {
        pref_len += 1;
    }
    let prefix = &left[..pref_len];
    let left = &left[pref_len..];
    let right = &right[pref_len..];

    let mut suff_len = 0;
    while suff_len < left.len()
        && suff_len < right.len()
        && left[left.len() - 1 - suff_len] == right[right.len() - 1 - suff_len]
    {
        suff_len += 1;
    }
    let suffix = &left[left.len() - suff_len..];
    let left = &left[..left.len() - suff_len];
    let right = &right[..right.len() - suff_len];

    if left.is_empty() || right.is_empty() || depth >= MAX_LCS_DEPTH {
        let mut out = Vec::with_capacity(prefix.len() + suffix.len());
        out.extend_from_slice(prefix);
        out.extend_from_slice(suffix);
        return out;
    }

    struct Entry<'a> {
        line: &'a str,
        left_count: usize,
        left_index: Option<usize>,
        right_count: usize,
        right_index: Option<usize>,
    }

    let mut index_by_line = std::collections::HashMap::<&'a str, usize>::new();
    let mut entries = Vec::<Entry<'a>>::new();
    for (i, &line) in left.iter().enumerate() {
        if let Some(&slot) = index_by_line.get(line) {
            entries[slot].left_count += 1;
            entries[slot].left_index = Some(i);
        } else {
            let slot = entries.len();
            index_by_line.insert(line, slot);
            entries.push(Entry {
                line,
                left_count: 1,
                left_index: Some(i),
                right_count: 0,
                right_index: None,
            });
        }
    }
    for (i, &line) in right.iter().enumerate() {
        if let Some(&slot) = index_by_line.get(line) {
            entries[slot].right_count += 1;
            entries[slot].right_index = Some(i);
        }
    }

    let mut best: Option<(usize, &'a str, usize, usize)> = None;
    for entry in entries {
        if let (Some(li), Some(ri)) = (entry.left_index, entry.right_index) {
            let count = entry.left_count + entry.right_count;
            if best.is_none_or(|(best_count, ..)| count < best_count) {
                best = Some((count, entry.line, li, ri));
            }
        }
    }

    let Some((_, pivot, li, ri)) = best else {
        let mut out = Vec::with_capacity(prefix.len() + suffix.len());
        out.extend_from_slice(prefix);
        out.extend_from_slice(suffix);
        return out;
    };

    let mut out = Vec::with_capacity(prefix.len() + suffix.len() + 1);
    out.extend_from_slice(prefix);
    out.extend(histogram_lcs(&left[..li], &right[..ri], depth + 1));
    out.push(pivot);
    out.extend(histogram_lcs(&left[li + 1..], &right[ri + 1..], depth + 1));
    out.extend_from_slice(suffix);
    out
}

/// Line-by-line histogram diff matching `Lean.Diff.linesToString (Lean.Diff.diff ...)`
/// used by `elabGuardMsgs` when `guard_msgs.diff` is `true` (`Lean/Elab/GuardMsgs.lean:244-246`,
/// `Lean/Util/Diff.lean:170-209`).
pub(super) fn diff_lines(expected: &str, actual: &str) -> String {
    let original: Vec<&str> = expected.split('\n').collect();
    let edited: Vec<&str> = actual.split('\n').collect();
    let common = histogram_lcs(&original, &edited, 0);
    let mut script = Vec::with_capacity(original.len() + edited.len());
    let mut i = 0;
    let mut j = 0;
    for line in common {
        while i < original.len() && original[i] != line {
            script.push((DiffAction::Delete, original[i]));
            i += 1;
        }
        while j < edited.len() && edited[j] != line {
            script.push((DiffAction::Insert, edited[j]));
            j += 1;
        }
        script.push((DiffAction::Skip, line));
        i += 1;
        j += 1;
    }
    while i < original.len() {
        script.push((DiffAction::Delete, original[i]));
        i += 1;
    }
    while j < edited.len() {
        script.push((DiffAction::Insert, edited[j]));
        j += 1;
    }
    let mut out = String::new();
    for (action, line) in script {
        out.push_str(action.line_prefix());
        if !line.is_empty() {
            out.push(' ');
            out.push_str(line);
        }
        out.push('\n');
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_parse::command_scope::guard_spec::Filter;

    fn spec(action: Action) -> GuardSpec {
        GuardSpec {
            filters: vec![Filter {
                action,
                severity: Some(Severity::Info),
            }],
            ..GuardSpec::default()
        }
    }

    #[test]
    fn check_rendering_uncertainty_belongs_only_to_checked_messages() {
        for action in [Action::Check, Action::Drop, Action::Pass] {
            let spec = spec(action);
            let mut buffer = Buffer::new(&spec);
            let mut stdout = "before\n".to_owned();
            buffer.info("x : Nat\n", true, &mut stdout);
            stdout.push_str("after\n");
            assert_eq!(buffer.from_check, action == Action::Check);
            assert_eq!(buffer.checked.len(), usize::from(action == Action::Check));
            assert_eq!(
                stdout,
                if action == Action::Pass {
                    "before\nx : Nat\nafter\n"
                } else {
                    "before\nafter\n"
                }
            );
        }
    }

    #[test]
    fn dropping_formatted_messages_still_charges_the_output_budget() {
        let spec = spec(Action::Drop);
        let mut buffer = Buffer::new(&spec);
        let mut discarded = Vec::new();
        let mut stdout = String::new();
        let mut budget = crate::source_evaluation::FormattedOutputBudget::new(1);
        let result = budget.append(
            "a message too large",
            &mut stdout,
            buffer.evaluation_target(&mut discarded),
        );
        assert!(result.is_err());
        assert!(stdout.is_empty() && buffer.checked.is_empty());
    }

    #[test]
    fn diff_lines_matches_pinned_lean_diff_format() {
        assert_eq!(diff_lines("", "info: 4"), "-\n+ info: 4\n");
        assert_eq!(diff_lines("info: 4", ""), "- info: 4\n+\n");
        assert_eq!(diff_lines("info: 5", "info: 4"), "- info: 5\n+ info: 4\n");
        assert_eq!(
            diff_lines("info: 4", "info: extra\n---\ninfo: 4"),
            "+ info: extra\n+ ---\n  info: 4\n"
        );
    }
}
