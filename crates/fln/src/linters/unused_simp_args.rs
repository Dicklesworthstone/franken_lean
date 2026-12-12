//! `linter.unusedSimpArgs` (vendored `src/Lean/Linter/UnusedSimpArgs.lean`
//! and `src/Lean/Meta/Hint.lean`).
//!
//! Renders unused-argument warnings and `[apply]` suggestions (`diffGranularity := .none`
//! in Lean v4.36.0) for explicit `simp [...]` / `simp_all [...]` call sites recorded by
//! elaboration.
use crate::linters::Lint;
use crate::unused_variables::linter_value;
use fln_core::options::KVMap;
use fln_elab::source::scope::simp::lint::SimpCallLint;

#[cfg(test)]
mod diff {
    use std::collections::BTreeMap;

    /// `Lean.Diff.Action` (`src/Lean/Util/Diff.lean:16-19`).
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub(super) enum DiffAction {
        Insert,
        Delete,
        Skip,
    }

    /// Histogram entry matching `Lean.Diff.Histogram.Entry` (`Diff.lean:56-68`).
    struct HistEntry {
        left_count: usize,
        left_index: Option<usize>,
        right_count: usize,
        right_index: Option<usize>,
    }

    /// `Lean.Diff.lcs` (`src/Lean/Util/Diff.lean:142-165`), deterministic over `Ord` keys.
    fn lcs<T: Clone + Eq + Ord>(left: &[T], right: &[T], depth: usize) -> Vec<T> {
        // matchPrefix
        let mut pref_len = 0;
        while pref_len < left.len() && pref_len < right.len() && left[pref_len] == right[pref_len] {
            pref_len += 1;
        }
        let pref = &left[..pref_len];
        let left_mid = &left[pref_len..];
        let right_mid = &right[pref_len..];

        // matchSuffix
        let mut suff_len = 0;
        while suff_len < left_mid.len()
            && suff_len < right_mid.len()
            && left_mid[left_mid.len() - 1 - suff_len] == right_mid[right_mid.len() - 1 - suff_len]
        {
            suff_len += 1;
        }
        let left_core = &left_mid[..left_mid.len() - suff_len];
        let right_core = &right_mid[..right_mid.len() - suff_len];
        let suff = &left_mid[left_mid.len() - suff_len..];

        if left_core.is_empty() || right_core.is_empty() || depth == 0 {
            let mut out = Vec::with_capacity(pref.len() + suff.len());
            out.extend_from_slice(pref);
            out.extend_from_slice(suff);
            return out;
        }

        let mut hist: BTreeMap<&T, HistEntry> = BTreeMap::new();
        let mut order: Vec<&T> = Vec::new();
        for (i, val) in left_core.iter().enumerate() {
            if let Some(entry) = hist.get_mut(val) {
                entry.left_count += 1;
                entry.left_index = Some(i);
            } else {
                order.push(val);
                hist.insert(
                    val,
                    HistEntry {
                        left_count: 1,
                        left_index: Some(i),
                        right_count: 0,
                        right_index: None,
                    },
                );
            }
        }
        for (i, val) in right_core.iter().enumerate() {
            if let Some(entry) = hist.get_mut(val) {
                // Mirrors `Histogram.addRight` (`Diff.lean:104`), which uses `x.leftCount + 1`.
                entry.right_count = entry.left_count + 1;
                entry.right_index = Some(i);
            } else {
                order.push(val);
                hist.insert(
                    val,
                    HistEntry {
                        left_count: 0,
                        left_index: None,
                        right_count: 1,
                        right_index: Some(i),
                    },
                );
            }
        }

        let mut best: Option<(usize, &T, usize, usize)> = None;
        for key in order {
            let entry = &hist[key];
            if let (Some(li), Some(ri)) = (entry.left_index, entry.right_index) {
                let score = entry.left_count + entry.right_count;
                match best {
                    None => best = Some((score, key, li, ri)),
                    Some((best_score, _, _, _)) if score < best_score => {
                        best = Some((score, key, li, ri));
                    }
                    _ => {}
                }
            }
        }

        let Some((_, pivot, li, ri)) = best else {
            let mut out = Vec::with_capacity(pref.len() + suff.len());
            out.extend_from_slice(pref);
            out.extend_from_slice(suff);
            return out;
        };

        let left_before = lcs(&left_core[..li], &right_core[..ri], depth - 1);
        let right_after = lcs(&left_core[li + 1..], &right_core[ri + 1..], depth - 1);

        let mut out =
            Vec::with_capacity(pref.len() + left_before.len() + 1 + right_after.len() + suff.len());
        out.extend_from_slice(pref);
        out.extend(left_before);
        out.push(pivot.clone());
        out.extend(right_after);
        out.extend_from_slice(suff);
        out
    }

    /// `Lean.Diff.diff` (`src/Lean/Util/Diff.lean:170-198`).
    fn diff<T: Clone + Eq + Ord>(original: &[T], edited: &[T]) -> Vec<(DiffAction, T)> {
        if original.is_empty() {
            return edited
                .iter()
                .cloned()
                .map(|x| (DiffAction::Insert, x))
                .collect();
        }
        if edited.is_empty() {
            return original
                .iter()
                .cloned()
                .map(|x| (DiffAction::Delete, x))
                .collect();
        }
        let ds = lcs(original, edited, 64);
        let mut out = Vec::with_capacity(original.len() + edited.len());
        let mut i = 0;
        let mut j = 0;
        for d in ds {
            while i < original.len() && original[i] != d {
                out.push((DiffAction::Delete, original[i].clone()));
                i += 1;
            }
            while j < edited.len() && edited[j] != d {
                out.push((DiffAction::Insert, edited[j].clone()));
                j += 1;
            }
            out.push((DiffAction::Skip, d));
            i += 1;
            j += 1;
        }
        while i < original.len() {
            out.push((DiffAction::Delete, original[i].clone()));
            i += 1;
        }
        while j < edited.len() {
            out.push((DiffAction::Insert, edited[j].clone()));
            j += 1;
        }
        out
    }

    /// `joinEdits` (`src/Lean/Meta/Hint.lean:407-418`).
    fn join_edits<T>(ds: Vec<(DiffAction, T)>) -> Vec<(DiffAction, Vec<T>)> {
        let mut acc: Vec<(DiffAction, Vec<T>)> = Vec::new();
        for (act, item) in ds {
            if let Some((last_act, items)) = acc.last_mut()
                && *last_act == act
            {
                items.push(item);
            } else {
                acc.push((act, vec![item]));
            }
        }
        acc
    }

    fn join_char_diff(d: Vec<(DiffAction, char)>) -> Vec<(DiffAction, String)> {
        join_edits(d)
            .into_iter()
            .map(|(act, cs)| (act, cs.into_iter().collect()))
            .collect()
    }

    /// `splitWords` (`src/Lean/Meta/Hint.lean:392-405`).
    fn split_words(s: &str) -> (Vec<String>, Vec<String>) {
        let mut words = Vec::new();
        let mut wss = Vec::new();
        let mut word_start = 0;
        let mut iter = s.char_indices().peekable();
        while let Some((idx, ch)) = iter.next() {
            if ch.is_whitespace() {
                words.push(s[word_start..idx].to_owned());
                let ws_start = idx;
                let mut ws_end = idx + ch.len_utf8();
                while let Some(&(next_idx, next_ch)) = iter.peek() {
                    if next_ch.is_whitespace() {
                        ws_end = next_idx + next_ch.len_utf8();
                        iter.next();
                    } else {
                        break;
                    }
                }
                wss.push(s[ws_start..ws_end].to_owned());
                word_start = ws_end;
            }
        }
        words.push(s[word_start..].to_owned());
        (words, wss)
    }

    /// `mkWhitespaceDiff` (`src/Lean/Meta/Hint.lean:383-387`).
    fn mk_whitespace_diff(old_ws: &str, new_ws: &str) -> Vec<(DiffAction, String)> {
        if !old_ws.contains('\n') {
            let old_chars: Vec<char> = old_ws.chars().collect();
            let new_chars: Vec<char> = new_ws.chars().collect();
            join_char_diff(diff(&old_chars, &new_chars))
        } else {
            vec![(DiffAction::Skip, new_ws.to_owned())]
        }
    }

    /// `wordDiff` (`src/Lean/Meta/Hint.lean:300-371`).
    fn word_diff(s: &str, s_prime: &str) -> Vec<(DiffAction, String)> {
        let (words, wss) = split_words(s);
        let (words_prime, wss_prime) = split_words(s_prime);
        let d = diff(&words, &words_prime);
        let mut with_ws: Vec<(DiffAction, String)> = Vec::new();
        let mut wss_idx = 0usize;
        let mut wss_prime_idx = 0usize;
        let mut in_subst = false;
        for diff_idx in 0..d.len() {
            let (a1, ref s1) = d[diff_idx];
            with_ws.push((a1, s1.clone()));
            if let Some((a2, _)) = d.get(diff_idx + 1) {
                match (a1, *a2) {
                    (DiffAction::Skip, DiffAction::Delete) => {
                        let ws = wss.get(wss_idx).map(String::as_str).unwrap_or("");
                        if let Some(ws_prime) = wss_prime.get(wss_prime_idx) {
                            with_ws.extend(mk_whitespace_diff(ws, ws_prime));
                        } else {
                            with_ws.push((DiffAction::Delete, ws.to_owned()));
                        }
                        wss_idx += 1;
                        wss_prime_idx += 1;
                    }
                    (DiffAction::Skip, DiffAction::Skip | DiffAction::Insert) => {
                        let ws_prime = wss_prime
                            .get(wss_prime_idx)
                            .map(String::as_str)
                            .unwrap_or("");
                        if let Some(ws) = wss.get(wss_idx) {
                            with_ws.extend(mk_whitespace_diff(ws, ws_prime));
                        } else {
                            with_ws.push((DiffAction::Insert, ws_prime.to_owned()));
                        }
                        wss_idx += 1;
                        wss_prime_idx += 1;
                    }
                    (DiffAction::Insert, DiffAction::Insert) => {
                        let ws = wss_prime
                            .get(wss_prime_idx)
                            .map(String::as_str)
                            .unwrap_or("");
                        with_ws.push((DiffAction::Insert, ws.to_owned()));
                        wss_prime_idx += 1;
                    }
                    (DiffAction::Insert, DiffAction::Skip) => {
                        let ws_prime = wss_prime
                            .get(wss_prime_idx)
                            .map(String::as_str)
                            .unwrap_or("");
                        if in_subst {
                            let ws = wss.get(wss_idx).map(String::as_str).unwrap_or("");
                            with_ws.extend(mk_whitespace_diff(ws, ws_prime));
                        } else {
                            with_ws.push((DiffAction::Insert, ws_prime.to_owned()));
                        }
                        wss_prime_idx += 1;
                        if in_subst {
                            wss_idx += 1;
                        }
                        in_subst = false;
                    }
                    (DiffAction::Delete, DiffAction::Delete) => {
                        let ws = wss.get(wss_idx).map(String::as_str).unwrap_or("");
                        with_ws.push((DiffAction::Delete, ws.to_owned()));
                        wss_idx += 1;
                    }
                    (DiffAction::Delete, DiffAction::Skip) => {
                        let ws = wss.get(wss_idx).map(String::as_str).unwrap_or("");
                        if !in_subst && !ws.contains('\n') {
                            with_ws.push((DiffAction::Delete, ws.to_owned()));
                            wss_idx += 1;
                        }
                        if in_subst {
                            wss_prime_idx += 1;
                        }
                        in_subst = false;
                    }
                    (DiffAction::Insert, DiffAction::Delete)
                    | (DiffAction::Delete, DiffAction::Insert) => {
                        in_subst = true;
                    }
                }
            }
        }
        join_edits(with_ws)
            .into_iter()
            .map(|(act, ss)| (act, ss.concat()))
            .collect()
    }

    /// `Lean.Meta.Hint.readableDiff` with default `.auto` granularity
    /// (`src/Lean/Meta/Hint.lean:259-284`).
    pub(super) fn readable_diff(s: &str, s_prime: &str) -> Vec<(DiffAction, String)> {
        let len_s = s.chars().count();
        let len_s_prime = s_prime.chars().count();
        let min_length = len_s.min(len_s_prime);
        let max_char_diff_distance = min_length / 5;
        let max_word_diff_distance = min_length / 2 + len_s.max(len_s_prime) / 2;

        let chars_s: Vec<char> = s.chars().collect();
        let chars_s_prime: Vec<char> = s_prime.chars().collect();
        let char_diff_raw = diff(&chars_s, &chars_s_prime);
        let approx_edit_distance = char_diff_raw
            .iter()
            .filter(|(act, _)| *act != DiffAction::Skip)
            .count();
        let char_arr_diff = join_edits(char_diff_raw);

        if char_arr_diff.len() <= 3 || approx_edit_distance <= max_char_diff_distance {
            char_arr_diff
                .into_iter()
                .map(|(act, cs)| (act, cs.into_iter().collect()))
                .collect()
        } else if approx_edit_distance <= max_word_diff_distance {
            word_diff(s, s_prime)
        } else {
            vec![
                (DiffAction::Delete, s.to_owned()),
                (DiffAction::Insert, s_prime.to_owned()),
            ]
        }
    }

    /// `Lean.Meta.Hint.mkDiffString` (`src/Lean/Meta/Hint.lean:197-202`).
    pub(super) fn mk_diff_string(ds: &[(DiffAction, String)]) -> String {
        let mut out = String::new();
        for (act, text) in ds {
            match act {
                DiffAction::Insert => {
                    for ch in text.chars() {
                        out.push(ch);
                        out.push('\u{0332}');
                    }
                }
                DiffAction::Delete => {
                    for ch in text.chars() {
                        out.push(ch);
                        out.push('\u{0335}');
                    }
                }
                DiffAction::Skip => out.push_str(text),
            }
        }
        out
    }
}

/// Format one simp argument as Lean's `PrettyPrinter` renders `argStx`.
fn pretty_arg(raw: &str, is_inv: bool) -> String {
    let trimmed = raw.trim();
    if is_inv {
        let rest = trimmed
            .strip_prefix('←')
            .or_else(|| trimmed.strip_prefix("<-"))
            .unwrap_or(trimmed)
            .trim_start();
        format!("← {rest}")
    } else if let Some(rest) = trimmed.strip_prefix('-') {
        format!("-{}", rest.trim_start())
    } else {
        trimmed.to_owned()
    }
}

/// Emit `linter.unusedSimpArgs` warnings for one command's collected [`SimpCallLint`]s.
/// `normalized_command` is the command slice with CRLF already normalized to LF so byte
/// offsets match `SourceInfo::Original` positions.
pub(crate) fn unused_simp_args(
    normalized_command: &str,
    calls: &[SimpCallLint],
    options: &KVMap,
) -> Vec<Lint> {
    if !linter_value(options, &["linter", "unusedSimpArgs"]) {
        return Vec::new();
    }
    let mut warnings = Vec::new();
    for call in calls {
        if call.poisoned || call.args.is_empty() {
            continue;
        }
        if !call.args.iter().any(|arg| !arg.used) {
            continue;
        }
        if call.tactic_start > call.params_start
            || call.params_start >= call.params_end
            || call.params_end > call.tactic_end
            || call.tactic_end > normalized_command.len()
        {
            continue;
        }
        let Some(tactic_slice) = normalized_command.get(call.tactic_start..call.tactic_end) else {
            continue;
        };
        let Some(params_slice) = normalized_command.get(call.params_start..call.params_end) else {
            continue;
        };
        let expected_kw = if call.is_simp_all { "simp_all" } else { "simp" };
        if !tactic_slice.starts_with(expected_kw)
            || !params_slice.starts_with('[')
            || !params_slice.ends_with(']')
            || tactic_slice.contains('\n')
            || tactic_slice.contains('\r')
            || tactic_slice.contains("--")
            || tactic_slice.contains("/-")
        {
            continue;
        }
        let Some(prefix_raw) = normalized_command.get(call.tactic_start..call.params_start) else {
            continue;
        };
        let Some(suffix_raw) = normalized_command.get(call.params_end..call.tactic_end) else {
            continue;
        };
        let prefix_pp: String = prefix_raw.split_whitespace().collect::<Vec<_>>().join(" ");
        let suffix_pp: String = suffix_raw.split_whitespace().collect::<Vec<_>>().join(" ");

        let mut arg_pretty = Vec::with_capacity(call.args.len());
        let mut spans_valid = true;
        for arg in &call.args {
            if arg.start <= call.params_start || arg.end >= call.params_end || arg.start > arg.end {
                spans_valid = false;
                break;
            }
            let Some(raw) = normalized_command.get(arg.start..arg.end) else {
                spans_valid = false;
                break;
            };
            arg_pretty.push(pretty_arg(raw, arg.is_inv));
        }
        if !spans_valid {
            continue;
        }

        for (index, arg) in call.args.iter().enumerate() {
            if arg.used {
                continue;
            }
            let remaining: Vec<&str> = arg_pretty
                .iter()
                .enumerate()
                .filter_map(|(j, text)| (j != index).then_some(text.as_str()))
                .collect();
            let new_text = if remaining.is_empty() {
                if suffix_pp.is_empty() {
                    prefix_pp.clone()
                } else {
                    format!("{prefix_pp} {suffix_pp}")
                }
            } else {
                let joined = remaining.join(", ");
                if suffix_pp.is_empty() {
                    format!("{prefix_pp} [{joined}]")
                } else {
                    format!("{prefix_pp} [{joined}] {suffix_pp}")
                }
            };
            let mut message = format!(
                "This simp argument is unused:\n  {}\n\nHint: Omit it from the simp argument list.\n  [apply] {new_text}",
                arg_pretty[index]
            );
            if arg.is_inv {
                message.push_str(
                    "\n\nNote: Simp arguments with `←` have the additional effect of removing the \
                     other direction from the simp set, even if the simp argument itself is \
                     unused. If the hint above does not work, try replacing `←` with `-` to only \
                     get that effect and silence this warning.",
                );
            }
            message.push_str(
                "\n\nNote: This linter can be disabled with `set_option linter.unusedSimpArgs false`",
            );
            warnings.push(Lint {
                at: arg.start,
                message,
            });
        }
    }
    warnings
}

#[cfg(test)]
mod tests {
    use super::diff::{mk_diff_string, readable_diff};

    fn diff_text(old: &str, new: &str) -> String {
        mk_diff_string(&readable_diff(old, new))
    }

    #[test]
    fn matches_pin_diffs_across_all_probed_shapes() {
        // 12559.lean
        assert_eq!(
            diff_text("simp [False]", "simp"),
            "simp \u{0335}[\u{0335}F\u{0335}a\u{0335}l\u{0335}s\u{0335}e\u{0335}]\u{0335}"
        );
        // 968.lean
        assert_eq!(
            diff_text(
                "simp only [and_comm, and_left_comm, and_assoc]",
                "simp only [and_comm, and_left_comm]"
            ),
            "simp only [and_comm, and_left_comm,\u{0335} \u{0335}a\u{0335}n\u{0335}d\u{0335}_\u{0335}a\u{0335}s\u{0335}s\u{0335}o\u{0335}c\u{0335}]"
        );
        // simpRwBug.lean
        assert_eq!(
            diff_text("simp [Nat.add_assoc, ih]", "simp [Nat.add_assoc]"),
            "simp [Nat.add_assoc,\u{0335} \u{0335}i\u{0335}h\u{0335}]"
        );
        // Probe t1: ASCII <- arrow omitted
        assert_eq!(
            diff_text("simp [<- Nat.add_comm, h]", "simp [h]"),
            "simp [<\u{0335}-\u{0335} \u{0335}N\u{0335}a\u{0335}t\u{0335}.\u{0335}a\u{0335}d\u{0335}d\u{0335}_\u{0335}c\u{0335}o\u{0335}m\u{0335}m\u{0335},\u{0335} \u{0335}h]"
        );
        // Probe t2: simp only [x] at h -> simp only at h
        assert_eq!(
            diff_text("simp only [Nat.add_comm] at h", "simp only at h"),
            "simp only [\u{0335}N\u{0335}a\u{0335}t\u{0335}.\u{0335}a\u{0335}d\u{0335}d\u{0335}_\u{0335}c\u{0335}o\u{0335}m\u{0335}m\u{0335}]\u{0335} \u{0335}at h"
        );
        // Probe t3: remaining arg <- h pretty-prints as ← h
        assert_eq!(
            diff_text("simp [Nat.add_comm, <- h]", "simp [← h]"),
            "simp [\u{0335}N\u{0335}a\u{0335}t\u{0335}.\u{0335}a\u{0335}d\u{0335}d\u{0335}_\u{0335}c\u{0335}o\u{0335}m\u{0335}m\u{0335},\u{0335} \u{0335}<\u{0335}-\u{0335}[\u{0332}←\u{0332} h]"
        );
        // Probe t4: shared prefix Nat.add_ and suffix zero
        assert_eq!(
            diff_text(
                "simp [-Nat.add_zero, Nat.add_comm, Nat.add_zero]",
                "simp [-Nat.add_zero, Nat.add_zero]"
            ),
            "simp [-Nat.add_zero, Nat.add_c\u{0335}o\u{0335}m\u{0335}m\u{0335},\u{0335} \u{0335}N\u{0335}a\u{0335}t\u{0335}.\u{0335}a\u{0335}d\u{0335}d\u{0335}_\u{0335}zero]"
        );
        // Probe t5: at h |-
        assert_eq!(
            diff_text("simp [Nat.add_comm] at h |-", "simp at h |-"),
            "simp [\u{0335}N\u{0335}a\u{0335}t\u{0335}.\u{0335}a\u{0335}d\u{0335}d\u{0335}_\u{0335}c\u{0335}o\u{0335}m\u{0335}m\u{0335}]\u{0335} \u{0335}at h |-"
        );
    }
}
