//! The pin's inline hints (`MessageData.hint`, vendored `src/Lean/Meta/Hint.lean`): the text a
//! suggested edit prints as, either an `[apply]` line or a character, word or whole-text diff
//! drawn with combining strokes, over the histogram diff of `src/Lean/Util/Diff.lean`.
use std::collections::BTreeMap;

/// The longest text a diff is drawn for, in characters. The pin has no bound; past this one the
/// hint is refused, never shortened. It also bounds [`lcs`]'s recursion.
const MAX_DIFF_CHARS: usize = 2048;

/// `Hint: {title}` with the edit from `written` to `replacement` drawn as a diff
/// (`mkSuggestionsMessage` with one suggestion of automatic granularity), or `None` past
/// [`MAX_DIFF_CHARS`].
pub(super) fn replacement(title: &str, written: &str, replacement: &str) -> Option<String> {
    if written.chars().count() > MAX_DIFF_CHARS || replacement.chars().count() > MAX_DIFF_CHARS {
        return None;
    }
    let diff = diff_text(written, replacement);
    // `MessageData.nestD` indents the suggestion's own line breaks as well.
    Some(format!(
        "\n\nHint: {title}\n  {}",
        diff.replace('\n', "\n  ")
    ))
}

/// The edit from `old` to `new` as the pin draws it.
pub(super) fn diff_text(old: &str, new: &str) -> String {
    mk_diff_string(&readable_diff(old, new))
}

/// `Hint: {title}` with the text it inserts (`diffGranularity := .none`).
pub(super) fn insertion(title: &str, text: &str) -> String {
    format!("\n\nHint: {title}\n  [apply] {text}")
}

/// `Linter.mkSinceHint` (`src/Lean/Linter/Deprecated.lean:51-60`): the clause it offers carries
/// today's date.
pub(crate) fn since() -> String {
    insertion(
        "Add the current date:",
        &format!("(since := \"{}\")", crate::local_date::today()),
    )
}

/// `Lean.Diff.Action` (`src/Lean/Util/Diff.lean:16-19`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DiffAction {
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

/// An element of a diffed text, with the hash the pin's `Std.HashMap` places it by.
trait Element: Clone + Eq + Ord {
    fn pin_hash(&self) -> u64;
}

impl Element for char {
    /// `instance : Hashable Char` (`src/Init/Data/Hashable.lean:61`).
    fn pin_hash(&self) -> u64 {
        u64::from(u32::from(*self))
    }
}

impl Element for String {
    fn pin_hash(&self) -> u64 {
        fln_core::lean_hash::string_hash(self)
    }
}

/// The order `Std.HashMap.toList` lists distinct `keys` in after they were inserted in this
/// order into an empty map: `lcs` keeps the first of equally rare elements it meets there.
/// Sixteen buckets at first, twice as many past a load of three quarters, a new entry at its
/// bucket's head (`src/Std/Data/DHashMap/Internal/Defs.lean`, `mkIdx` in `Internal/Index.lean`).
fn hash_map_order<'a, T: Element>(keys: &[&'a T]) -> Vec<&'a T> {
    fn place<'a, T: Element>(buckets: &mut [Vec<&'a T>], key: &'a T) {
        let hash = key.pin_hash();
        let fold = hash ^ (hash >> 32);
        let index = (fold ^ (fold >> 16)) as usize & (buckets.len() - 1);
        buckets[index].insert(0, key);
    }
    let mut buckets: Vec<Vec<&'a T>> = vec![Vec::new(); 16];
    for (inserted, key) in keys.iter().enumerate() {
        place(&mut buckets, key);
        if (inserted + 1) * 4 / 3 > buckets.len() {
            let mut wider: Vec<Vec<&'a T>> = vec![Vec::new(); buckets.len() * 2];
            for key in buckets.into_iter().flatten() {
                place(&mut wider, key);
            }
            buckets = wider;
        }
    }
    buckets.into_iter().flatten().collect()
}

/// `Lean.Diff.lcs` (`src/Lean/Util/Diff.lean:142-165`).
fn lcs<T: Element>(left: &[T], right: &[T]) -> Vec<T> {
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

    if left_core.is_empty() || right_core.is_empty() {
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
    for key in hash_map_order(&order) {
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

    let left_before = lcs(&left_core[..li], &right_core[..ri]);
    let right_after = lcs(&left_core[li + 1..], &right_core[ri + 1..]);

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
fn diff<T: Element>(original: &[T], edited: &[T]) -> Vec<(DiffAction, T)> {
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
    let ds = lcs(original, edited);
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

/// `Char.isWhitespace` (`src/Init/Data/Char/Basic.lean`): four characters, not Unicode's class.
fn is_space(ch: char) -> bool {
    matches!(ch, ' ' | '\t' | '\r' | '\n')
}

/// `splitWords` (`src/Lean/Meta/Hint.lean:392-405`).
fn split_words(s: &str) -> (Vec<String>, Vec<String>) {
    let mut words = Vec::new();
    let mut wss = Vec::new();
    let mut word_start = 0;
    let mut iter = s.char_indices().peekable();
    while let Some((idx, ch)) = iter.next() {
        if is_space(ch) {
            words.push(s[word_start..idx].to_owned());
            let ws_start = idx;
            let mut ws_end = idx + ch.len_utf8();
            while let Some(&(next_idx, next_ch)) = iter.peek() {
                if is_space(next_ch) {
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
fn readable_diff(s: &str, s_prime: &str) -> Vec<(DiffAction, String)> {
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
fn mk_diff_string(ds: &[(DiffAction, String)]) -> String {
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

#[cfg(test)]
mod tests {
    use super::{diff_text, insertion, replacement};

    /// `Lean.Meta.Hint.readableDiff` of the pinned Lean 4.36.0 on each pair, each part marked
    /// `+`, `-` or `=`. The first four depend on the order the pin's hash map lists equally rare
    /// characters in, and the last three on how it splits words.
    #[test]
    fn diffs_are_the_pins() {
        const PINNED: &[(&str, &str, &[&str])] = &[
            (
                "true_iff_false",
                "false_ne_true",
                &["-true_iff_false", "+false_ne_true"],
            ),
            ("or", "iff_false_intro", &["-or", "+iff_false_intro"]),
            (
                "intersperse_single",
                "leftpad",
                &["-intersperse_sing", "=le", "+ftpad"],
            ),
            (
                "true_imp_iff",
                "mem_append_left",
                &["-true_imp_iff", "+mem_append_left"],
            ),
            ("Subtype.eq", "Subtype.ext", &["=Subtype.e", "-q", "+xt"]),
            (
                "PUnit.subsingleton",
                "PUnit.ext",
                &["-PUnit.subsingleton", "+PUnit.ext"],
            ),
            ("if_pos", "ite_eq_left", &["-if_pos", "+ite_eq_left"]),
            ("th'", "th", &["=th", "-'"]),
            (
                "foo  only fun rw => Nat.add_comm,  simp",
                "foo  only  only => Nat.add_comm,",
                &[
                    "=foo  only ",
                    "+ ",
                    "-fun rw",
                    "+only",
                    "= => Nat.add_comm,",
                    "-  simp",
                ],
            ),
            (
                "bar  rw rw x at fun Nat.add_comm, =>  foo",
                "bar  rw at x at fun Nat.add_comm, => foo",
                &[
                    "=bar  rw ",
                    "-rw",
                    "+at",
                    "= x at fun Nat.add_comm, => ",
                    "- ",
                    "=foo",
                ],
            ),
            (
                "x bar exact x  only simp only ←",
                "x exact simp ←",
                &[
                    "=x ",
                    "-bar ",
                    "=exact ",
                    "-x  only ",
                    "=simp ",
                    "-only ",
                    "=←",
                ],
            ),
        ];
        for (old, new, parts) in PINNED {
            let mut expected = String::new();
            for part in *parts {
                let (kind, text) = part.split_at(1);
                for ch in text.chars() {
                    expected.push(ch);
                    match kind {
                        "+" => expected.push('\u{332}'),
                        "-" => expected.push('\u{335}'),
                        _ => {}
                    }
                }
            }
            assert_eq!(diff_text(old, new), expected, "{old} to {new}");
        }
    }

    #[test]
    fn hints_have_the_pins_layout_and_a_stated_bound() {
        assert_eq!(
            insertion("Add `+typeChanged`:", "+typeChanged"),
            "\n\nHint: Add `+typeChanged`:\n  [apply] +typeChanged"
        );
        assert_eq!(
            replacement("Replace the deprecated name:", "th'", "th").as_deref(),
            Some("\n\nHint: Replace the deprecated name:\n  th'\u{335}")
        );
        let long = "a".repeat(super::MAX_DIFF_CHARS + 1);
        assert_eq!(
            replacement("Replace the deprecated name:", &long, "a"),
            None
        );
    }
}
