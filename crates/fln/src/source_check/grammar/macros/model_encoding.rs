//! Lossless text fields shared by the pinned extractor and runtime comparison.

use fln_core::name::{LeafView, Name};
use std::fmt::Write;

fn hex(bytes: &[u8]) -> String {
    let mut result = String::with_capacity(bytes.len().saturating_mul(2));
    for byte in bytes {
        write!(result, "{byte:02x}").expect("String formatting cannot fail");
    }
    result
}

fn unhex(text: &str) -> Option<Vec<u8>> {
    if !text.len().is_multiple_of(2) {
        return None;
    }
    text.as_bytes()
        .as_chunks::<2>()
        .0
        .iter()
        .map(|pair| {
            let nibble = |byte| match byte {
                b'0'..=b'9' => Some(byte - b'0'),
                b'a'..=b'f' => Some(byte - b'a' + 10),
                _ => None,
            };
            Some(nibble(pair[0])? * 16 + nibble(pair[1])?)
        })
        .collect()
}

pub(super) fn name(value: &Name) -> String {
    let mut components = Vec::new();
    let mut value = value.clone();
    while !value.is_anonymous() {
        assert!(
            !value.component_overflowed(),
            "pinned name component is representable"
        );
        components.push(match value.leaf_view() {
            LeafView::Str(text) => format!("s{}", hex(text.as_bytes())),
            LeafView::Num(number) => format!("n{number}"),
            LeafView::Anonymous => unreachable!(),
        });
        value = value.parent();
    }
    components.push("a".to_owned());
    components.reverse();
    components.join("/")
}

pub(super) fn decode_name(text: &str) -> Option<Name> {
    let mut parts = text.split('/');
    if parts.next()? != "a" {
        return None;
    }
    let mut result = Name::anonymous();
    for part in parts {
        result = if let Some(text) = part.strip_prefix('s') {
            Name::str(result, String::from_utf8(unhex(text)?).ok()?)
        } else {
            let number = part.strip_prefix('n')?;
            Name::num(result, number.parse().ok()?)
        };
    }
    Some(result)
}

pub(super) enum External<'a> {
    Adhoc(&'a Name),
    Inline(&'a Name, &'a str),
    Standard(&'a Name, &'a str),
    Opaque,
}

pub(super) fn externs<'a>(entries: Option<impl IntoIterator<Item = External<'a>>>) -> String {
    let Some(entries) = entries else {
        return "-".to_owned();
    };
    let mut result = "+".to_owned();
    for entry in entries {
        result.push('|');
        match entry {
            External::Adhoc(backend) => write!(result, "a:{}", name(backend)),
            External::Inline(backend, pattern) => {
                write!(result, "i:{}:{}", name(backend), hex(pattern.as_bytes()))
            }
            External::Standard(backend, symbol) => {
                write!(result, "s:{}:{}", name(backend), hex(symbol.as_bytes()))
            }
            External::Opaque => write!(result, "o"),
        }
        .expect("String formatting cannot fail");
    }
    result
}
