// The structural JSON decoder is shared by Full and incremental synchronization.
// Include it in this module so its existing visibility and strict field rules
// remain unchanged; edit application can reuse its private parsing primitives.
include!("json/core.rs");

mod edits;
pub(super) use edits::{Position, byte_offset, position};

/// A synchronous native check emits null in place of an editor version. Only
/// an omitted or null version may inherit the checked snapshot's version.
pub(super) fn diagnostic_version_matches(params: RawField<'_>, version: i64) -> bool {
    match direct_version(params) {
        VersionField::Missing => true,
        VersionField::Valid(current) => current == version,
        VersionField::Invalid => matches!(
            params_object(params),
            RawField::Value(raw) if object_field(raw, "version") == RawField::Value("null")
        ),
    }
}

/// The envelope parser has already verified the complete JSON value. Keep
/// the exact array for the interactive diagnostic decoder.
pub(super) fn diagnostic_array(params: RawField<'_>) -> Option<&str> {
    let RawField::Value(raw) = params_object(params) else {
        return None;
    };
    let RawField::Value(array) = object_field(raw, "diagnostics") else {
        return None;
    };
    array.starts_with('[').then_some(array)
}

pub(super) fn query_position(params: RawField<'_>) -> Result<Position, &'static str> {
    let RawField::Value(params) = params_object(params) else {
        return Err("position parameters require an object");
    };
    edits::position(object_field(params, "position"))
}

pub(super) fn query_range(params: RawField<'_>) -> Result<(Position, Position), &'static str> {
    let RawField::Value(params) = params_object(params) else {
        return Err("range parameters require an object");
    };
    let RawField::Value(range) = object_field(params, "range") else {
        return Err("semantic token range requires one range");
    };
    let start = edits::position(object_field(range, "start"))?;
    let end = edits::position(object_field(range, "end"))?;
    if start > end {
        return Err("semantic token range is reversed");
    }
    Ok((start, end))
}

pub(super) use edits::content_changes_text_from;

mod files;
pub(super) use files::{
    RegistrationReply, registration_reply, supports_file_registration, watched_file_uris,
};

pub(super) mod rpc;
