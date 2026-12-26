//! Exact contracts for native Handle open, text and binary IO leaves.
//!
//! Ordinary writeFile/writeBinFile/withFile/bind bodies stay executable source.
//! Only decorated opaque declarations can select these effectful native rows.

use super::*;

mod bytes;
mod directory;
mod model;
#[cfg(test)]
pub(crate) use bytes::{
    HELPERS as BYTE_HELPERS, WRITE_HELPERS as WRITE_BYTE_HELPERS,
    assert_pin_layouts as assert_pin_byte_layouts, assert_pin_write_dependencies,
};
pub(crate) use bytes::{
    PlatformPredicate, bounded_word_matches, platform_predicate_matches, word_matches,
};
#[cfg(test)]
pub(crate) use directory::HELPERS as DIRECTORY_HELPERS;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Operation {
    Open,
    PutStr,
    GetLine,
    Read,
    Write,
    ReadDir,
    Flush,
    CurrentDir,
    RealPath,
    CreateDir,
    RemoveDir,
    RemoveFile,
    Rename,
    HardLink,
    Metadata,
    SymlinkMetadata,
    IsTty,
    Rewind,
    Truncate,
    Lock,
    TryLock,
    Unlock,
}

impl Operation {
    pub(crate) fn from_name(requested: &Name) -> Option<Self> {
        static NAMED: crate::spelled::Named<Operation> = crate::spelled::Named::new();
        let all = [
            Self::Open,
            Self::PutStr,
            Self::GetLine,
            Self::Read,
            Self::Write,
            Self::ReadDir,
            Self::Flush,
            Self::CurrentDir,
            Self::RealPath,
            Self::CreateDir,
            Self::RemoveDir,
            Self::RemoveFile,
            Self::Rename,
            Self::HardLink,
            Self::Metadata,
            Self::SymlinkMetadata,
            Self::IsTty,
            Self::Rewind,
            Self::Truncate,
            Self::Lock,
            Self::TryLock,
            Self::Unlock,
        ];
        NAMED.find(requested, &all, Self::source_name)
    }

    pub(crate) fn source_name(self) -> Name {
        let label = match self {
            Self::Open => "IO.FS.Handle.mk",
            Self::PutStr => "IO.FS.Handle.putStr",
            Self::GetLine => "IO.FS.Handle.getLine",
            Self::Read => "IO.FS.Handle.read",
            Self::Write => "IO.FS.Handle.write",
            Self::ReadDir => "System.FilePath.readDir",
            Self::Flush => "IO.FS.Handle.flush",
            Self::CurrentDir => "IO.currentDir",
            Self::RealPath => "IO.FS.realPath",
            Self::CreateDir => "IO.FS.createDir",
            Self::RemoveDir => "IO.FS.removeDir",
            Self::RemoveFile => "IO.FS.removeFile",
            Self::Rename => "IO.FS.rename",
            Self::HardLink => "IO.FS.hardLink",
            Self::Metadata => "System.FilePath.metadata",
            Self::SymlinkMetadata => "System.FilePath.symlinkMetadata",
            Self::IsTty => "IO.FS.Handle.isTty",
            Self::Rewind => "IO.FS.Handle.rewind",
            Self::Truncate => "IO.FS.Handle.truncate",
            Self::Lock => "IO.FS.Handle.lock",
            Self::TryLock => "IO.FS.Handle.tryLock",
            Self::Unlock => "IO.FS.Handle.unlock",
        };
        crate::spelled::name(label)
    }

    pub(crate) fn source_arity(self) -> usize {
        match self {
            Self::CurrentDir => 0,
            Self::GetLine
            | Self::ReadDir
            | Self::Flush
            | Self::RealPath
            | Self::CreateDir
            | Self::RemoveDir
            | Self::RemoveFile
            | Self::Metadata
            | Self::SymlinkMetadata
            | Self::IsTty
            | Self::Rewind
            | Self::Truncate
            | Self::Unlock => 1,
            _ => 2,
        }
    }

    pub(crate) fn is_path_mutation(self) -> bool {
        matches!(
            self,
            Self::CreateDir | Self::RemoveDir | Self::RemoveFile | Self::Rename | Self::HardLink
        )
    }

    pub(crate) fn is_path_operation(self) -> bool {
        self.is_path_mutation()
            || matches!(
                self,
                Self::ReadDir
                    | Self::CurrentDir
                    | Self::RealPath
                    | Self::Metadata
                    | Self::SymlinkMetadata
            )
    }

    pub(crate) fn private_name(self) -> Name {
        Name::num(
            Name::from_components(["_fln_runtime_fs_primitive"]),
            self as u64,
        )
    }
}

/// Type representation alone grants no primitive execution. Compare the
/// opaque declaration before a compiler-private Handle carrier is registered.
pub(crate) fn handle_matches(
    environment: &Environment,
    externs: &mut Option<fln_elab::externs::ExternTable>,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<bool, IngressError> {
    let expected = model::handle();
    let mut comparison = Comparison { visited, limits };
    if !comparison.constant(environment, expected.clone())? {
        return Ok(false);
    }
    check_selected_extern_attribute(environment, expected.name(), externs, visited, limits)?;
    Ok(true)
}

pub(crate) fn primitive_matches(
    environment: &Environment,
    operation: Operation,
    externs: &mut Option<fln_elab::externs::ExternTable>,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<bool, IngressError> {
    if !extern_attribute_matches(
        environment,
        &operation.source_name(),
        true,
        externs,
        visited,
        limits,
    )? {
        return Ok(false);
    }
    if (!operation.is_path_operation() && !handle_matches(environment, externs, visited, limits)?)
        || !results::contract_matches(environment, externs, visited, limits)?
    {
        return Err(IngressError::UnsupportedNode {
            kind: "native filesystem extern requires its complete checked IO and receiver models",
        });
    }
    let mut models = vec![model::primitive(operation)];
    if operation == Operation::Open {
        models.extend(model::open_layout());
    }
    if matches!(
        operation,
        Operation::GetLine | Operation::CurrentDir | Operation::RealPath
    ) {
        // This leaf produces native String values. Nominal recognition of
        // String alone cannot authorize a different checked logical layout.
        models.extend(crate::source_intrinsics::string_internal::scalar_records());
    }
    if operation.is_path_mutation()
        || matches!(operation, Operation::CurrentDir | Operation::RealPath)
    {
        models.extend(model::path_layout());
    }
    if matches!(operation, Operation::Metadata | Operation::SymlinkMetadata) {
        models.extend(model::metadata_layout());
        models.extend(crate::source_intrinsics::string_internal::scalar_records());
    }
    if operation == Operation::Read {
        bytes::contract_matches(environment, externs, visited, limits)?;
    }
    if operation == Operation::Write {
        bytes::write_contract_matches(environment, externs, visited, limits)?;
    }
    if operation == Operation::ReadDir {
        models.extend(model::directory_layout());
        models.extend(crate::source_intrinsics::string_internal::scalar_records());
        directory::contract_matches(environment, externs, visited, limits)?;
    }
    let mut comparison = Comparison { visited, limits };
    for expected in &models {
        if !comparison.constant(environment, expected.clone())? {
            return Err(IngressError::UnsupportedNode {
                kind: "native filesystem extern does not match its complete checked contract",
            });
        }
    }
    for expected in models {
        check_selected_extern_attribute(environment, expected.name(), externs, visited, limits)?;
    }
    Ok(true)
}

#[cfg(test)]
pub(crate) fn assert_pin_models(environment: &Environment) {
    for expected in model::open_layout()
        .into_iter()
        .chain(model::directory_layout())
        .chain(model::metadata_layout())
        .chain([
            model::handle(),
            model::primitive(Operation::Open),
            model::primitive(Operation::PutStr),
            model::primitive(Operation::GetLine),
            model::primitive(Operation::Read),
            model::primitive(Operation::Write),
            model::primitive(Operation::ReadDir),
            model::primitive(Operation::Flush),
            model::primitive(Operation::CurrentDir),
            model::primitive(Operation::RealPath),
            model::primitive(Operation::CreateDir),
            model::primitive(Operation::RemoveDir),
            model::primitive(Operation::RemoveFile),
            model::primitive(Operation::Rename),
            model::primitive(Operation::HardLink),
            model::primitive(Operation::Metadata),
            model::primitive(Operation::SymlinkMetadata),
            model::primitive(Operation::IsTty),
            model::primitive(Operation::Rewind),
            model::primitive(Operation::Truncate),
            model::primitive(Operation::Lock),
            model::primitive(Operation::TryLock),
            model::primitive(Operation::Unlock),
        ])
    {
        assert!(
            Comparison {
                visited: &mut 0,
                limits: IngressLimits::default(),
            }
            .constant(environment, expected.clone())
            .unwrap(),
            "filesystem model {} differs from the actual pinned declaration",
            expected.name().to_display_string(),
        );
    }
}
