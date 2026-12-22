//! Pure-Rust native runtime intrinsics for Golem (Gate G2, bead
//! `fln-rc1218-bridge-program-gtxv.17`).
//!
//! Covers linearity/mark annotations, `ByteSlice`, UTF-8 byte indexing, Lean
//! runtime metadata constants, safe object introspection, `ShareCommon`,
//! `Std.Net` IPv4/IPv6 formatting/parsing, `Std.Time.Timestamp.now`, OS path /
//! temp-dir / permission / CSPRNG IO primitives, `IO.Promise`, and the
//! `Std.Sync` mutex / recursive-mutex / shared-mutex / condvar primitives.
//!
//! Every primitive here is `#![forbid(unsafe_code)]`, std-only, and matches
//! the pinned Lean 4 `v4.36.0` runtime ABI and `EXTERN_ROW_CONTRACT.txt`
//! ownership laws.

use super::{
    IntrinsicFailure, IntrinsicResult, Obj, ValueKind, VmRefusal, array_value, byte_array_bytes,
    expect_arity, expect_value_kind, mk_byte_array, nat_as_usize, string_value, uint64_result,
    usize_argument, usize_result,
};
use std::collections::HashMap;
use std::io::Read;
use std::net::{Ipv4Addr, Ipv6Addr};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock};
use std::thread::ThreadId;
use std::time::{SystemTime, UNIX_EPOCH};

const PIN_GITHASH: &str = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9";
const LEAN_MAX_CTOR_FIELDS: usize = 256;
const LEAN_MAX_CTOR_SCALARS_SIZE: usize = 1024;
const LEAN_MAX_CTOR_TAG: usize = 243;
const MAX_RANDOM_BYTES_REQUEST: usize = 16 * 1024 * 1024;

// Magic domain tags stored in the 16-byte scalar payload `[magic: u64, id: u64]`
// of VM-managed synchronization handles so a handle of one primitive kind can
// never be confused with another.
const HANDLE_MAGIC_BASE_MUTEX: u64 = 0x464C_4E4D_5554_4558; // "FLNMUTEX"
const HANDLE_MAGIC_REC_MUTEX: u64 = 0x464C_4E52_4D54_5831; // "FLNRMTX1"
const HANDLE_MAGIC_SHARED_MUTEX: u64 = 0x464C_4E53_4D54_5831; // "FLNSMTX1"
const HANDLE_MAGIC_CONDVAR: u64 = 0x464C_4E43_4F4E_4456; // "FLNCONDV"
const HANDLE_MAGIC_PROCESS_CHILD: u64 = 0x464C_4E50_524F_4331; // "FLNPROC1"

static NEXT_SYNC_HANDLE_ID: AtomicU64 = AtomicU64::new(1);
static TEMP_DIR_COUNTER: AtomicU64 = AtomicU64::new(1);
static TEMP_FILE_COUNTER: AtomicU64 = AtomicU64::new(1);

#[derive(Default)]
struct BaseMutexState {
    locked: Mutex<bool>,
    unlocked: Condvar,
}

#[derive(Default)]
struct RecMutexState {
    owner: Mutex<(Option<ThreadId>, usize)>,
    unlocked: Condvar,
}

#[derive(Default)]
struct SharedMutexState {
    // `(active_readers, writer_active)`
    state: Mutex<(usize, bool)>,
    changed: Condvar,
}

#[derive(Default)]
struct CondvarState {
    /// Generation counter incremented on every `notifyOne`/`notifyAll` so a
    /// wake racing with unlock-before-wait is not lost.
    generation: Mutex<u64>,
    cv: Condvar,
}

fn base_mutex_registry() -> &'static Mutex<HashMap<u64, Arc<BaseMutexState>>> {
    static REG: OnceLock<Mutex<HashMap<u64, Arc<BaseMutexState>>>> = OnceLock::new();
    REG.get_or_init(|| Mutex::new(HashMap::new()))
}

fn rec_mutex_registry() -> &'static Mutex<HashMap<u64, Arc<RecMutexState>>> {
    static REG: OnceLock<Mutex<HashMap<u64, Arc<RecMutexState>>>> = OnceLock::new();
    REG.get_or_init(|| Mutex::new(HashMap::new()))
}

fn shared_mutex_registry() -> &'static Mutex<HashMap<u64, Arc<SharedMutexState>>> {
    static REG: OnceLock<Mutex<HashMap<u64, Arc<SharedMutexState>>>> = OnceLock::new();
    REG.get_or_init(|| Mutex::new(HashMap::new()))
}

fn condvar_registry() -> &'static Mutex<HashMap<u64, Arc<CondvarState>>> {
    static REG: OnceLock<Mutex<HashMap<u64, Arc<CondvarState>>>> = OnceLock::new();
    REG.get_or_init(|| Mutex::new(HashMap::new()))
}

fn mk_sync_handle(magic: u64, id: u64) -> Obj {
    let mut bytes = [0u8; 16];
    bytes[..8].copy_from_slice(&magic.to_ne_bytes());
    bytes[8..].copy_from_slice(&id.to_ne_bytes());
    Obj::mk_ctor(0, Vec::new(), &bytes)
}

fn decode_sync_handle(
    value: &Obj,
    expected_magic: u64,
    operation: &'static str,
    argument: usize,
    expected_label: &'static str,
) -> Result<u64, VmRefusal> {
    if value.is_scalar() {
        return Err(VmRefusal::TypeMismatch {
            operation,
            argument,
            expected: expected_label,
            actual: ValueKind::Scalar,
        });
    }
    let Some(magic) = value.try_ctor_scalar_u64(0) else {
        return Err(VmRefusal::InvalidCtorObject);
    };
    let Some(id) = value.try_ctor_scalar_u64(8) else {
        return Err(VmRefusal::InvalidCtorObject);
    };
    if magic != expected_magic {
        return Err(VmRefusal::TypeMismatch {
            operation,
            argument,
            expected: expected_label,
            actual: ValueKind::Ctor(value.header().tag),
        });
    }
    Ok(id)
}

fn io_ok(payload: Obj) -> Obj {
    Obj::mk_ctor(0, vec![payload], &[])
}

fn io_user_err(message: &str) -> Obj {
    // `IO.Error.userError` is constructor tag 18 in `Init/System/IOError.lean`.
    let err = Obj::mk_ctor(18, vec![Obj::mk_string(message)], &[]);
    Obj::mk_ctor(1, vec![err], &[])
}

fn option_none() -> Obj {
    Obj::mk_nat(0)
}

fn option_some(value: Obj) -> Obj {
    Obj::mk_ctor(1, vec![value], &[])
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Intrinsic {
    // Linearity / mark annotations (8 rows)
    MarkLinear,
    PropagateMark,
    // ByteSlice + UTF-8 byte indexing (2 rows)
    ByteSliceBeq,
    StringUgetUtf8Byte,
    // Lean runtime / metadata constants & probes (11 rows)
    BinderInfoToUInt64,
    LeanGetMaxCtorNumObjs,
    LeanGetMaxCtorScalarsSize,
    LeanGetMaxCtorTag,
    LeanGetUSizeSize,
    LeanGetGithash,
    LeanLibUvVersion,
    LeanOpenSslVersion,
    LeanGetNumBuiltinAttributes,
    LeanDisplayCumulativeProfilingTimes,
    LeanHasCompileError,
    // Safe object introspection & ShareCommon (7 rows)
    GetObjTagNat,
    IsScalarObj,
    IsExclusiveUnsafe,
    PtrAddrUnsafe,
    DbgTraceIfShared,
    ShareCommonObjEq,
    ShareCommonObjHash,
    ShareCommonQuick,
    ShareCommonState,
    // Std.Net IPv4 / IPv6 parsing & formatting (4 rows)
    Ipv4OfString,
    Ipv4ToString,
    Ipv6OfString,
    Ipv6ToString,
    // Std.Time + OS IO primitives (8 rows)
    TimestampNow,
    WindowsLocalTzId,
    WindowsNextTransition,
    IoAppPath,
    IoGetRandomBytes,
    IoPrimSetAccessRights,
    IoFsCreateTempDir,
    IoFsCreateTempFile,
    // IO.Process (8 rows)
    IoProcessGetCurrentDir,
    IoProcessSetCurrentDir,
    IoProcessSpawn,
    IoProcessChildPid,
    IoProcessChildWait,
    IoProcessChildTryWait,
    IoProcessChildKill,
    IoProcessChildTakeStdin,
    // Language diagnostic / axiom hook (1 row)
    SorryAx,
    // IO.Promise + Option.getOrBlock! (4 rows)
    PromiseNew,
    PromiseResolve,
    PromiseResultOpt,
    OptionGetOrBlock,
    // Std.Sync BaseMutex / BaseRecursiveMutex / BaseSharedMutex / Condvar (19 rows)
    BaseMutexNew,
    BaseMutexLock,
    BaseMutexTryLock,
    BaseMutexUnlock,
    RecMutexNew,
    RecMutexLock,
    RecMutexTryLock,
    RecMutexUnlock,
    SharedMutexNew,
    SharedMutexRead,
    SharedMutexTryRead,
    SharedMutexUnlockRead,
    SharedMutexWrite,
    SharedMutexTryWrite,
    SharedMutexUnlockWrite,
    CondvarNew,
    CondvarWait,
    CondvarNotifyOne,
    CondvarNotifyAll,
}

impl Intrinsic {
    pub(super) fn for_row(row: &str) -> Option<Self> {
        Some(match row {
            "extern:Array.markLinear"
            | "extern:ByteArray.markLinear"
            | "extern:FloatArray.markLinear"
            | "extern:String.markLinear" => Self::MarkLinear,
            "extern:Array.propagateMark"
            | "extern:ByteArray.propagateMark"
            | "extern:FloatArray.propagateMark"
            | "extern:String.propagateMark" => Self::PropagateMark,
            "extern:ByteSlice.beq" => Self::ByteSliceBeq,
            "extern:String.Internal.ugetUTF8Byte" => Self::StringUgetUtf8Byte,
            "extern:Lean.BinderInfo.toUInt64" => Self::BinderInfoToUInt64,
            "extern:Lean.getMaxCtorNumObjs" => Self::LeanGetMaxCtorNumObjs,
            "extern:Lean.getMaxCtorScalarsSize" => Self::LeanGetMaxCtorScalarsSize,
            "extern:Lean.getMaxCtorTag" => Self::LeanGetMaxCtorTag,
            "extern:Lean.getUSizeSize" => Self::LeanGetUSizeSize,
            "extern:Lean.getGithash" => Self::LeanGetGithash,
            "extern:Lean.libUVVersionFn" => Self::LeanLibUvVersion,
            "extern:Lean.openSSLVersionFn" => Self::LeanOpenSslVersion,
            "extern:Lean.getNumBuiltinAttributes" => Self::LeanGetNumBuiltinAttributes,
            "extern:Lean.displayCumulativeProfilingTimes" => {
                Self::LeanDisplayCumulativeProfilingTimes
            }
            "extern:Lean.hasCompileError" => Self::LeanHasCompileError,
            "extern:getObjTagNat" => Self::GetObjTagNat,
            "extern:isScalarObj" => Self::IsScalarObj,
            "extern:isExclusiveUnsafe" => Self::IsExclusiveUnsafe,
            "extern:ptrAddrUnsafe" => Self::PtrAddrUnsafe,
            "extern:dbgTraceIfShared" => Self::DbgTraceIfShared,
            "extern:ShareCommon.Object.eq" => Self::ShareCommonObjEq,
            "extern:ShareCommon.Object.hash" => Self::ShareCommonObjHash,
            "extern:ShareCommon.shareCommon'" => Self::ShareCommonQuick,
            "extern:ShareCommon.State.shareCommon" => Self::ShareCommonState,
            "extern:Std.Net.IPv4Addr.ofString" => Self::Ipv4OfString,
            "extern:Std.Net.IPv4Addr.toString" => Self::Ipv4ToString,
            "extern:Std.Net.IPv6Addr.ofString" => Self::Ipv6OfString,
            "extern:Std.Net.IPv6Addr.toString" => Self::Ipv6ToString,
            "extern:Std.Time.Timestamp.now" => Self::TimestampNow,
            "extern:Std.Time.Database.Windows.getLocalTimeZoneIdentifierAt" => {
                Self::WindowsLocalTzId
            }
            "extern:Std.Time.Database.Windows.getNextTransition" => Self::WindowsNextTransition,
            "extern:IO.appPath" => Self::IoAppPath,
            "extern:IO.getRandomBytes" => Self::IoGetRandomBytes,
            "extern:IO.Prim.setAccessRights" => Self::IoPrimSetAccessRights,
            "extern:IO.FS.createTempDir" => Self::IoFsCreateTempDir,
            "extern:IO.FS.createTempFile" => Self::IoFsCreateTempFile,
            "extern:IO.Process.getCurrentDir" => Self::IoProcessGetCurrentDir,
            "extern:IO.Process.setCurrentDir" => Self::IoProcessSetCurrentDir,
            "extern:IO.Process.spawn" => Self::IoProcessSpawn,
            "extern:IO.Process.Child.pid" => Self::IoProcessChildPid,
            "extern:IO.Process.Child.wait" => Self::IoProcessChildWait,
            "extern:IO.Process.Child.tryWait" => Self::IoProcessChildTryWait,
            "extern:IO.Process.Child.kill" => Self::IoProcessChildKill,
            "extern:IO.Process.Child.takeStdin" => Self::IoProcessChildTakeStdin,
            "extern:sorryAx" => Self::SorryAx,
            "extern:IO.Promise.new" => Self::PromiseNew,
            "extern:IO.Promise.resolve" => Self::PromiseResolve,
            "extern:IO.Promise.result?" => Self::PromiseResultOpt,
            "extern:_private.Init.System.Promise.0.IO.Option.getOrBlock!" => Self::OptionGetOrBlock,
            "extern:Std.BaseMutex.new" => Self::BaseMutexNew,
            "extern:Std.BaseMutex.lock" => Self::BaseMutexLock,
            "extern:Std.BaseMutex.tryLock" => Self::BaseMutexTryLock,
            "extern:Std.BaseMutex.unlock" => Self::BaseMutexUnlock,
            "extern:Std.BaseRecursiveMutex.new" => Self::RecMutexNew,
            "extern:Std.BaseRecursiveMutex.lock" => Self::RecMutexLock,
            "extern:Std.BaseRecursiveMutex.tryLock" => Self::RecMutexTryLock,
            "extern:Std.BaseRecursiveMutex.unlock" => Self::RecMutexUnlock,
            "extern:Std.BaseSharedMutex.new" => Self::SharedMutexNew,
            "extern:Std.BaseSharedMutex.read" => Self::SharedMutexRead,
            "extern:Std.BaseSharedMutex.tryRead" => Self::SharedMutexTryRead,
            "extern:Std.BaseSharedMutex.unlockRead" => Self::SharedMutexUnlockRead,
            "extern:Std.BaseSharedMutex.write" => Self::SharedMutexWrite,
            "extern:Std.BaseSharedMutex.tryWrite" => Self::SharedMutexTryWrite,
            "extern:Std.BaseSharedMutex.unlockWrite" => Self::SharedMutexUnlockWrite,
            "extern:Std.Condvar.new" => Self::CondvarNew,
            "extern:Std.Condvar.wait" => Self::CondvarWait,
            "extern:Std.Condvar.notifyOne" => Self::CondvarNotifyOne,
            "extern:Std.Condvar.notifyAll" => Self::CondvarNotifyAll,
            _ => return None,
        })
    }

    pub(super) fn invoke(
        self,
        row: &str,
        args: &[Obj],
    ) -> Result<IntrinsicResult, IntrinsicFailure> {
        match self {
            Self::MarkLinear => {
                expect_arity(row, args, 1)?;
                Ok(IntrinsicResult::owned(args[0].clone_ref()))
            }
            Self::PropagateMark => {
                expect_arity(row, args, 2)?;
                Ok(IntrinsicResult::owned(args[1].clone_ref()))
            }
            Self::ByteSliceBeq => {
                expect_arity(row, args, 2)?;
                let (ba_a, start_a, end_a) = decode_byte_slice(&args[0], 0)?;
                let (ba_b, start_b, end_b) = decode_byte_slice(&args[1], 1)?;
                let bytes_a = byte_array_bytes(&ba_a, "ByteSlice.beq", 0)?;
                let bytes_b = byte_array_bytes(&ba_b, "ByteSlice.beq", 1)?;
                let lo_a = start_a.min(bytes_a.len());
                let hi_a = end_a.min(bytes_a.len()).max(lo_a);
                let lo_b = start_b.min(bytes_b.len());
                let hi_b = end_b.min(bytes_b.len()).max(lo_b);
                let eq = bytes_a[lo_a..hi_a] == bytes_b[lo_b..hi_b];
                Ok(IntrinsicResult::owned(Obj::mk_nat(usize::from(eq))))
            }
            Self::StringUgetUtf8Byte => {
                expect_arity(row, args, 2)?;
                let s = string_value(&args[0], "String.Internal.ugetUTF8Byte", 0)?;
                let idx = usize_argument(&args[1], "String.Internal.ugetUTF8Byte", 1)?;
                let bytes = s.as_bytes();
                let Some(&byte) = bytes.get(idx) else {
                    return Err(VmRefusal::ArrayIndexOutOfBounds {
                        index: idx,
                        size: bytes.len(),
                    }
                    .into());
                };
                Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(byte))))
            }
            Self::BinderInfoToUInt64 => {
                expect_arity(row, args, 1)?;
                let tag = args[0].obj_tag();
                if tag > 3 {
                    return Err(VmRefusal::TypeMismatch {
                        operation: "Lean.BinderInfo.toUInt64",
                        argument: 0,
                        expected: "BinderInfo (0..=3)",
                        actual: ValueKind::Scalar,
                    }
                    .into());
                }
                Ok(uint64_result(tag as u64))
            }
            Self::LeanGetMaxCtorNumObjs => {
                expect_arity(row, args, 1)?;
                Ok(IntrinsicResult::owned(Obj::mk_nat(LEAN_MAX_CTOR_FIELDS)))
            }
            Self::LeanGetMaxCtorScalarsSize => {
                expect_arity(row, args, 1)?;
                Ok(IntrinsicResult::owned(Obj::mk_nat(
                    LEAN_MAX_CTOR_SCALARS_SIZE,
                )))
            }
            Self::LeanGetMaxCtorTag => {
                expect_arity(row, args, 1)?;
                Ok(IntrinsicResult::owned(Obj::mk_nat(LEAN_MAX_CTOR_TAG)))
            }
            Self::LeanGetUSizeSize => {
                expect_arity(row, args, 1)?;
                Ok(IntrinsicResult::owned(Obj::mk_nat(std::mem::size_of::<
                    usize,
                >())))
            }
            Self::LeanGetGithash => {
                expect_arity(row, args, 1)?;
                Ok(IntrinsicResult::owned(Obj::mk_string(PIN_GITHASH)))
            }
            Self::LeanLibUvVersion | Self::LeanOpenSslVersion => {
                expect_arity(row, args, 1)?;
                // FrankenLean has zero libuv/OpenSSL dependencies (Doctrine D1).
                Ok(IntrinsicResult::owned(Obj::mk_nat(0)))
            }
            Self::LeanGetNumBuiltinAttributes => {
                expect_arity(row, args, 0)?;
                Ok(IntrinsicResult::owned(io_ok(Obj::mk_nat(0))))
            }
            Self::LeanDisplayCumulativeProfilingTimes => {
                expect_arity(row, args, 0)?;
                Ok(IntrinsicResult::owned(Obj::mk_nat(0)))
            }
            Self::LeanHasCompileError => {
                expect_arity(row, args, 2)?;
                Ok(IntrinsicResult::owned(Obj::mk_nat(0)))
            }
            Self::GetObjTagNat => {
                expect_arity(row, args, 1)?;
                Ok(IntrinsicResult::raw_object(Obj::mk_nat(args[0].obj_tag())))
            }
            Self::IsScalarObj => {
                expect_arity(row, args, 1)?;
                Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(
                    args[0].is_scalar(),
                ))))
            }
            Self::IsExclusiveUnsafe => {
                expect_arity(row, args, 1)?;
                // Pin `lean_is_exclusive_obj`: ST heap object with m_rc == 1.
                // Scalars, persistent (rc == 0), and multi-threaded (rc < 0)
                // objects all answer false.
                let exclusive = !args[0].is_scalar() && args[0].header().rc == 1;
                Ok(IntrinsicResult::scalar(Obj::mk_nat(usize::from(exclusive))))
            }
            Self::PtrAddrUnsafe => {
                expect_arity(row, args, 1)?;
                Ok(usize_result(args[0].identity_token()))
            }
            Self::DbgTraceIfShared => {
                expect_arity(row, args, 2)?;
                let _ = string_value(&args[0], "dbgTraceIfShared", 0)?;
                Ok(IntrinsicResult::raw_object(args[1].clone_ref()))
            }
            Self::ShareCommonObjEq => {
                expect_arity(row, args, 2)?;
                let eq = args[0].identity_token() == args[1].identity_token();
                Ok(IntrinsicResult::owned(Obj::mk_nat(usize::from(eq))))
            }
            Self::ShareCommonObjHash => {
                expect_arity(row, args, 1)?;
                let tok = (args[0].identity_token() as u64).to_le_bytes();
                let h = fln_core::lean_hash::murmur_hash_64a(&tok, 11);
                Ok(IntrinsicResult::owned(Obj::mk_ctor(
                    0,
                    Vec::new(),
                    &h.to_ne_bytes(),
                )))
            }
            Self::ShareCommonQuick => {
                expect_arity(row, args, 1)?;
                Ok(IntrinsicResult::owned(args[0].clone_ref()))
            }
            Self::ShareCommonState => {
                expect_arity(row, args, 2)?;
                // `def State.shareCommon (s : State σ) (a : α) : α × State σ := (a, s)`
                Ok(IntrinsicResult::owned(Obj::mk_ctor(
                    0,
                    vec![args[1].clone_ref(), args[0].clone_ref()],
                    &[],
                )))
            }
            Self::Ipv4OfString => {
                expect_arity(row, args, 1)?;
                let text = string_value(&args[0], "Std.Net.IPv4Addr.ofString", 0)?;
                if text.as_bytes().contains(&0) {
                    return Ok(IntrinsicResult::owned(option_none()));
                }
                let result = match text.parse::<Ipv4Addr>() {
                    Ok(ip) => {
                        let octets = ip
                            .octets()
                            .into_iter()
                            .map(|b| Obj::mk_nat(usize::from(b)))
                            .collect();
                        option_some(Obj::mk_array(octets))
                    }
                    Err(_) => option_none(),
                };
                Ok(IntrinsicResult::owned(result))
            }
            Self::Ipv4ToString => {
                expect_arity(row, args, 1)?;
                let (len, _) = array_value(&args[0], "Std.Net.IPv4Addr.toString", 0)?;
                if len != 4 {
                    return Err(VmRefusal::InvalidArrayObject.into());
                }
                let mut octets = [0u8; 4];
                for (i, slot) in octets.iter_mut().enumerate() {
                    let elem = args[0].array_child(i);
                    if !elem.is_scalar() || elem.unbox() > 255 {
                        return Err(VmRefusal::TypeMismatch {
                            operation: "Std.Net.IPv4Addr.toString",
                            argument: 0,
                            expected: "Vector UInt8 4",
                            actual: ValueKind::Scalar,
                        }
                        .into());
                    }
                    *slot = elem.unbox() as u8;
                }
                let text = Ipv4Addr::from(octets).to_string();
                Ok(IntrinsicResult::owned(Obj::mk_string(&text)))
            }
            Self::Ipv6OfString => {
                expect_arity(row, args, 1)?;
                let text = string_value(&args[0], "Std.Net.IPv6Addr.ofString", 0)?;
                if text.as_bytes().contains(&0) {
                    return Ok(IntrinsicResult::owned(option_none()));
                }
                let result = match text.parse::<Ipv6Addr>() {
                    Ok(ip) => {
                        let segs = ip
                            .segments()
                            .into_iter()
                            .map(|seg| Obj::mk_nat(usize::from(seg)))
                            .collect();
                        option_some(Obj::mk_array(segs))
                    }
                    Err(_) => option_none(),
                };
                Ok(IntrinsicResult::owned(result))
            }
            Self::Ipv6ToString => {
                expect_arity(row, args, 1)?;
                let (len, _) = array_value(&args[0], "Std.Net.IPv6Addr.toString", 0)?;
                if len != 8 {
                    return Err(VmRefusal::InvalidArrayObject.into());
                }
                let mut segs = [0u16; 8];
                for (i, slot) in segs.iter_mut().enumerate() {
                    let elem = args[0].array_child(i);
                    if !elem.is_scalar() || elem.unbox() > usize::from(u16::MAX) {
                        return Err(VmRefusal::TypeMismatch {
                            operation: "Std.Net.IPv6Addr.toString",
                            argument: 0,
                            expected: "Vector UInt16 8",
                            actual: ValueKind::Scalar,
                        }
                        .into());
                    }
                    *slot = elem.unbox() as u16;
                }
                let text = Ipv6Addr::from(segs).to_string();
                Ok(IntrinsicResult::owned(Obj::mk_string(&text)))
            }
            Self::TimestampNow => {
                expect_arity(row, args, 0)?;
                let (secs, nanos) = match SystemTime::now().duration_since(UNIX_EPOCH) {
                    Ok(dur) => (
                        i64::try_from(dur.as_secs()).unwrap_or(i64::MAX),
                        i64::from(dur.subsec_nanos()),
                    ),
                    Err(err) => {
                        let dur = err.duration();
                        (
                            -(i64::try_from(dur.as_secs()).unwrap_or(i64::MAX)),
                            -i64::from(dur.subsec_nanos()),
                        )
                    }
                };
                let ts = Obj::mk_ctor(0, vec![Obj::mk_int(secs), Obj::mk_int(nanos)], &[]);
                Ok(IntrinsicResult::owned(io_ok(ts)))
            }
            Self::IoAppPath => {
                expect_arity(row, args, 0)?;
                let res = match std::env::current_exe() {
                    Ok(path) => io_ok(Obj::mk_string(&path.to_string_lossy())),
                    Err(err) => io_user_err(&format!("failed to locate application path: {err}")),
                };
                Ok(IntrinsicResult::owned(res))
            }
            Self::IoGetRandomBytes => {
                expect_arity(row, args, 1)?;
                let count = usize_argument(&args[0], "IO.getRandomBytes", 0)?;
                if count == 0 {
                    return Ok(IntrinsicResult::owned(io_ok(mk_byte_array(&[]))));
                }
                if count > MAX_RANDOM_BYTES_REQUEST {
                    return Ok(IntrinsicResult::owned(io_user_err(
                        "IO.getRandomBytes request exceeds 16 MiB bound",
                    )));
                }
                let mut buf = vec![0u8; count];
                let res = match std::fs::File::open("/dev/urandom")
                    .and_then(|mut f| f.read_exact(&mut buf))
                {
                    Ok(()) => io_ok(mk_byte_array(&buf)),
                    Err(err) => io_user_err(&format!("failed to read /dev/urandom: {err}")),
                };
                Ok(IntrinsicResult::owned(res))
            }
            Self::IoPrimSetAccessRights => {
                expect_arity(row, args, 2)?;
                let filename = string_value(&args[0], "IO.Prim.setAccessRights", 0)?;
                if filename.as_bytes().contains(&0) {
                    return Ok(IntrinsicResult::owned(io_user_err(
                        "file name contains embedded NUL byte",
                    )));
                }
                let mode = args[1]
                    .is_scalar()
                    .then(|| args[1].unbox())
                    .and_then(|word| u32::try_from(word).ok())
                    .ok_or_else(|| {
                        super::type_mismatch("IO.Prim.setAccessRights", 1, "UInt32", &args[1])
                    })?;
                let res = set_access_rights_impl(&filename, mode);
                Ok(IntrinsicResult::owned(res))
            }
            Self::IoFsCreateTempDir => {
                expect_arity(row, args, 0)?;
                let res = create_temp_dir_impl();
                Ok(IntrinsicResult::owned(res))
            }
            Self::IoFsCreateTempFile => {
                expect_arity(row, args, 0)?;
                let res = create_temp_file_impl();
                Ok(IntrinsicResult::owned(res))
            }
            Self::WindowsLocalTzId => {
                expect_arity(row, args, 1)?;
                Ok(IntrinsicResult::owned(io_user_err(
                    "Std.Time.Database.Windows.getLocalTimeZoneIdentifierAt is only supported on Windows hosts",
                )))
            }
            Self::WindowsNextTransition => {
                expect_arity(row, args, 3)?;
                Ok(IntrinsicResult::owned(io_user_err(
                    "Std.Time.Database.Windows.getNextTransition is only supported on Windows hosts",
                )))
            }
            Self::IoProcessGetCurrentDir => {
                expect_arity(row, args, 0)?;
                let res = match std::env::current_dir() {
                    Ok(dir) => io_ok(Obj::mk_string(&dir.to_string_lossy())),
                    Err(err) => io_user_err(&format!("IO.Process.getCurrentDir failed: {err}")),
                };
                Ok(IntrinsicResult::owned(res))
            }
            Self::IoProcessSetCurrentDir => {
                expect_arity(row, args, 1)?;
                let path = string_value(&args[0], "IO.Process.setCurrentDir", 0)?;
                if path.as_bytes().contains(&0) {
                    return Ok(IntrinsicResult::owned(io_user_err(
                        "directory path contains embedded NUL byte",
                    )));
                }
                let res = match std::env::set_current_dir(&path) {
                    Ok(()) => io_ok(Obj::mk_nat(0)),
                    Err(err) => {
                        io_user_err(&format!("IO.Process.setCurrentDir({path}) failed: {err}"))
                    }
                };
                Ok(IntrinsicResult::owned(res))
            }
            Self::IoProcessSpawn => {
                expect_arity(row, args, 1)?;
                let res = spawn_process_impl(&args[0])?;
                Ok(IntrinsicResult::owned(res))
            }
            Self::IoProcessChildPid => {
                expect_arity(row, args, 1)?;
                let id = decode_process_child_handle(&args[0], "IO.Process.Child.pid", 0)?;
                let pid = fln_rt::process::vm_child_pid(id).ok_or(VmRefusal::InvalidCtorObject)?;
                Ok(IntrinsicResult::owned(Obj::mk_nat(pid as usize)))
            }
            Self::IoProcessChildWait => {
                expect_arity(row, args, 1)?;
                let id = decode_process_child_handle(&args[0], "IO.Process.Child.wait", 0)?;
                let res = match fln_rt::process::vm_child_wait(id) {
                    Ok(code) => io_ok(Obj::mk_nat(code as usize)),
                    Err(err) => io_user_err(&err),
                };
                Ok(IntrinsicResult::owned(res))
            }
            Self::IoProcessChildTryWait => {
                expect_arity(row, args, 1)?;
                let id = decode_process_child_handle(&args[0], "IO.Process.Child.tryWait", 0)?;
                let res = match fln_rt::process::vm_child_try_wait(id) {
                    Ok(Some(code)) => io_ok(option_some(Obj::mk_nat(code as usize))),
                    Ok(None) => io_ok(option_none()),
                    Err(err) => io_user_err(&err),
                };
                Ok(IntrinsicResult::owned(res))
            }
            Self::IoProcessChildKill => {
                expect_arity(row, args, 1)?;
                let id = decode_process_child_handle(&args[0], "IO.Process.Child.kill", 0)?;
                let res = match fln_rt::process::vm_child_kill(id) {
                    Ok(()) => io_ok(Obj::mk_nat(0)),
                    Err(err) => io_user_err(&err),
                };
                Ok(IntrinsicResult::owned(res))
            }
            Self::IoProcessChildTakeStdin => {
                expect_arity(row, args, 1)?;
                let id = decode_process_child_handle(&args[0], "IO.Process.Child.takeStdin", 0)?;
                if !fln_rt::process::vm_child_take_stdin(id) {
                    return Err(VmRefusal::InvalidCtorObject.into());
                }
                let stdin_obj = args[0]
                    .try_ctor_child(0)
                    .ok_or(VmRefusal::InvalidCtorObject)?;
                let stdout_obj = args[0]
                    .try_ctor_child(1)
                    .ok_or(VmRefusal::InvalidCtorObject)?;
                let stderr_obj = args[0]
                    .try_ctor_child(2)
                    .ok_or(VmRefusal::InvalidCtorObject)?;
                let updated_child =
                    mk_process_child_obj(Obj::mk_nat(0), stdout_obj, stderr_obj, id);
                let pair = Obj::mk_ctor(0, vec![stdin_obj, updated_child], &[]);
                Ok(IntrinsicResult::owned(io_ok(pair)))
            }
            Self::SorryAx => {
                expect_arity(row, args, 1)?;
                fln_rt::diagnostics::report_panic(b"executed 'sorry'");
                Ok(IntrinsicResult::owned(Obj::mk_nat(0)))
            }
            Self::PromiseNew => {
                expect_arity(row, args, 0)?;
                // Marrow-native mutable `Option α` cell starting at `Option.none`.
                Ok(IntrinsicResult::owned(Obj::mk_ref(option_none())))
            }
            Self::PromiseResolve => {
                expect_arity(row, args, 2)?;
                expect_value_kind(
                    &args[1],
                    "IO.Promise.resolve",
                    1,
                    "IO.Promise",
                    ValueKind::Ref,
                )?;
                let current = args[1].try_ref_get().ok_or(VmRefusal::InvalidRefObject)?;
                // First-write-wins semantics per Lean 4 `Promise.resolve`.
                if current.is_scalar() && current.unbox() == 0 {
                    args[1].ref_set(option_some(args[0].clone_ref()));
                }
                Ok(IntrinsicResult::owned(Obj::mk_nat(0)))
            }
            Self::PromiseResultOpt => {
                expect_arity(row, args, 1)?;
                expect_value_kind(
                    &args[0],
                    "IO.Promise.result?",
                    0,
                    "IO.Promise",
                    ValueKind::Ref,
                )?;
                let current = args[0].try_ref_get().ok_or(VmRefusal::InvalidRefObject)?;
                Ok(IntrinsicResult::owned(Obj::mk_task_pure(current)))
            }
            Self::OptionGetOrBlock => {
                expect_arity(row, args, 1)?;
                if args[0].is_scalar() && args[0].unbox() == 0 {
                    return Err(VmRefusal::UnsupportedTaskState.into());
                }
                let Some(val) = args[0].try_ctor_child(0) else {
                    return Err(VmRefusal::InvalidCtorObject.into());
                };
                Ok(IntrinsicResult::owned(val))
            }
            Self::BaseMutexNew => {
                expect_arity(row, args, 0)?;
                let id = NEXT_SYNC_HANDLE_ID.fetch_add(1, Ordering::Relaxed);
                base_mutex_registry()
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .insert(id, Arc::new(BaseMutexState::default()));
                Ok(IntrinsicResult::owned(mk_sync_handle(
                    HANDLE_MAGIC_BASE_MUTEX,
                    id,
                )))
            }
            Self::BaseMutexLock => {
                expect_arity(row, args, 1)?;
                let id = decode_sync_handle(
                    &args[0],
                    HANDLE_MAGIC_BASE_MUTEX,
                    "Std.BaseMutex.lock",
                    0,
                    "Std.BaseMutex",
                )?;
                let mtx = lookup_base_mutex(id)?;
                let mut guard = mtx.locked.lock().unwrap_or_else(|e| e.into_inner());
                while *guard {
                    guard = mtx.unlocked.wait(guard).unwrap_or_else(|e| e.into_inner());
                }
                *guard = true;
                Ok(IntrinsicResult::owned(Obj::mk_nat(0)))
            }
            Self::BaseMutexTryLock => {
                expect_arity(row, args, 1)?;
                let id = decode_sync_handle(
                    &args[0],
                    HANDLE_MAGIC_BASE_MUTEX,
                    "Std.BaseMutex.tryLock",
                    0,
                    "Std.BaseMutex",
                )?;
                let mtx = lookup_base_mutex(id)?;
                let mut guard = mtx.locked.lock().unwrap_or_else(|e| e.into_inner());
                let acquired = if *guard {
                    false
                } else {
                    *guard = true;
                    true
                };
                Ok(IntrinsicResult::owned(Obj::mk_nat(usize::from(acquired))))
            }
            Self::BaseMutexUnlock => {
                expect_arity(row, args, 1)?;
                let id = decode_sync_handle(
                    &args[0],
                    HANDLE_MAGIC_BASE_MUTEX,
                    "Std.BaseMutex.unlock",
                    0,
                    "Std.BaseMutex",
                )?;
                let mtx = lookup_base_mutex(id)?;
                let mut guard = mtx.locked.lock().unwrap_or_else(|e| e.into_inner());
                *guard = false;
                mtx.unlocked.notify_one();
                Ok(IntrinsicResult::owned(Obj::mk_nat(0)))
            }
            Self::RecMutexNew => {
                expect_arity(row, args, 0)?;
                let id = NEXT_SYNC_HANDLE_ID.fetch_add(1, Ordering::Relaxed);
                rec_mutex_registry()
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .insert(id, Arc::new(RecMutexState::default()));
                Ok(IntrinsicResult::owned(mk_sync_handle(
                    HANDLE_MAGIC_REC_MUTEX,
                    id,
                )))
            }
            Self::RecMutexLock => {
                expect_arity(row, args, 1)?;
                let id = decode_sync_handle(
                    &args[0],
                    HANDLE_MAGIC_REC_MUTEX,
                    "Std.BaseRecursiveMutex.lock",
                    0,
                    "Std.BaseRecursiveMutex",
                )?;
                let mtx = lookup_rec_mutex(id)?;
                let me = std::thread::current().id();
                let mut guard = mtx.owner.lock().unwrap_or_else(|e| e.into_inner());
                while guard.0.is_some() && guard.0 != Some(me) {
                    guard = mtx.unlocked.wait(guard).unwrap_or_else(|e| e.into_inner());
                }
                guard.0 = Some(me);
                guard.1 = guard.1.saturating_add(1);
                Ok(IntrinsicResult::owned(Obj::mk_nat(0)))
            }
            Self::RecMutexTryLock => {
                expect_arity(row, args, 1)?;
                let id = decode_sync_handle(
                    &args[0],
                    HANDLE_MAGIC_REC_MUTEX,
                    "Std.BaseRecursiveMutex.tryLock",
                    0,
                    "Std.BaseRecursiveMutex",
                )?;
                let mtx = lookup_rec_mutex(id)?;
                let me = std::thread::current().id();
                let mut guard = mtx.owner.lock().unwrap_or_else(|e| e.into_inner());
                let acquired = if guard.0.is_none() || guard.0 == Some(me) {
                    guard.0 = Some(me);
                    guard.1 = guard.1.saturating_add(1);
                    true
                } else {
                    false
                };
                Ok(IntrinsicResult::owned(Obj::mk_nat(usize::from(acquired))))
            }
            Self::RecMutexUnlock => {
                expect_arity(row, args, 1)?;
                let id = decode_sync_handle(
                    &args[0],
                    HANDLE_MAGIC_REC_MUTEX,
                    "Std.BaseRecursiveMutex.unlock",
                    0,
                    "Std.BaseRecursiveMutex",
                )?;
                let mtx = lookup_rec_mutex(id)?;
                let me = std::thread::current().id();
                let mut guard = mtx.owner.lock().unwrap_or_else(|e| e.into_inner());
                if guard.0 == Some(me) {
                    guard.1 = guard.1.saturating_sub(1);
                    if guard.1 == 0 {
                        guard.0 = None;
                        mtx.unlocked.notify_one();
                    }
                }
                Ok(IntrinsicResult::owned(Obj::mk_nat(0)))
            }
            Self::SharedMutexNew => {
                expect_arity(row, args, 0)?;
                let id = NEXT_SYNC_HANDLE_ID.fetch_add(1, Ordering::Relaxed);
                shared_mutex_registry()
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .insert(id, Arc::new(SharedMutexState::default()));
                Ok(IntrinsicResult::owned(mk_sync_handle(
                    HANDLE_MAGIC_SHARED_MUTEX,
                    id,
                )))
            }
            Self::SharedMutexRead => {
                expect_arity(row, args, 1)?;
                let id = decode_sync_handle(
                    &args[0],
                    HANDLE_MAGIC_SHARED_MUTEX,
                    "Std.BaseSharedMutex.read",
                    0,
                    "Std.BaseSharedMutex",
                )?;
                let mtx = lookup_shared_mutex(id)?;
                let mut guard = mtx.state.lock().unwrap_or_else(|e| e.into_inner());
                while guard.1 {
                    guard = mtx.changed.wait(guard).unwrap_or_else(|e| e.into_inner());
                }
                guard.0 = guard.0.saturating_add(1);
                Ok(IntrinsicResult::owned(Obj::mk_nat(0)))
            }
            Self::SharedMutexTryRead => {
                expect_arity(row, args, 1)?;
                let id = decode_sync_handle(
                    &args[0],
                    HANDLE_MAGIC_SHARED_MUTEX,
                    "Std.BaseSharedMutex.tryRead",
                    0,
                    "Std.BaseSharedMutex",
                )?;
                let mtx = lookup_shared_mutex(id)?;
                let mut guard = mtx.state.lock().unwrap_or_else(|e| e.into_inner());
                let acquired = if guard.1 {
                    false
                } else {
                    guard.0 = guard.0.saturating_add(1);
                    true
                };
                Ok(IntrinsicResult::owned(Obj::mk_nat(usize::from(acquired))))
            }
            Self::SharedMutexUnlockRead => {
                expect_arity(row, args, 1)?;
                let id = decode_sync_handle(
                    &args[0],
                    HANDLE_MAGIC_SHARED_MUTEX,
                    "Std.BaseSharedMutex.unlockRead",
                    0,
                    "Std.BaseSharedMutex",
                )?;
                let mtx = lookup_shared_mutex(id)?;
                let mut guard = mtx.state.lock().unwrap_or_else(|e| e.into_inner());
                guard.0 = guard.0.saturating_sub(1);
                if guard.0 == 0 {
                    mtx.changed.notify_all();
                }
                Ok(IntrinsicResult::owned(Obj::mk_nat(0)))
            }
            Self::SharedMutexWrite => {
                expect_arity(row, args, 1)?;
                let id = decode_sync_handle(
                    &args[0],
                    HANDLE_MAGIC_SHARED_MUTEX,
                    "Std.BaseSharedMutex.write",
                    0,
                    "Std.BaseSharedMutex",
                )?;
                let mtx = lookup_shared_mutex(id)?;
                let mut guard = mtx.state.lock().unwrap_or_else(|e| e.into_inner());
                while guard.1 || guard.0 > 0 {
                    guard = mtx.changed.wait(guard).unwrap_or_else(|e| e.into_inner());
                }
                guard.1 = true;
                Ok(IntrinsicResult::owned(Obj::mk_nat(0)))
            }
            Self::SharedMutexTryWrite => {
                expect_arity(row, args, 1)?;
                let id = decode_sync_handle(
                    &args[0],
                    HANDLE_MAGIC_SHARED_MUTEX,
                    "Std.BaseSharedMutex.tryWrite",
                    0,
                    "Std.BaseSharedMutex",
                )?;
                let mtx = lookup_shared_mutex(id)?;
                let mut guard = mtx.state.lock().unwrap_or_else(|e| e.into_inner());
                let acquired = if guard.1 || guard.0 > 0 {
                    false
                } else {
                    guard.1 = true;
                    true
                };
                Ok(IntrinsicResult::owned(Obj::mk_nat(usize::from(acquired))))
            }
            Self::SharedMutexUnlockWrite => {
                expect_arity(row, args, 1)?;
                let id = decode_sync_handle(
                    &args[0],
                    HANDLE_MAGIC_SHARED_MUTEX,
                    "Std.BaseSharedMutex.unlockWrite",
                    0,
                    "Std.BaseSharedMutex",
                )?;
                let mtx = lookup_shared_mutex(id)?;
                let mut guard = mtx.state.lock().unwrap_or_else(|e| e.into_inner());
                guard.1 = false;
                mtx.changed.notify_all();
                Ok(IntrinsicResult::owned(Obj::mk_nat(0)))
            }
            Self::CondvarNew => {
                expect_arity(row, args, 0)?;
                let id = NEXT_SYNC_HANDLE_ID.fetch_add(1, Ordering::Relaxed);
                condvar_registry()
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .insert(id, Arc::new(CondvarState::default()));
                Ok(IntrinsicResult::owned(mk_sync_handle(
                    HANDLE_MAGIC_CONDVAR,
                    id,
                )))
            }
            Self::CondvarWait => {
                expect_arity(row, args, 2)?;
                let cv_id = decode_sync_handle(
                    &args[0],
                    HANDLE_MAGIC_CONDVAR,
                    "Std.Condvar.wait",
                    0,
                    "Std.Condvar",
                )?;
                let mtx_id = decode_sync_handle(
                    &args[1],
                    HANDLE_MAGIC_BASE_MUTEX,
                    "Std.Condvar.wait",
                    1,
                    "Std.BaseMutex",
                )?;
                let cv = lookup_condvar(cv_id)?;
                let mtx = lookup_base_mutex(mtx_id)?;
                // Observe the condvar generation BEFORE releasing `mtx` so a
                // concurrent `notifyOne`/`notifyAll` cannot be missed.
                let mut gen_guard = cv.generation.lock().unwrap_or_else(|e| e.into_inner());
                let seen_gen = *gen_guard;
                {
                    let mut locked = mtx.locked.lock().unwrap_or_else(|e| e.into_inner());
                    *locked = false;
                    mtx.unlocked.notify_one();
                }
                while *gen_guard == seen_gen {
                    gen_guard = cv.cv.wait(gen_guard).unwrap_or_else(|e| e.into_inner());
                }
                drop(gen_guard);
                // Re-acquire `mtx` before returning, preserving POSIX / Lean semantics.
                let mut locked = mtx.locked.lock().unwrap_or_else(|e| e.into_inner());
                while *locked {
                    locked = mtx.unlocked.wait(locked).unwrap_or_else(|e| e.into_inner());
                }
                *locked = true;
                Ok(IntrinsicResult::owned(Obj::mk_nat(0)))
            }
            Self::CondvarNotifyOne => {
                expect_arity(row, args, 1)?;
                let cv_id = decode_sync_handle(
                    &args[0],
                    HANDLE_MAGIC_CONDVAR,
                    "Std.Condvar.notifyOne",
                    0,
                    "Std.Condvar",
                )?;
                let cv = lookup_condvar(cv_id)?;
                let mut gen_guard = cv.generation.lock().unwrap_or_else(|e| e.into_inner());
                *gen_guard = gen_guard.wrapping_add(1);
                cv.cv.notify_one();
                Ok(IntrinsicResult::owned(Obj::mk_nat(0)))
            }
            Self::CondvarNotifyAll => {
                expect_arity(row, args, 1)?;
                let cv_id = decode_sync_handle(
                    &args[0],
                    HANDLE_MAGIC_CONDVAR,
                    "Std.Condvar.notifyAll",
                    0,
                    "Std.Condvar",
                )?;
                let cv = lookup_condvar(cv_id)?;
                let mut gen_guard = cv.generation.lock().unwrap_or_else(|e| e.into_inner());
                *gen_guard = gen_guard.wrapping_add(1);
                cv.cv.notify_all();
                Ok(IntrinsicResult::owned(Obj::mk_nat(0)))
            }
        }
    }
}

fn decode_byte_slice(value: &Obj, argument: usize) -> Result<(Obj, usize, usize), VmRefusal> {
    if value.is_scalar() {
        return Err(VmRefusal::TypeMismatch {
            operation: "ByteSlice.beq",
            argument,
            expected: "ByteSlice",
            actual: ValueKind::Scalar,
        });
    }
    let Some(byte_array) = value.try_ctor_child(0) else {
        return Err(VmRefusal::InvalidCtorObject);
    };
    let Some(start_obj) = value.try_ctor_child(1) else {
        return Err(VmRefusal::InvalidCtorObject);
    };
    let Some(end_obj) = value.try_ctor_child(2) else {
        return Err(VmRefusal::InvalidCtorObject);
    };
    let start = nat_as_usize(&start_obj, "ByteSlice.beq", argument)?.unwrap_or(usize::MAX);
    let end = nat_as_usize(&end_obj, "ByteSlice.beq", argument)?.unwrap_or(usize::MAX);
    Ok((byte_array, start, end))
}

fn lookup_base_mutex(id: u64) -> Result<Arc<BaseMutexState>, VmRefusal> {
    base_mutex_registry()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(&id)
        .cloned()
        .ok_or(VmRefusal::InvalidCtorObject)
}

fn lookup_rec_mutex(id: u64) -> Result<Arc<RecMutexState>, VmRefusal> {
    rec_mutex_registry()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(&id)
        .cloned()
        .ok_or(VmRefusal::InvalidCtorObject)
}

fn lookup_shared_mutex(id: u64) -> Result<Arc<SharedMutexState>, VmRefusal> {
    shared_mutex_registry()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(&id)
        .cloned()
        .ok_or(VmRefusal::InvalidCtorObject)
}

fn lookup_condvar(id: u64) -> Result<Arc<CondvarState>, VmRefusal> {
    condvar_registry()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(&id)
        .cloned()
        .ok_or(VmRefusal::InvalidCtorObject)
}

#[cfg(unix)]
fn set_access_rights_impl(filename: &str, mode: u32) -> Obj {
    use std::os::unix::fs::PermissionsExt;
    match std::fs::set_permissions(filename, std::fs::Permissions::from_mode(mode)) {
        Ok(()) => io_ok(Obj::mk_nat(0)),
        Err(err) => io_user_err(&format!("chmod failed for {filename}: {err}")),
    }
}

#[cfg(not(unix))]
fn set_access_rights_impl(_filename: &str, _mode: u32) -> Obj {
    io_user_err("IO.Prim.setAccessRights is only supported on Unix hosts")
}

fn create_temp_dir_impl() -> Obj {
    let base = std::env::temp_dir();
    let pid = std::process::id();
    for _ in 0..64 {
        let seq = TEMP_DIR_COUNTER.fetch_add(1, Ordering::Relaxed);
        let candidate = base.join(format!("fln-tmp-{pid}-{seq}"));
        let mut builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        match builder.create(&candidate) {
            Ok(()) => return io_ok(Obj::mk_string(&candidate.to_string_lossy())),
            Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(err) => {
                return io_user_err(&format!(
                    "IO.FS.createTempDir failed at {}: {err}",
                    candidate.display()
                ));
            }
        }
    }
    io_user_err("IO.FS.createTempDir exhausted unique directory attempts")
}

fn create_temp_file_impl() -> Obj {
    let base = std::env::temp_dir();
    let pid = std::process::id();
    for _ in 0..64 {
        let seq = TEMP_FILE_COUNTER.fetch_add(1, Ordering::Relaxed);
        let candidate = base.join(format!("fln-tmpfile-{pid}-{seq}"));
        let mut opts = std::fs::OpenOptions::new();
        opts.read(true).write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            opts.mode(0o600);
        }
        match opts.open(&candidate) {
            Ok(file) => {
                drop(file);
                let path_str = candidate.to_string_lossy().into_owned();
                let path_obj = Obj::mk_string(&path_str);
                // Mode 3 = `IO.FS.Mode.readWrite` (r+).
                match Obj::try_file_open(&path_obj, &Obj::mk_nat(3), &Obj::mk_nat(0)) {
                    Ok(transport) => {
                        let ok = transport
                            .try_ctor_child(1)
                            .is_some_and(|flag| flag.is_scalar() && flag.unbox() == 1);
                        if ok && let Some(handle) = transport.try_ctor_child(0) {
                            return io_ok(Obj::mk_ctor(0, vec![handle, path_obj], &[]));
                        }
                        return io_user_err(&format!(
                            "IO.FS.createTempFile failed to wrap handle at {path_str}"
                        ));
                    }
                    Err(err) => {
                        return io_user_err(&format!(
                            "IO.FS.createTempFile handle open failed at {path_str}: {err:?}"
                        ));
                    }
                }
            }
            Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(err) => {
                return io_user_err(&format!(
                    "IO.FS.createTempFile failed at {}: {err}",
                    candidate.display()
                ));
            }
        }
    }
    io_user_err("IO.FS.createTempFile exhausted unique file attempts")
}

fn mk_process_child_obj(stdin: Obj, stdout: Obj, stderr: Obj, id: u64) -> Obj {
    let mut scalar = [0u8; 16];
    scalar[..8].copy_from_slice(&HANDLE_MAGIC_PROCESS_CHILD.to_ne_bytes());
    scalar[8..].copy_from_slice(&id.to_ne_bytes());
    Obj::mk_ctor(0, vec![stdin, stdout, stderr], &scalar)
}

fn decode_process_child_handle(
    value: &Obj,
    operation: &'static str,
    argument: usize,
) -> Result<u64, VmRefusal> {
    if value.is_scalar() {
        return Err(VmRefusal::TypeMismatch {
            operation,
            argument,
            expected: "IO.Process.Child",
            actual: ValueKind::Scalar,
        });
    }
    let floor = 3 * std::mem::size_of::<usize>();
    let Some(magic) = value.try_ctor_scalar_u64(floor) else {
        return Err(VmRefusal::InvalidCtorObject);
    };
    let Some(id) = value.try_ctor_scalar_u64(floor + 8) else {
        return Err(VmRefusal::InvalidCtorObject);
    };
    if magic != HANDLE_MAGIC_PROCESS_CHILD {
        return Err(VmRefusal::TypeMismatch {
            operation,
            argument,
            expected: "IO.Process.Child",
            actual: ValueKind::Ctor(value.header().tag),
        });
    }
    Ok(id)
}

fn spawn_process_impl(spawn_args: &Obj) -> Result<Obj, VmRefusal> {
    if spawn_args.is_scalar() {
        return Err(VmRefusal::TypeMismatch {
            operation: "IO.Process.spawn",
            argument: 0,
            expected: "IO.Process.SpawnArgs",
            actual: ValueKind::Scalar,
        });
    }
    let stdio_cfg = spawn_args
        .try_ctor_child(0)
        .ok_or(VmRefusal::InvalidCtorObject)?;
    let cmd_obj = spawn_args
        .try_ctor_child(1)
        .ok_or(VmRefusal::InvalidCtorObject)?;
    let argv_obj = spawn_args
        .try_ctor_child(2)
        .ok_or(VmRefusal::InvalidCtorObject)?;
    let cwd_obj = spawn_args
        .try_ctor_child(3)
        .ok_or(VmRefusal::InvalidCtorObject)?;
    let env_obj = spawn_args
        .try_ctor_child(4)
        .ok_or(VmRefusal::InvalidCtorObject)?;

    let (stdin_mode, stdout_mode, stderr_mode) = if let Some(w) = stdio_cfg.try_ctor_scalar_u32(0) {
        let b = w.to_le_bytes();
        (b[0], b[1], b[2])
    } else {
        (1, 1, 1)
    };
    let flags_off = 5 * std::mem::size_of::<usize>();
    let inherit_env = spawn_args
        .try_ctor_scalar_u32(flags_off)
        .is_none_or(|w| w.to_le_bytes()[0] != 0);

    let cmd_str = string_value(&cmd_obj, "IO.Process.spawn", 0)?;
    if cmd_str.as_bytes().contains(&0) {
        return Ok(io_user_err("command path contains embedded NUL byte"));
    }
    let (argv_len, _) = array_value(&argv_obj, "IO.Process.spawn", 0)?;
    let mut argv = Vec::with_capacity(argv_len);
    for i in 0..argv_len {
        let arg_str = string_value(&argv_obj.array_child(i), "IO.Process.spawn", 0)?;
        if arg_str.as_bytes().contains(&0) {
            return Ok(io_user_err("command argument contains embedded NUL byte"));
        }
        argv.push(arg_str);
    }

    let cwd_str = if !cwd_obj.is_scalar()
        && let Some(inner) = cwd_obj.try_ctor_child(0)
    {
        let s = string_value(&inner, "IO.Process.spawn", 0)?;
        if s.as_bytes().contains(&0) {
            return Ok(io_user_err("cwd contains embedded NUL byte"));
        }
        Some(s)
    } else {
        None
    };

    let (env_len, _) = array_value(&env_obj, "IO.Process.spawn", 0)?;
    let mut env_updates = Vec::with_capacity(env_len);
    for i in 0..env_len {
        let pair = env_obj.array_child(i);
        let key_obj = pair.try_ctor_child(0).ok_or(VmRefusal::InvalidCtorObject)?;
        let val_opt = pair.try_ctor_child(1).ok_or(VmRefusal::InvalidCtorObject)?;
        let key_str = string_value(&key_obj, "IO.Process.spawn", 0)?;
        if key_str.as_bytes().contains(&0) {
            return Ok(io_user_err("env key contains embedded NUL byte"));
        }
        if val_opt.is_scalar() {
            env_updates.push((key_str, None));
        } else if let Some(val_obj) = val_opt.try_ctor_child(0) {
            let val_str = string_value(&val_obj, "IO.Process.spawn", 0)?;
            if val_str.as_bytes().contains(&0) {
                return Ok(io_user_err("env value contains embedded NUL byte"));
            }
            env_updates.push((key_str, Some(val_str)));
        }
    }

    match fln_rt::process::vm_spawn_process(
        &cmd_str,
        &argv,
        cwd_str.as_deref(),
        inherit_env,
        &env_updates,
        stdin_mode,
        stdout_mode,
        stderr_mode,
    ) {
        Ok(id) => Ok(io_ok(mk_process_child_obj(
            Obj::mk_nat(0),
            Obj::mk_nat(0),
            Obj::mk_nat(0),
            id,
        ))),
        Err(err) => Ok(io_user_err(&err)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn permission_mode_rejects_non_scalars_and_overflow_before_io() {
        let check = |mode, kind| {
            let result = Intrinsic::IoPrimSetAccessRights.invoke(
                "extern:IO.Prim.setAccessRights",
                &[Obj::mk_string(""), mode],
            );
            assert!(matches!(
                result,
                Err(IntrinsicFailure::Refused(VmRefusal::TypeMismatch {
                    operation: "IO.Prim.setAccessRights",
                    argument: 1,
                    expected: "UInt32",
                    actual,
                })) if actual == kind
            ));
        };
        check(Obj::mk_string("644"), ValueKind::String);
        #[cfg(target_pointer_width = "64")]
        check(Obj::mk_nat(u32::MAX as usize + 1), ValueKind::Scalar);
    }
}
