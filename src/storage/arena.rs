use crate::{
    domain::{StoreError, StoreResult},
    features::digest::sha256_hex,
    platform::locks::{ExclusiveFile, arena_supported},
    storage::io::filesystem::{SidecarDir, read_at, write_all_at},
};
use std::{fs::File, path::Path};

pub const HALF_SIZE: usize = 64;
pub const RECORD_SIZE: usize = 128;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Slot {
    pub generation: u64,
    pub payload: Vec<u8>,
    pub receipt: [u8; 12],
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Selected {
    pub half: usize,
    pub slot: Slot,
    raw: [u8; HALF_SIZE],
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Advance {
    pub slot: Slot,
    pub duplicate: bool,
}

pub fn ensure_supported() -> StoreResult<()> {
    if !arena_supported() {
        return Err(StoreError::unsupported_arena(
            "register arena requires flock and positional file I/O",
        ));
    }
    Ok(())
}
pub fn filename(namespace: &str) -> String {
    format!("{}.tmreg", &sha256_hex(namespace.as_bytes())[..16])
}

pub fn receipt(request: Option<&str>) -> StoreResult<[u8; 12]> {
    let mut bytes = [0; 12];
    if let Some(s) = request {
        let mut digest = [0u8; 32];
        hex::decode_to_slice(s, &mut digest)
            .map_err(|_| StoreError::invalid("expected SHA-256 hex digest"))?;
        bytes.copy_from_slice(&digest[..12]);
    }
    Ok(bytes)
}
fn width(bits: u32) -> StoreResult<usize> {
    let bytes = taskmem_scalar::arena_payload_bytes(bits);
    if bytes == taskmem_scalar::ARENA_INVALID_WIDTH {
        return Err(StoreError::invalid("arena payload exceeds 256 bits"));
    }
    Ok(usize::from(bytes))
}
fn valid_payload(bits: u32, payload: &[u8]) -> bool {
    taskmem_scalar::arena_payload_shape_valid(
        bits,
        payload.len() as u64,
        payload.first().copied().unwrap_or(0),
    )
}
pub fn encode(bits: u32, slot: &Slot) -> StoreResult<[u8; HALF_SIZE]> {
    if !valid_payload(bits, &slot.payload) {
        return Err(StoreError::invalid(
            "arena payload does not match its width",
        ));
    }
    let body =
        taskmem_core::arena::encode_slot_body(bits, slot.generation, &slot.payload, &slot.receipt)
            .ok_or_else(|| StoreError::invalid("arena payload does not match its width"))?;
    let mut raw = [0; HALF_SIZE];
    raw[..60].copy_from_slice(&body);
    let checksum = crc32c::crc32c(&body);
    raw[60..].copy_from_slice(&checksum.to_le_bytes());
    Ok(raw)
}
pub fn decode(bits: u32, raw: &[u8]) -> Option<Slot> {
    width(bits).ok()?;
    if raw.len() != HALF_SIZE || raw[60..] != crc32c::crc32c(&raw[..60]).to_le_bytes() {
        return None;
    }
    let body: &[u8; 60] = raw[..60].try_into().ok()?;
    let decoded = taskmem_core::arena::decode_slot_body(bits, body)?;
    Some(Slot {
        generation: decoded.generation,
        payload: decoded.payload,
        receipt: decoded.receipt,
    })
}
pub fn select(bits: u32, record: &[u8]) -> StoreResult<Selected> {
    width(bits)?;
    let mut halves = record.chunks_exact(64).take(2);
    let raw0 = halves.next();
    let raw1 = halves.next();
    let slot0 = raw0.and_then(|bytes| decode(bits, bytes));
    let slot1 = raw1.and_then(|bytes| decode(bits, bytes));
    let core0 = slot0.as_ref().map(|slot| taskmem_core::arena::ArenaSlot {
        generation: slot.generation,
        bits,
        payload: slot.payload.clone(),
        receipt: slot.receipt,
    });
    let core1 = slot1.as_ref().map(|slot| taskmem_core::arena::ArenaSlot {
        generation: slot.generation,
        bits,
        payload: slot.payload.clone(),
        receipt: slot.receipt,
    });
    let (v0, g0) = slot0
        .as_ref()
        .map_or((false, 0), |slot| (true, slot.generation));
    let (v1, g1) = slot1
        .as_ref()
        .map_or((false, 0), |slot| (true, slot.generation));
    let eq = slot0.is_some() && slot0 == slot1;
    let scalar_choice = taskmem_scalar::arena_choose_half(v0, g0, v1, g1, eq);
    let core_choice = taskmem_core::arena::select_record_half(core0.as_ref(), core1.as_ref());
    debug_assert_eq!(
        scalar_choice,
        match core_choice {
            taskmem_core::arena::HalfSelection::None => taskmem_scalar::HALF_NONE,
            taskmem_core::arena::HalfSelection::Half0 => taskmem_scalar::HALF_ZERO,
            taskmem_core::arena::HalfSelection::Half1 => taskmem_scalar::HALF_ONE,
            taskmem_core::arena::HalfSelection::Conflict => taskmem_scalar::HALF_CONFLICT,
        }
    );
    match core_choice {
        taskmem_core::arena::HalfSelection::Half0 => Ok(Selected {
            half: 0,
            slot: slot0.unwrap(),
            raw: raw0.unwrap().try_into().unwrap(),
        }),
        taskmem_core::arena::HalfSelection::Half1 => Ok(Selected {
            half: 1,
            slot: slot1.unwrap(),
            raw: raw1.unwrap().try_into().unwrap(),
        }),
        taskmem_core::arena::HalfSelection::Conflict => Err(StoreError::record(
            "conflicting register arena slots at the same version",
        )),
        taskmem_core::arena::HalfSelection::None => {
            Err(StoreError::record("no valid register arena slot"))
        }
    }
}

fn offset(index: u64) -> StoreResult<u64> {
    // pread/pwrite use signed file offsets even on 64-bit Unix.
    if !taskmem_scalar::arena_slot_offset_valid(index) {
        return Err(StoreError::record("arena slot offset overflow"));
    }
    Ok(index * 128)
}
pub fn read_locked(file: &File, index: u64, bits: u32) -> StoreResult<Selected> {
    ensure_supported()?;
    let mut bytes = [0; 128];
    let n = read_at(file, offset(index)?, &mut bytes)?;
    select(bits, &bytes[..n])
}
pub fn read(db: &Path, namespace: &str, index: u64, bits: u32) -> StoreResult<Selected> {
    ensure_supported()?;
    let dir = SidecarDir::open(db, false)?;
    let file = ExclusiveFile::lock(dir.file(&filename(namespace), false, false)?)?;
    read_locked(file.file(), index, bits)
}
/// Returns the arena lock after syncing the slot. The caller holds a SQLite writer reservation.
pub(super) fn initialize(
    db: &Path,
    namespace: &str,
    index: u64,
    bits: u32,
    slot: &Slot,
    create: bool,
) -> StoreResult<ExclusiveFile> {
    ensure_supported()?;
    let off = offset(index)?;
    let mut bytes = [0; 128];
    bytes[..64].copy_from_slice(&encode(bits, slot)?);
    let dir = SidecarDir::open(db, create)?;
    let file = ExclusiveFile::lock(dir.file(&filename(namespace), true, create)?)?;
    if file.file().metadata()?.len() < off {
        return Err(StoreError::record("arena ends before allocated record"));
    }
    write_all_at(file.file(), off, &bytes)?;
    file.file().sync_data()?;
    dir.sync()?;
    Ok(file)
}

#[cfg(feature = "failpoints")]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Phase {
    ProtectionWrite,
    ProtectionSync,
    SuccessorWrite,
    SuccessorSync,
}
#[cfg(feature = "failpoints")]
pub mod failpoints {
    use super::Phase;
    use std::{cell::RefCell, io};
    type Callback = Box<dyn FnMut(Phase, u64, usize) -> io::Result<usize>>;
    thread_local! {static HOOK:RefCell<Option<Callback>>=RefCell::new(None);}
    pub fn install(hook: Option<Callback>) {
        HOOK.with(|h| *h.borrow_mut() = hook);
    }
    pub(super) fn check(p: Phase, off: u64, n: usize) -> io::Result<usize> {
        HOOK.with(|h| match h.borrow_mut().as_mut() {
            Some(f) => f(p, off, n),
            None => Ok(n),
        })
    }
}
trait HalfWrite {
    #[cfg(feature = "failpoints")]
    const IS_PROTECTION: bool;
}
struct ProtectionHalf;
impl HalfWrite for ProtectionHalf {
    #[cfg(feature = "failpoints")]
    const IS_PROTECTION: bool = true;
}
struct SuccessorHalf;
impl HalfWrite for SuccessorHalf {
    #[cfg(feature = "failpoints")]
    const IS_PROTECTION: bool = false;
}

fn durable_half<W: HalfWrite>(file: &File, off: u64, raw: &[u8; HALF_SIZE]) -> StoreResult<()> {
    #[cfg(not(feature = "failpoints"))]
    {
        write_all_at(file, off, raw)?;
    }
    #[cfg(feature = "failpoints")]
    {
        let protection = W::IS_PROTECTION;
        let (write, sync) = if protection {
            (Phase::ProtectionWrite, Phase::ProtectionSync)
        } else {
            (Phase::SuccessorWrite, Phase::SuccessorSync)
        };
        use crate::platform::failpoints as control;
        let (write_point, sync_point) = if protection {
            ("arena_repair_write", "arena_repair_sync")
        } else {
            control::stop("arena_before_write")?;
            ("arena_successor_write", "arena_successor_sync")
        };
        use crate::storage::io::filesystem::{complete_write_at, write_at};
        complete_write_at(off, raw, |pos, remaining| {
            let n = failpoints::check(write, pos, remaining.len())?.min(remaining.len());
            let (n, report) = control::write_limit(write_point, pos, n)?;
            let (n, torn) = if !protection && pos == off {
                control::write_limit("arena_torn_write", pos, n)?
            } else {
                (n, false)
            };
            let n = write_at(file, pos, &remaining[..n])?;
            if report {
                control::wrote(write_point, pos, n)?;
            }
            if torn {
                control::wrote("arena_torn_write", pos, n)?;
            }
            Ok(n)
        })?;
        if !protection {
            control::stop("arena_before_sync")?;
        }
        control::stop(sync_point)?;
        failpoints::check(sync, off, 0)?;
    }
    // A visible, checksummed half can still be dirty after a failed sync.
    // Neither a replay nor a fresh successor may acknowledge until sync succeeds.
    file.sync_data()?;
    #[cfg(feature = "failpoints")]
    if !W::IS_PROTECTION {
        crate::platform::failpoints::stop("arena_after_sync")?;
    }
    Ok(())
}

/// Typestate for a locked two-half arena record (`SelectedRecord -> ProtectedRecord`).
/// In production builds, the successor half can only be written after `protect()` completes.
struct SelectedRecord {
    selected: Selected,
}
struct ProtectedRecord {
    active_half: usize,
}
struct LockedRecord<'a, S> {
    file: &'a File,
    off: u64,
    state: S,
}
impl<'a> LockedRecord<'a, SelectedRecord> {
    fn open(file: &'a File, index: u64, bits: u32) -> StoreResult<Self> {
        let off = offset(index)?;
        let selected = read_locked(file, index, bits)?;
        Ok(Self {
            file,
            off,
            state: SelectedRecord { selected },
        })
    }
    fn selected(&self) -> &Selected {
        &self.state.selected
    }
    fn active_offset(&self) -> u64 {
        self.off + (HALF_SIZE as u64) * self.state.selected.half as u64
    }
    fn protect(self) -> StoreResult<LockedRecord<'a, ProtectedRecord>> {
        let active = self.active_offset();
        durable_half::<ProtectionHalf>(self.file, active, &self.state.selected.raw)?;
        Ok(LockedRecord {
            file: self.file,
            off: self.off,
            state: ProtectedRecord {
                active_half: self.state.selected.half,
            },
        })
    }
    fn replay_duplicate(self) -> StoreResult<Advance> {
        let active = self.active_offset();
        durable_half::<ProtectionHalf>(self.file, active, &self.state.selected.raw)?;
        Ok(Advance {
            slot: self.state.selected.slot,
            duplicate: true,
        })
    }
    #[cfg(feature = "failpoints")]
    fn skip_protection_for_fault_test(self) -> LockedRecord<'a, ProtectedRecord> {
        LockedRecord {
            file: self.file,
            off: self.off,
            state: ProtectedRecord {
                active_half: self.state.selected.half,
            },
        }
    }
}
impl LockedRecord<'_, ProtectedRecord> {
    fn commit_successor(self, encoded: &[u8; HALF_SIZE]) -> StoreResult<()> {
        let successor_off = self.off + (HALF_SIZE as u64) * (1 - self.state.active_half) as u64;
        durable_half::<SuccessorHalf>(self.file, successor_off, encoded)
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "Preserve the public Rust calling convention for existing callers"
)]
pub fn advance(
    db: &Path,
    namespace: &str,
    index: u64,
    bits: u32,
    expected: u64,
    count: u64,
    request: &str,
    transition: impl FnOnce(&Slot) -> StoreResult<Vec<u8>>,
) -> StoreResult<Advance> {
    ensure_supported()?;
    let generation = expected
        .checked_add(count)
        .filter(|v| count > 0 && *v <= i64::MAX as u64)
        .ok_or_else(|| StoreError::invalid("invalid advance length or version"))?;
    let receipt = receipt(Some(request))?;
    let dir = SidecarDir::open(db, false)?;
    let lock = ExclusiveFile::lock(dir.file(&filename(namespace), true, false)?)?;
    let record = LockedRecord::open(lock.file(), index, bits)?;
    if record.selected().slot.generation == generation && record.selected().slot.receipt == receipt
    {
        return record.replay_duplicate();
    }
    if record.selected().slot.generation != expected {
        return Err(StoreError::conflict("stale model version"));
    }
    let next = Slot {
        generation,
        payload: transition(&record.selected().slot)?,
        receipt,
    };
    let bytes = encode(bits, &next)?;
    #[cfg(feature = "failpoints")]
    let protected = if crate::platform::failpoints::mutation(
        crate::platform::failpoints::Mutation::SkipProtection,
    ) {
        record.skip_protection_for_fault_test()
    } else {
        record.protect()?
    };
    #[cfg(not(feature = "failpoints"))]
    let protected = record.protect()?;
    protected.commit_successor(&bytes)?;
    Ok(Advance {
        slot: next,
        duplicate: false,
    })
}
