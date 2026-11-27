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
    if bits > 256 {
        return Err(StoreError::invalid("arena payload exceeds 256 bits"));
    }
    Ok(bits.div_ceil(8) as usize)
}
fn valid_payload(bits: u32, payload: &[u8]) -> bool {
    bits <= 256
        && payload.len() == bits.div_ceil(8) as usize
        && (bits.is_multiple_of(8) || payload[0] >> (bits % 8) == 0)
}
pub fn encode(bits: u32, slot: &Slot) -> StoreResult<[u8; HALF_SIZE]> {
    if !valid_payload(bits, &slot.payload) {
        return Err(StoreError::invalid(
            "arena payload does not match its width",
        ));
    }
    let mut raw = [0; HALF_SIZE];
    raw[..8].copy_from_slice(&slot.generation.to_le_bytes());
    raw[8..12].copy_from_slice(&bits.to_le_bytes());
    raw[12..16].copy_from_slice(&1u32.to_le_bytes());
    raw[48 - slot.payload.len()..48].copy_from_slice(&slot.payload);
    raw[48..60].copy_from_slice(&slot.receipt);
    let checksum = crc32c::crc32c(&raw[..60]);
    raw[60..].copy_from_slice(&checksum.to_le_bytes());
    Ok(raw)
}
pub fn decode(bits: u32, raw: &[u8]) -> Option<Slot> {
    let size = width(bits).ok()?;
    if raw.len() != 64
        || raw[60..] != crc32c::crc32c(&raw[..60]).to_le_bytes()
        || raw[8..12] != bits.to_le_bytes()
        || raw[12..16] != 1u32.to_le_bytes()
        || raw[16..48 - size].iter().any(|&x| x != 0)
    {
        return None;
    }
    let payload = &raw[48 - size..48];
    if !valid_payload(bits, payload) {
        return None;
    }
    Some(Slot {
        generation: u64::from_le_bytes(raw[..8].try_into().ok()?),
        payload: payload.into(),
        receipt: raw[48..60].try_into().ok()?,
    })
}
pub fn select(bits: u32, record: &[u8]) -> StoreResult<Selected> {
    width(bits)?;
    let mut best: Option<Selected> = None;
    for (half, bytes) in record.chunks_exact(64).take(2).enumerate() {
        if let Some(slot) = decode(bits, bytes) {
            if let Some(existing) = &best {
                if slot.generation == existing.slot.generation && slot != existing.slot {
                    return Err(StoreError::record(
                        "conflicting register arena slots at the same version",
                    ));
                }
                if slot.generation <= existing.slot.generation {
                    continue;
                }
            }
            best = Some(Selected {
                half,
                slot,
                raw: bytes.try_into().unwrap(),
            });
        }
    }
    best.ok_or_else(|| StoreError::record("no valid register arena slot"))
}

fn offset(index: u64) -> StoreResult<u64> {
    // pread/pwrite use signed file offsets even on 64-bit Unix.
    if index > (i64::MAX as u64 - 127) / 128 {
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
fn durable_half(file: &File, off: u64, raw: &[u8; 64], protection: bool) -> StoreResult<()> {
    #[cfg(not(feature = "failpoints"))]
    {
        let _ = protection;
        write_all_at(file, off, raw)?;
    }
    #[cfg(feature = "failpoints")]
    {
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
    if !protection {
        crate::platform::failpoints::stop("arena_after_sync")?;
    }
    Ok(())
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
    let off = offset(index)?;
    let dir = SidecarDir::open(db, false)?;
    let lock = ExclusiveFile::lock(dir.file(&filename(namespace), true, false)?)?;
    let file = lock.file();
    let selected = read_locked(file, index, bits)?;
    let active = off + 64 * selected.half as u64;
    if selected.slot.generation == generation && selected.slot.receipt == receipt {
        durable_half(file, active, &selected.raw, true)?;
        return Ok(Advance {
            slot: selected.slot,
            duplicate: true,
        });
    }
    if selected.slot.generation != expected {
        return Err(StoreError::conflict("stale model version"));
    }
    let next = Slot {
        generation,
        payload: transition(&selected.slot)?,
        receipt,
    };
    let bytes = encode(bits, &next)?;
    #[cfg(feature = "failpoints")]
    let protect = !crate::platform::failpoints::mutation(
        crate::platform::failpoints::Mutation::SkipProtection,
    );
    #[cfg(not(feature = "failpoints"))]
    let protect = true;
    if protect {
        durable_half(file, active, &selected.raw, true)?;
    }
    durable_half(file, off + 64 * (1 - selected.half) as u64, &bytes, false)?;
    Ok(Advance {
        slot: next,
        duplicate: false,
    })
}
