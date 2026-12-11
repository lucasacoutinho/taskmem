use vstd::prelude::*;

verus! {

/// Byte length of the CRC32C-covered body inside a 64-byte `.tmreg` half record.
pub const HALF_BODY_SIZE: usize = 60;

/// Maximum payload width in bits for a `.tmreg` slot.
pub const MAX_ARENA_BITS: u32 = 256;

/// Validated `.tmreg` half-record contents (`src/storage/arena.rs`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ArenaSlot {
    pub generation: u64,
    pub bits: u32,
    pub payload: Vec<u8>,
    pub receipt: [u8; 12],
}

/// Two-half `.tmreg` selection result (`src/storage/arena.rs::select`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HalfSelection {
    None,
    Half0,
    Half1,
    Conflict,
}

pub open spec fn payload_byte_len(bits: u32) -> nat {
    ((bits as nat) + 7) / 8
}

pub open spec fn valid_slot_shape(bits: u32, payload: Seq<u8>) -> bool {
    &&& bits <= MAX_ARENA_BITS
    &&& payload.len() == payload_byte_len(bits)
    &&& (bits % 8 == 0 || (payload[0] >> ((bits % 8) as u8)) == 0)
}

pub open spec fn slots_equal(a: ArenaSlot, b: ArenaSlot) -> bool {
    &&& a.generation == b.generation
    &&& a.bits == b.bits
    &&& a.payload@ == b.payload@
    &&& a.receipt@ == b.receipt@
}

fn bytes_equal(a: &[u8], b: &[u8]) -> (equal: bool)
    ensures equal == (a@ == b@)
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a@.len(),
            a@.len() == b@.len(),
            forall |j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

fn receipt_equal(a: &[u8; 12], b: &[u8; 12]) -> (equal: bool)
    ensures equal == (a@ == b@)
{
    let mut i: usize = 0;
    while i < 12
        invariant
            i <= 12,
            forall |j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases 12 - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

/// Verifies `.tmreg` slot selection between two decoded halves.
#[allow(clippy::if_same_then_else)]
pub fn select_record_half(
    half0: Option<&ArenaSlot>,
    half1: Option<&ArenaSlot>,
) -> (choice: HalfSelection)
    ensures
        match (half0, half1) {
            (Option::None, Option::None) => choice == HalfSelection::None,
            (Option::Some(_), Option::None) => choice == HalfSelection::Half0,
            (Option::None, Option::Some(_)) => choice == HalfSelection::Half1,
            (Option::Some(s0), Option::Some(s1)) =>
                if s1.generation > s0.generation {
                    choice == HalfSelection::Half1
                } else if s0.generation > s1.generation {
                    choice == HalfSelection::Half0
                } else if slots_equal(*s0, *s1) {
                    choice == HalfSelection::Half0
                } else {
                    choice == HalfSelection::Conflict
                },
        }
{
    match (half0, half1) {
        (None, None) => HalfSelection::None,
        (Some(_), None) => HalfSelection::Half0,
        (None, Some(_)) => HalfSelection::Half1,
        (Some(s0), Some(s1)) => {
            if s1.generation > s0.generation {
                HalfSelection::Half1
            } else if s0.generation > s1.generation {
                HalfSelection::Half0
            } else if s0.bits == s1.bits
                && bytes_equal(&s0.payload, &s1.payload)
                && receipt_equal(&s0.receipt, &s1.receipt)
            {
                HalfSelection::Half0
            } else {
                HalfSelection::Conflict
            }
        }
    }
}

/// Crash-safety theorem: tearing or corrupting the inactive successor half preserves the active half.
pub proof fn torn_successor_preserves_active(active: ArenaSlot)
    ensures
        select_record_half_spec(Some(active), None) == HalfSelection::Half0,
        select_record_half_spec(None, Some(active)) == HalfSelection::Half1,
{}

pub open spec fn select_record_half_spec(
    half0: Option<ArenaSlot>,
    half1: Option<ArenaSlot>,
) -> HalfSelection {
    match (half0, half1) {
        (Option::None, Option::None) => HalfSelection::None,
        (Option::Some(_), Option::None) => HalfSelection::Half0,
        (Option::None, Option::Some(_)) => HalfSelection::Half1,
        (Option::Some(s0), Option::Some(s1)) =>
            if s1.generation > s0.generation {
                HalfSelection::Half1
            } else if s0.generation > s1.generation {
                HalfSelection::Half0
            } else if slots_equal(s0, s1) {
                HalfSelection::Half0
            } else {
                HalfSelection::Conflict
            },
    }
}

/// Monotonicity theorem: a valid successor at `generation + 1` strictly supersedes the prior half.
pub proof fn successor_supersedes_prior(prior: ArenaSlot, successor: ArenaSlot)
    requires successor.generation > prior.generation
    ensures
        select_record_half_spec(Some(prior), Some(successor)) == HalfSelection::Half1,
        select_record_half_spec(Some(successor), Some(prior)) == HalfSelection::Half0,
{}

fn write_u64_le(buf: &mut [u8; 60], offset: usize, val: u64)
    requires offset + 8 <= 60
    ensures
        final(buf)@[offset as int] == (val & 0xFF) as u8,
        final(buf)@[offset as int + 1] == ((val >> 8) & 0xFF) as u8,
        final(buf)@[offset as int + 2] == ((val >> 16) & 0xFF) as u8,
        final(buf)@[offset as int + 3] == ((val >> 24) & 0xFF) as u8,
        final(buf)@[offset as int + 4] == ((val >> 32) & 0xFF) as u8,
        final(buf)@[offset as int + 5] == ((val >> 40) & 0xFF) as u8,
        final(buf)@[offset as int + 6] == ((val >> 48) & 0xFF) as u8,
        final(buf)@[offset as int + 7] == ((val >> 56) & 0xFF) as u8,
        forall |i: int| 0 <= i < 60 && (i < offset || i >= offset + 8) ==> final(buf)@[i] == old(buf)@[i],
{
    buf[offset] = (val & 0xFF) as u8;
    buf[offset + 1] = ((val >> 8) & 0xFF) as u8;
    buf[offset + 2] = ((val >> 16) & 0xFF) as u8;
    buf[offset + 3] = ((val >> 24) & 0xFF) as u8;
    buf[offset + 4] = ((val >> 32) & 0xFF) as u8;
    buf[offset + 5] = ((val >> 40) & 0xFF) as u8;
    buf[offset + 6] = ((val >> 48) & 0xFF) as u8;
    buf[offset + 7] = ((val >> 56) & 0xFF) as u8;
}

fn read_u64_le(buf: &[u8; 60], offset: usize) -> (val: u64)
    requires offset + 8 <= 60
    ensures
        val == (buf@[offset as int] as u64)
            | ((buf@[offset as int + 1] as u64) << 8)
            | ((buf@[offset as int + 2] as u64) << 16)
            | ((buf@[offset as int + 3] as u64) << 24)
            | ((buf@[offset as int + 4] as u64) << 32)
            | ((buf@[offset as int + 5] as u64) << 40)
            | ((buf@[offset as int + 6] as u64) << 48)
            | ((buf@[offset as int + 7] as u64) << 56),
{
    (buf[offset] as u64)
        | ((buf[offset + 1] as u64) << 8)
        | ((buf[offset + 2] as u64) << 16)
        | ((buf[offset + 3] as u64) << 24)
        | ((buf[offset + 4] as u64) << 32)
        | ((buf[offset + 5] as u64) << 40)
        | ((buf[offset + 6] as u64) << 48)
        | ((buf[offset + 7] as u64) << 56)
}

fn write_u32_le(buf: &mut [u8; 60], offset: usize, val: u32)
    requires offset + 4 <= 60
    ensures
        final(buf)@[offset as int] == (val & 0xFF) as u8,
        final(buf)@[offset as int + 1] == ((val >> 8) & 0xFF) as u8,
        final(buf)@[offset as int + 2] == ((val >> 16) & 0xFF) as u8,
        final(buf)@[offset as int + 3] == ((val >> 24) & 0xFF) as u8,
        forall |i: int| 0 <= i < 60 && (i < offset || i >= offset + 4) ==> final(buf)@[i] == old(buf)@[i],
{
    buf[offset] = (val & 0xFF) as u8;
    buf[offset + 1] = ((val >> 8) & 0xFF) as u8;
    buf[offset + 2] = ((val >> 16) & 0xFF) as u8;
    buf[offset + 3] = ((val >> 24) & 0xFF) as u8;
}

fn read_u32_le(buf: &[u8; 60], offset: usize) -> (val: u32)
    requires offset + 4 <= 60
    ensures
        val == (buf@[offset as int] as u32)
            | ((buf@[offset as int + 1] as u32) << 8)
            | ((buf@[offset as int + 2] as u32) << 16)
            | ((buf@[offset as int + 3] as u32) << 24),
{
    (buf[offset] as u32)
        | ((buf[offset + 1] as u32) << 8)
        | ((buf[offset + 2] as u32) << 16)
        | ((buf[offset + 3] as u32) << 24)
}

proof fn u64_le_roundtrip(val: u64)
    ensures
        (((val & 0xFF) as u8) as u64)
            | ((((val >> 8) & 0xFF) as u8 as u64) << 8)
            | ((((val >> 16) & 0xFF) as u8 as u64) << 16)
            | ((((val >> 24) & 0xFF) as u8 as u64) << 24)
            | ((((val >> 32) & 0xFF) as u8 as u64) << 32)
            | ((((val >> 40) & 0xFF) as u8 as u64) << 40)
            | ((((val >> 48) & 0xFF) as u8 as u64) << 48)
            | ((((val >> 56) & 0xFF) as u8 as u64) << 56)
            == val
{
    assert(
        (((val & 0xFF) as u8) as u64)
            | ((((val >> 8) & 0xFF) as u8 as u64) << 8)
            | ((((val >> 16) & 0xFF) as u8 as u64) << 16)
            | ((((val >> 24) & 0xFF) as u8 as u64) << 24)
            | ((((val >> 32) & 0xFF) as u8 as u64) << 32)
            | ((((val >> 40) & 0xFF) as u8 as u64) << 40)
            | ((((val >> 48) & 0xFF) as u8 as u64) << 48)
            | ((((val >> 56) & 0xFF) as u8 as u64) << 56)
            == val
    ) by (bit_vector);
}

proof fn u32_le_roundtrip(val: u32)
    ensures
        (((val & 0xFF) as u8) as u32)
            | ((((val >> 8) & 0xFF) as u8 as u32) << 8)
            | ((((val >> 16) & 0xFF) as u8 as u32) << 16)
            | ((((val >> 24) & 0xFF) as u8 as u32) << 24)
            == val
{
    assert(
        (((val & 0xFF) as u8) as u32)
            | ((((val >> 8) & 0xFF) as u8 as u32) << 8)
            | ((((val >> 16) & 0xFF) as u8 as u32) << 16)
            | ((((val >> 24) & 0xFF) as u8 as u32) << 24)
            == val
    ) by (bit_vector);
}

/// Encodes the 60-byte CRC32C-covered body of a `.tmreg` half record.
pub fn encode_slot_body(
    bits: u32,
    generation: u64,
    payload: &[u8],
    receipt: &[u8; 12],
) -> (encoded: Option<[u8; 60]>)
    ensures
        encoded.is_some() == valid_slot_shape(bits, payload@),
        match encoded {
            Option::Some(raw) => {
                let size = payload_byte_len(bits) as int;
                &&& read_u64_le_spec(raw@, 0) == generation
                &&& read_u32_le_spec(raw@, 8) == bits
                &&& read_u32_le_spec(raw@, 12) == 1u32
                &&& (forall |i: int| 16 <= i < 48 - size ==> raw@[i] == 0u8)
                &&& (forall |i: int| 0 <= i < size ==> raw@[48 - size + i] == payload@[i])
                &&& (forall |i: int| 0 <= i < 12 ==> raw@[48 + i] == receipt@[i])
            }
            Option::None => true,
        },
{
    if bits > MAX_ARENA_BITS {
        return None;
    }
    let size = ((bits + 7) / 8) as usize;
    if payload.len() != size {
        return None;
    }
    let rem = (bits % 8) as u8;
    if rem != 0 && (payload[0] >> rem) != 0 {
        return None;
    }

    let mut raw = [0u8; 60];
    write_u64_le(&mut raw, 0, generation);
    write_u32_le(&mut raw, 8, bits);
    write_u32_le(&mut raw, 12, 1u32);
    proof {
        u64_le_roundtrip(generation);
        u32_le_roundtrip(bits);
        u32_le_roundtrip(1u32);
    }

    let payload_start = 48 - size;
    let mut i: usize = 0;
    while i < size
        invariant
            size == payload_byte_len(bits),
            size <= 32,
            payload_start == 48 - size,
            payload@.len() == size,
            i <= size,
            read_u64_le_spec(raw@, 0) == generation,
            read_u32_le_spec(raw@, 8) == bits,
            read_u32_le_spec(raw@, 12) == 1u32,
            forall |j: int| 16 <= j < payload_start ==> raw@[j] == 0u8,
            forall |j: int| 0 <= j < i ==> raw@[payload_start + j] == payload@[j],
        decreases size - i,
    {
        raw[payload_start + i] = payload[i];
        i += 1;
    }

    let mut r: usize = 0;
    while r < 12
        invariant
            size == payload_byte_len(bits),
            size <= 32,
            payload_start == 48 - size,
            payload@.len() == size,
            r <= 12,
            read_u64_le_spec(raw@, 0) == generation,
            read_u32_le_spec(raw@, 8) == bits,
            read_u32_le_spec(raw@, 12) == 1u32,
            forall |j: int| 16 <= j < payload_start ==> raw@[j] == 0u8,
            forall |j: int| 0 <= j < size ==> raw@[payload_start + j] == payload@[j],
            forall |j: int| 0 <= j < r ==> raw@[48 + j] == receipt@[j],
        decreases 12 - r,
    {
        raw[48 + r] = receipt[r];
        r += 1;
    }

    Some(raw)
}

pub open spec fn read_u64_le_spec(buf: Seq<u8>, offset: int) -> u64 {
    (buf[offset] as u64)
        | ((buf[offset + 1] as u64) << 8)
        | ((buf[offset + 2] as u64) << 16)
        | ((buf[offset + 3] as u64) << 24)
        | ((buf[offset + 4] as u64) << 32)
        | ((buf[offset + 5] as u64) << 40)
        | ((buf[offset + 6] as u64) << 48)
        | ((buf[offset + 7] as u64) << 56)
}

pub open spec fn read_u32_le_spec(buf: Seq<u8>, offset: int) -> u32 {
    (buf[offset] as u32)
        | ((buf[offset + 1] as u32) << 8)
        | ((buf[offset + 2] as u32) << 16)
        | ((buf[offset + 3] as u32) << 24)
}

/// Decodes and validates the 60-byte CRC32C-covered body of a `.tmreg` half record.
pub fn decode_slot_body(bits: u32, raw: &[u8; 60]) -> (decoded: Option<ArenaSlot>)
    ensures
        match decoded {
            Option::Some(slot) => {
                let size = payload_byte_len(bits) as int;
                &&& valid_slot_shape(bits, slot.payload@)
                &&& slot.bits == bits
                &&& slot.generation == read_u64_le_spec(raw@, 0)
                &&& read_u32_le_spec(raw@, 8) == bits
                &&& read_u32_le_spec(raw@, 12) == 1u32
                &&& (forall |i: int| 16 <= i < 48 - size ==> raw@[i] == 0u8)
                &&& (forall |i: int| 0 <= i < size ==> slot.payload@[i] == raw@[48 - size + i])
                &&& (forall |i: int| 0 <= i < 12 ==> slot.receipt@[i] == raw@[48 + i])
            }
            Option::None => {
                let size = payload_byte_len(bits) as int;
                ||| bits > MAX_ARENA_BITS
                ||| read_u32_le_spec(raw@, 8) != bits
                ||| read_u32_le_spec(raw@, 12) != 1u32
                ||| (exists |i: int| 16 <= i < 48 - size && raw@[i] != 0u8)
                ||| (bits % 8 != 0 && (raw@[48 - size] >> ((bits % 8) as u8)) != 0)
            }
        }
{
    if bits > MAX_ARENA_BITS {
        return None;
    }
    let size = ((bits + 7) / 8) as usize;
    if read_u32_le(raw, 8) != bits || read_u32_le(raw, 12) != 1u32 {
        return None;
    }
    let payload_start = 48 - size;
    let mut pad: usize = 16;
    while pad < payload_start
        invariant
            16 <= pad <= payload_start,
            payload_start == 48 - size,
            size == payload_byte_len(bits),
            forall |j: int| 16 <= j < pad ==> raw@[j] == 0u8,
        decreases payload_start - pad,
    {
        if raw[pad] != 0 {
            return None;
        }
        pad += 1;
    }
    let rem = (bits % 8) as u8;
    if rem != 0 && (raw[payload_start] >> rem) != 0 {
        return None;
    }
    let generation = read_u64_le(raw, 0);
    let mut payload: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < size
        invariant
            i <= size,
            size == payload_byte_len(bits),
            payload_start == 48 - size,
            payload@.len() == i,
            forall |j: int| 0 <= j < i ==> payload@[j] == raw@[payload_start + j],
        decreases size - i,
    {
        payload.push(raw[payload_start + i]);
        i += 1;
    }
    let mut receipt = [0u8; 12];
    let mut r: usize = 0;
    while r < 12
        invariant
            r <= 12,
            forall |j: int| 0 <= j < r ==> receipt@[j] == raw@[48 + j],
        decreases 12 - r,
    {
        receipt[r] = raw[48 + r];
        r += 1;
    }
    Some(ArenaSlot {
        generation,
        bits,
        payload,
        receipt,
    })
}

/// Verified codec round-trip: encoding any valid slot and decoding it recovers the exact slot.
pub fn encode_decode_roundtrip_check(
    bits: u32,
    generation: u64,
    payload: &[u8],
    receipt: &[u8; 12],
) -> (decoded: ArenaSlot)
    requires valid_slot_shape(bits, payload@)
    ensures
        decoded.generation == generation,
        decoded.bits == bits,
        decoded.payload@ == payload@,
        decoded.receipt@ == receipt@,
{
    let raw = encode_slot_body(bits, generation, payload, receipt).unwrap();
    let slot = decode_slot_body(bits, &raw).unwrap();
    assert(slot.payload@ =~= payload@);
    assert(slot.receipt@ =~= receipt@);
    slot
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roundtrip_and_selection_rules() {
        let receipt = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];
        let body = encode_slot_body(10, 42, &[0x03, 0xAB], &receipt).unwrap();
        let decoded = decode_slot_body(10, &body).unwrap();
        assert_eq!(decoded.generation, 42);
        assert_eq!(decoded.bits, 10);
        assert_eq!(decoded.payload, vec![0x03, 0xAB]);
        assert_eq!(decoded.receipt, receipt);

        // Non-zero high bit fails encode and decode.
        assert!(encode_slot_body(10, 42, &[0x04, 0xAB], &receipt).is_none());

        // Non-zero padding fails decode.
        let mut padded = body;
        padded[16] = 1;
        assert!(decode_slot_body(10, &padded).is_none());

        let mut conflict = decoded.clone();
        conflict.payload[1] ^= 1;
        assert_eq!(
            select_record_half(Some(&decoded), Some(&conflict)),
            HalfSelection::Conflict
        );
        conflict.generation += 1;
        assert_eq!(
            select_record_half(Some(&decoded), Some(&conflict)),
            HalfSelection::Half1
        );
    }
}
