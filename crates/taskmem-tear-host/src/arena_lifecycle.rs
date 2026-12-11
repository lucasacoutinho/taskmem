use crate::lifecycle::{Lifecycle, checked, generated};
use serde::{Deserialize, Serialize};
use taskmem::{
    domain::ErrorClass,
    storage::arena::{self, HALF_SIZE, RECORD_SIZE, Slot},
};
use tear_host::{Choice, Failure, g};

pub struct ArenaLifecycle;

const BITS: u32 = 13; // Non-byte-aligned width (2 bytes, top 3 bits of byte 0 must be zero).

#[derive(Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Action {
    Advance {
        lo_byte: u8,
        hi_byte: u8,
        receipt_tag: u8,
    },
    RepairInactive,
    CorruptInactive {
        byte_idx: usize,
        bit: u8,
    },
    InjectConflict {
        payload_xor: u8,
    },
    ReadSelect,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
struct ModelSlot {
    generation: u64,
    payload: Vec<u8>,
    receipt: [u8; 12],
}

#[derive(Serialize)]
pub struct Model {
    halves: [Option<ModelSlot>; 2],
}

impl Default for Model {
    fn default() -> Self {
        let initial = ModelSlot {
            generation: 0,
            payload: vec![0, 0],
            receipt: [0; 12],
        };
        Self {
            halves: [Some(initial), None],
        }
    }
}

impl Model {
    fn active(&self) -> Result<(usize, &ModelSlot), ()> {
        match (&self.halves[0], &self.halves[1]) {
            (Some(a), None) => Ok((0, a)),
            (None, Some(b)) => Ok((1, b)),
            (Some(a), Some(b)) => {
                if b.generation > a.generation {
                    Ok((1, b))
                } else if a.generation > b.generation || a == b {
                    Ok((0, a))
                } else {
                    Err(())
                }
            }
            (None, None) => Err(()),
        }
    }
}

pub struct App {
    record: [u8; RECORD_SIZE],
}

impl Default for App {
    fn default() -> Self {
        let initial = Slot {
            generation: 0,
            payload: vec![0, 0],
            receipt: [0; 12],
        };
        let mut record = [0u8; RECORD_SIZE];
        record[..HALF_SIZE].copy_from_slice(&arena::encode(BITS, &initial).unwrap());
        Self { record }
    }
}

#[derive(Debug, Deserialize, PartialEq, Serialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum Observation {
    Selected {
        half: usize,
        generation: u64,
        payload: Vec<u8>,
        receipt_head: u8,
    },
    ConflictDetected,
}

impl Lifecycle for ArenaLifecycle {
    const ID: &str = "arena_lifecycle";
    const DESCRIPTION: &str = "Model two-half .tmreg arena advances, inactive half repair, torn writes, and same-generation conflict detection";
    type Action = Action;
    type Model = Model;
    type App = App;
    type Observation = Observation;

    fn choices(model: &Model) -> Vec<Choice<Action>> {
        if model.active().is_err() {
            // Once a conflict is injected, only ReadSelect confirms persistent fail-closed rejection.
            return vec![generated("read_select", [])];
        }
        vec![
            generated(
                "advance",
                [
                    ("lo_byte", g::int(0, 255)),
                    ("hi_byte", g::int(0, 31)),
                    ("receipt_tag", g::int(1, 255)),
                ],
            )
            .weight(5),
            generated("repair_inactive", []).weight(2),
            generated(
                "corrupt_inactive",
                [
                    ("byte_idx", g::int(0, HALF_SIZE as i64 - 1)),
                    ("bit", g::int(0, 7)),
                ],
            )
            .weight(3),
            generated("inject_conflict", [("payload_xor", g::int(1, 255))]).weight(1),
            generated("read_select", []).weight(2),
        ]
    }

    fn advance(model: &mut Model, action: Action) -> Observation {
        match action {
            Action::Advance {
                lo_byte,
                hi_byte,
                receipt_tag,
            } => {
                let Ok((active_half, current)) = model.active() else {
                    return Observation::ConflictDetected;
                };
                let target_half = 1 - active_half;
                let mut receipt = [0u8; 12];
                receipt[0] = receipt_tag;
                let next = ModelSlot {
                    generation: current.generation + 1,
                    payload: vec![hi_byte & 0x1F, lo_byte],
                    receipt,
                };
                model.halves[target_half] = Some(next.clone());
                Observation::Selected {
                    half: target_half,
                    generation: next.generation,
                    payload: next.payload,
                    receipt_head: next.receipt[0],
                }
            }
            Action::RepairInactive => {
                let Ok((active_half, current)) = model.active() else {
                    return Observation::ConflictDetected;
                };
                let copy = current.clone();
                model.halves[1 - active_half] = Some(copy.clone());
                Observation::Selected {
                    half: 0,
                    generation: copy.generation,
                    payload: copy.payload,
                    receipt_head: copy.receipt[0],
                }
            }
            Action::CorruptInactive { .. } => {
                let Ok((active_half, current)) = model.active() else {
                    return Observation::ConflictDetected;
                };
                let survivor = current.clone();
                model.halves[1 - active_half] = None;
                Observation::Selected {
                    half: active_half,
                    generation: survivor.generation,
                    payload: survivor.payload,
                    receipt_head: survivor.receipt[0],
                }
            }
            Action::InjectConflict { payload_xor } => {
                let Ok((active_half, current)) = model.active() else {
                    return Observation::ConflictDetected;
                };
                let mut conflict = current.clone();
                conflict.payload[1] ^= payload_xor;
                model.halves[1 - active_half] = Some(conflict);
                Observation::ConflictDetected
            }
            Action::ReadSelect => match model.active() {
                Ok((half, slot)) => Observation::Selected {
                    half,
                    generation: slot.generation,
                    payload: slot.payload.clone(),
                    receipt_head: slot.receipt[0],
                },
                Err(()) => Observation::ConflictDetected,
            },
        }
    }

    fn apply(app: &mut App, action: Action) -> Result<Observation, Failure> {
        let read_obs = |record: &[u8; RECORD_SIZE]| match arena::select(BITS, record) {
            Ok(sel) => Ok(Observation::Selected {
                half: sel.half,
                generation: sel.slot.generation,
                payload: sel.slot.payload,
                receipt_head: sel.slot.receipt[0],
            }),
            Err(e) if e.class == ErrorClass::Record => Ok(Observation::ConflictDetected),
            Err(e) => Err(Failure::assert("arena::select", e.to_string())),
        };

        match action {
            Action::Advance {
                lo_byte,
                hi_byte,
                receipt_tag,
            } => {
                let Ok(current) = arena::select(BITS, &app.record) else {
                    return Ok(Observation::ConflictDetected);
                };
                let target_half = 1 - current.half;
                let mut receipt = [0u8; 12];
                receipt[0] = receipt_tag;
                let next = Slot {
                    generation: current.slot.generation + 1,
                    payload: vec![hi_byte & 0x1F, lo_byte],
                    receipt,
                };
                let encoded = checked("arena::encode", arena::encode(BITS, &next))?;
                let start = target_half * HALF_SIZE;
                app.record[start..start + HALF_SIZE].copy_from_slice(&encoded);
                read_obs(&app.record)
            }
            Action::RepairInactive => {
                let Ok(current) = arena::select(BITS, &app.record) else {
                    return Ok(Observation::ConflictDetected);
                };
                let encoded = checked("arena::encode", arena::encode(BITS, &current.slot))?;
                let start = (1 - current.half) * HALF_SIZE;
                app.record[start..start + HALF_SIZE].copy_from_slice(&encoded);
                read_obs(&app.record)
            }
            Action::CorruptInactive { byte_idx, bit } => {
                let Ok(current) = arena::select(BITS, &app.record) else {
                    return Ok(Observation::ConflictDetected);
                };
                let target_half = 1 - current.half;
                let start = target_half * HALF_SIZE;
                // First put a valid slot there if it was empty, then flip a single bit to test CRC32C rejection.
                let encoded = checked("arena::encode", arena::encode(BITS, &current.slot))?;
                app.record[start..start + HALF_SIZE].copy_from_slice(&encoded);
                app.record[start + byte_idx] ^= 1u8 << bit;
                read_obs(&app.record)
            }
            Action::InjectConflict { payload_xor } => {
                let Ok(current) = arena::select(BITS, &app.record) else {
                    return Ok(Observation::ConflictDetected);
                };
                let mut conflict = current.slot;
                conflict.payload[1] ^= payload_xor;
                let encoded = checked("arena::encode", arena::encode(BITS, &conflict))?;
                let start = (1 - current.half) * HALF_SIZE;
                app.record[start..start + HALF_SIZE].copy_from_slice(&encoded);
                read_obs(&app.record)
            }
            Action::ReadSelect => read_obs(&app.record),
        }
    }
}
