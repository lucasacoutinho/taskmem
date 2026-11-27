//! Finite-model runtime: pure state transitions behind `taskmem model ...`
//! (port of the value-level parts of `taskmem/model_store.py`).
//!
//! Storage, versions, retry receipts and arena slots belong to the store; this
//! module only creates, advances and reads one model's catalogue and payload.
//! `register`, `machine` and `temporal` follow `model_store.py` exactly.
//! `six_state`, `overlap_register` and `lazy_migration` have no Python
//! model-store oracle: each packs its family's own `start`/`step` state (see the
//! family module's `model_create` documentation).

use num_bigint::BigUint;
use num_traits::Zero;
use serde_json::{Value, json};

use super::num::invalid;
use crate::domain::StoreResult;

/// Largest batch accepted by `model_advance_batch` (`machines.MAX_EVENTS`).
pub const MAX_EVENTS: usize = 100_000;
/// Packed payloads up to this many bytes (256 bits) are stored inline.
pub const INLINE_PAYLOAD_BYTES: usize = 32;
/// Largest model version (`model_store.MAX_VERSION`).
pub const MAX_VERSION: u64 = (1 << 63) - 1;

const ACCOUNTING: &str =
    "Payload excludes the fixed catalogue, SQLite metadata, version clock and retry digest.";

/// Persistent model families.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ModelKind {
    Register,
    Machine,
    Temporal,
    SixState,
    OverlapRegister,
    LazyMigration,
}

impl ModelKind {
    pub fn parse(family: &str) -> StoreResult<Self> {
        Ok(match family {
            "register" => Self::Register,
            "machine" => Self::Machine,
            "temporal" => Self::Temporal,
            "six_state" => Self::SixState,
            "overlap_register" => Self::OverlapRegister,
            "lazy_migration" => Self::LazyMigration,
            _ => {
                return Err(invalid(
                    "persistent families are register, machine and temporal \
                     (plus six_state, overlap_register and lazy_migration)",
                ));
            }
        })
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Register => "register",
            Self::Machine => "machine",
            Self::Temporal => "temporal",
            Self::SixState => "six_state",
            Self::OverlapRegister => "overlap_register",
            Self::LazyMigration => "lazy_migration",
        }
    }

    /// Payload encoding reported by `inspect`.
    pub fn encoding(self) -> &'static str {
        if self == Self::Temporal {
            "rational-vector-json"
        } else {
            "packed-bits"
        }
    }
}

/// Model payload bytes: big-endian packed bits (or temporal JSON text).
/// Up to [`INLINE_PAYLOAD_BYTES`] bytes live inline without a heap allocation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Payload {
    Inline {
        len: u8,
        bytes: [u8; INLINE_PAYLOAD_BYTES],
    },
    Heap(Vec<u8>),
}

impl Payload {
    pub fn from_bytes(data: &[u8]) -> Self {
        if data.len() <= INLINE_PAYLOAD_BYTES {
            let mut bytes = [0u8; INLINE_PAYLOAD_BYTES];
            bytes[..data.len()].copy_from_slice(data);
            Self::Inline {
                len: data.len() as u8,
                bytes,
            }
        } else {
            Self::Heap(data.to_vec())
        }
    }

    /// `model_store._payload`: `value.to_bytes((bits + 7) // 8, "big")`.
    pub fn pack(value: &BigUint, bits: u32) -> StoreResult<Self> {
        if value.bits() > u64::from(bits) {
            return Err(invalid(
                "model state is outside its configured payload width",
            ));
        }
        let width = (bits as usize).div_ceil(8);
        let digits = if value.is_zero() {
            Vec::new()
        } else {
            value.to_bytes_be()
        };
        if width <= INLINE_PAYLOAD_BYTES {
            let mut bytes = [0u8; INLINE_PAYLOAD_BYTES];
            bytes[width - digits.len()..width].copy_from_slice(&digits);
            Ok(Self::Inline {
                len: width as u8,
                bytes,
            })
        } else {
            let mut bytes = vec![0u8; width];
            bytes[width - digits.len()..].copy_from_slice(&digits);
            Ok(Self::Heap(bytes))
        }
    }

    pub fn as_bytes(&self) -> &[u8] {
        match self {
            Self::Inline { len, bytes } => &bytes[..*len as usize],
            Self::Heap(bytes) => bytes,
        }
    }

    pub fn is_inline(&self) -> bool {
        matches!(self, Self::Inline { .. })
    }

    /// `int.from_bytes(payload, "big")`
    pub fn value(&self) -> BigUint {
        BigUint::from_bytes_be(self.as_bytes())
    }
}

/// One model's public state: catalogue, payload width, payload and version.
#[derive(Debug, Clone, PartialEq)]
pub struct ModelState {
    pub kind: ModelKind,
    pub config: Value,
    pub bits: u32,
    pub payload: Payload,
    pub version: u64,
}

impl ModelState {
    /// Rebuild a stored model, checking that the payload matches its width.
    pub fn from_parts(
        family: &str,
        config: Value,
        bits: u32,
        payload: &[u8],
        version: u64,
    ) -> StoreResult<Self> {
        let kind = ModelKind::parse(family)?;
        if version > MAX_VERSION {
            return Err(invalid("model version is out of range"));
        }
        if kind == ModelKind::Temporal {
            if bits as usize != 8 * payload.len() {
                return Err(invalid("temporal payload width does not match its bytes"));
            }
        } else if payload.len() != (bits as usize).div_ceil(8)
            || BigUint::from_bytes_be(payload).bits() > u64::from(bits)
        {
            return Err(invalid(
                "model state is outside its configured payload width",
            ));
        }
        Ok(Self {
            kind,
            config,
            bits,
            payload: Payload::from_bytes(payload),
            version,
        })
    }

    /// Canonical catalogue text (`core._json(config)`).
    pub fn catalogue(&self) -> String {
        serde_json::to_string(&self.config).expect("JSON values serialize")
    }

    /// `model_store._inspect` without the store-owned `name`.
    pub fn inspect(&self) -> Value {
        json!({
            "family": self.kind.as_str(),
            "version": self.version,
            "payload_bits": self.bits,
            "payload_bytes": self.payload.as_bytes().len(),
            "catalogue_bytes": self.catalogue().len(),
            "encoding": self.kind.encoding(),
            "accounting": ACCOUNTING,
        })
    }

    fn temporal_state(&self) -> StoreResult<Vec<String>> {
        serde_json::from_slice::<Vec<String>>(self.payload.as_bytes())
            .map_err(|_| invalid("temporal payload is not a rational-vector-json array"))
    }
}

fn temporal_payload(state: &[String]) -> Payload {
    Payload::from_bytes(
        serde_json::to_string(state)
            .expect("strings serialize")
            .as_bytes(),
    )
}

/// `model_store.create` value logic: compile `specification` into a version-0 model.
pub fn create_model_state(family: &str, specification: &Value) -> StoreResult<ModelState> {
    if !specification.is_object() {
        return Err(invalid("specification must be a JSON object"));
    }
    let kind = ModelKind::parse(family)?;
    let (config, bits, payload) = match kind {
        ModelKind::Temporal => {
            let (config, state) = crate::math::temporal::model_create(specification)?;
            let payload = temporal_payload(&state);
            let bits = 8 * payload.as_bytes().len() as u32;
            (config, bits, payload)
        }
        _ => {
            let (config, bits, value) = match kind {
                ModelKind::Register => crate::math::register::model_create(specification)?,
                ModelKind::OverlapRegister => {
                    crate::math::register::overlap_model_create(specification)?
                }
                ModelKind::Machine => crate::math::machine::model_create(specification)?,
                ModelKind::SixState => super::six_state::model_create(specification)?,
                ModelKind::LazyMigration => super::lazy_migration::model_create(specification)?,
                ModelKind::Temporal => unreachable!(),
            };
            (config, bits, Payload::pack(&value, bits)?)
        }
    };
    Ok(ModelState {
        kind,
        config,
        bits,
        payload,
        version: 0,
    })
}

/// Advance a model by `events` in order (`model_store._apply`).
///
/// The whole batch is atomic: on any error `state` is unchanged. The family
/// kernel parses the catalogue once and loops without recursion, so stack use
/// is independent of the batch length.
pub fn advance_model_state(state: &mut ModelState, events: &[Value]) -> StoreResult<()> {
    if events.is_empty() || events.len() > MAX_EVENTS {
        return Err(invalid(format!(
            "events must be a list of 1 to {MAX_EVENTS} events"
        )));
    }
    if state.version > MAX_VERSION - events.len() as u64 {
        return Err(invalid(format!(
            "expected_version must be an integer in [0, {}]",
            MAX_VERSION - events.len() as u64
        )));
    }
    let (payload, bits) = match state.kind {
        ModelKind::Temporal => {
            let mut vector = state.temporal_state()?;
            crate::math::temporal::model_advance(&state.config, &mut vector, events)?;
            let payload = temporal_payload(&vector);
            let bits = 8 * payload.as_bytes().len() as u32;
            (payload, bits)
        }
        kind => {
            let mut value = state.payload.value();
            let (config, bits, version) = (&state.config, state.bits, state.version);
            match kind {
                ModelKind::Register => {
                    crate::math::register::model_advance(config, bits, &mut value, events, version)?
                }
                ModelKind::OverlapRegister => crate::math::register::overlap_model_advance(
                    config, bits, &mut value, events, version,
                )?,
                ModelKind::Machine => {
                    crate::math::machine::model_advance(config, bits, &mut value, events, version)?
                }
                ModelKind::SixState => {
                    super::six_state::model_advance(config, bits, &mut value, events, version)?
                }
                ModelKind::LazyMigration => {
                    super::lazy_migration::model_advance(config, bits, &mut value, events, version)?
                }
                ModelKind::Temporal => unreachable!(),
            }
            (Payload::pack(&value, bits)?, bits)
        }
    };
    state.payload = payload;
    state.bits = bits;
    state.version += events.len() as u64;
    Ok(())
}

/// `model_store.read` value logic: inspection plus an optional `answer`.
pub fn read_model_state(state: &ModelState, query: Option<&Value>) -> StoreResult<Value> {
    let mut result = state.inspect();
    let answer = match state.kind {
        ModelKind::Temporal => {
            if query.is_some() {
                return Err(invalid("omit query to read the current temporal output"));
            }
            crate::math::temporal::model_output(&state.temporal_state()?)
        }
        kind => {
            let Some(query) = query else {
                return Ok(result);
            };
            let value = state.payload.value();
            let (config, bits, version) = (&state.config, state.bits, state.version);
            match kind {
                ModelKind::Register => {
                    crate::math::register::model_read(config, bits, &value, version, query)?
                }
                ModelKind::OverlapRegister => {
                    crate::math::register::overlap_model_read(config, bits, &value, version, query)?
                }
                ModelKind::Machine => {
                    crate::math::machine::model_read(config, bits, &value, version, query)?
                }
                ModelKind::SixState => {
                    super::six_state::model_read(config, bits, &value, version, query)?
                }
                ModelKind::LazyMigration => {
                    super::lazy_migration::model_read(config, bits, &value, version, query)?
                }
                ModelKind::Temporal => unreachable!(),
            }
        }
    };
    result["answer"] = answer;
    Ok(result)
}
