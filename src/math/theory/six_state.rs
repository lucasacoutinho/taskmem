//! Port of `taskmem/six_state.py`: the exact D=2 clockless six-state binary memory.
//!
//! Histories are ordered oldest first. Elapsed time only rejects queries
//! before startup; it is not stored and does not select the readout.

use num_bigint::{BigInt, BigUint};
use num_traits::{Signed, ToPrimitive, Zero};
use serde_json::{Map, Value, json};

use super::num::{self, Q, invalid, need, q, qj};
use crate::domain::StoreResult;

/// A readout interval `((low numerator, low denominator), (high numerator, high denominator))`.
type Hull = ((i64, i64), (i64, i64));

/// Readout hulls indexed `[age][state]`.
const HULLS: [[Hull; 6]; 3] = [
    [
        ((0, 1), (1, 5)),
        ((3, 4), (4, 5)),
        ((15, 16), (19, 20)),
        ((1, 5), (1, 4)),
        ((4, 5), (1, 1)),
        ((1, 20), (1, 16)),
    ],
    [
        ((0, 1), (4, 5)),
        ((0, 1), (1, 5)),
        ((3, 4), (4, 5)),
        ((4, 5), (1, 1)),
        ((1, 5), (1, 1)),
        ((1, 5), (1, 4)),
    ],
    [
        ((0, 1), (4, 5)),
        ((0, 1), (4, 5)),
        ((0, 1), (1, 5)),
        ((1, 5), (1, 1)),
        ((1, 5), (1, 1)),
        ((4, 5), (1, 1)),
    ],
];

fn state_of(value: &Value) -> StoreResult<i64> {
    num::integer(value, "state", 0, 5)
}

fn transition(state: i64, symbol: &Value) -> StoreResult<i64> {
    let symbol = num::integer(symbol, "symbol", 0, 1)?;
    let next = taskmem_scalar::six_state_step(state as u8, symbol as u8);
    debug_assert_ne!(next, taskmem_scalar::SIX_STATE_INVALID);
    Ok(i64::from(next))
}

fn encode(history: &Value) -> StoreResult<i64> {
    let mut state = 0;
    for symbol in num::array(history, "history", 4096, 0)? {
        state = transition(state, symbol)?;
    }
    Ok(state)
}

fn read(state: &Value, age: &Value, elapsed: &Value) -> StoreResult<Q> {
    let state = state_of(state)?;
    let age = num::integer(age, "age", 0, 2)?;
    let elapsed = match num::py_int(elapsed) {
        Some(e) if !e.is_negative() => e,
        _ => return Err(invalid("elapsed must be a nonnegative integer")),
    };
    if BigInt::from(age) > elapsed {
        return Err(invalid("age must not exceed elapsed time"));
    }
    let ((ln, ld), (hn, hd)) = HULLS[age as usize][state as usize];
    Ok((q(ln, ld) + q(hn, hd)) / q(2, 1))
}

pub(crate) fn run(operation: &str, args: &Value) -> StoreResult<Value> {
    match operation {
        "start" => Ok(json!({"state": 0})),
        "step" => {
            let (state, symbol) = (need(args, "state")?, need(args, "symbol")?);
            Ok(json!({"state": transition(state_of(state)?, symbol)?}))
        }
        "encode" => Ok(json!({"state": encode(need(args, "history")?)?})),
        "read" => {
            let (state, age, elapsed) = (
                need(args, "state")?,
                need(args, "age")?,
                need(args, "elapsed")?,
            );
            Ok(json!({"value": qj(&read(state, age, elapsed)?)}))
        }
        _ => Err(invalid(format!(
            "unknown six_state operation {}",
            num::py_repr_str(operation)
        ))),
    }
}

// ---------------------------------------------------------------------------
// Finite-model hooks.

const STATE_BITS: u32 = 3;

fn rewrite(operation: &str, mut error: crate::domain::StoreError) -> crate::domain::StoreError {
    if let Some(key) = error.message.strip_prefix(num::MISSING_FIELD) {
        error.message = format!("six_state.{operation} needs field {key}");
    }
    error
}

fn check_config(config: &Value) -> StoreResult<()> {
    if config.as_object().is_some_and(Map::is_empty) {
        Ok(())
    } else {
        Err(invalid(
            "six_state model configuration must be an empty object",
        ))
    }
}

fn unpack(bits: u32, value: &BigUint) -> StoreResult<i64> {
    if bits != STATE_BITS {
        return Err(invalid("six_state model payload width must be 3 bits"));
    }
    match value.to_i64() {
        Some(state) if (0..=5).contains(&state) => Ok(state),
        _ => Err(invalid(
            "model state is outside its configured payload width",
        )),
    }
}

/// `(config, payload bits, initial packed state)` for a new six-state model.
///
/// Packed encoding: the payload is the automaton state `0..=5` as an unsigned
/// integer in a fixed `STATE_BITS = 3`-bit payload; values 6 and 7 are invalid.
/// The configuration is the empty object, because `start` takes no arguments.
/// The history length is not stored: `read` takes `elapsed` from the model
/// version, which counts the events applied since creation (the register
/// precedent), so the round trip is over `(value, version)`.
///
/// `model_read` takes `query` as a JSON object of the remaining `read`
/// arguments (`age`); JSON null means no arguments. The model supplies `state`
/// and `elapsed`, and a query that names either is rejected.
pub(crate) fn model_create(spec: &Value) -> StoreResult<(Value, u32, BigUint)> {
    if !spec.is_object() {
        return Err(invalid("specification must be a JSON object"));
    }
    Ok((Value::Object(Map::new()), STATE_BITS, BigUint::zero()))
}

/// Apply `step` once per event (each event is a `symbol`). On error the packed
/// value is left unchanged.
pub(crate) fn model_advance(
    config: &Value,
    bits: u32,
    value: &mut BigUint,
    events: &[Value],
    _version: u64,
) -> StoreResult<()> {
    check_config(config)?;
    let mut state = unpack(bits, value)?;
    for symbol in events {
        state = transition(state, symbol)?;
    }
    *value = BigUint::from(state as u64);
    Ok(())
}

/// `read` on the unpacked state with `elapsed` equal to the model version.
pub(crate) fn model_read(
    config: &Value,
    bits: u32,
    value: &BigUint,
    version: u64,
    query: &Value,
) -> StoreResult<Value> {
    check_config(config)?;
    let state = unpack(bits, value)?;
    let mut args = match query {
        Value::Null => Map::new(),
        Value::Object(map) => map.clone(),
        _ => return Err(invalid("query must be a JSON object of read arguments")),
    };
    if args.contains_key("state") || args.contains_key("elapsed") {
        return Err(invalid(
            "the model supplies state and elapsed; query may only name age",
        ));
    }
    args.insert("state".into(), json!(state));
    args.insert("elapsed".into(), json!(version));
    run("read", &Value::Object(args)).map_err(|e| rewrite("read", e))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn advance_matches_step_fold() {
        let (config, bits, mut value) = model_create(&json!({})).unwrap();
        let events: Vec<Value> = [1, 1, 0, 1, 0, 0, 1].iter().map(|b| json!(b)).collect();
        let mut state = run("start", &json!({})).unwrap()["state"].clone();
        for e in &events {
            state = run("step", &json!({"state": state, "symbol": e})).unwrap()["state"].clone();
        }
        model_advance(&config, bits, &mut value, &events, 0).unwrap();
        assert_eq!(json!(value.to_u64().unwrap()), state);
        for age in 0..3 {
            let got = model_read(&config, bits, &value, 7, &json!({"age": age})).unwrap();
            let want = run("read", &json!({"state": state, "age": age, "elapsed": 7})).unwrap();
            assert_eq!(got, want);
        }
    }

    #[test]
    fn errors_abort_and_round_trip() {
        let (config, bits, _) = model_create(&json!({"ignored": 1})).unwrap();
        for state in 0..6u32 {
            let value = BigUint::from(state);
            let mut copy = value.clone();
            model_advance(&config, bits, &mut copy, &[], 0).unwrap();
            assert_eq!(copy, value);
            let mut bad = value.clone();
            let err = model_advance(&config, bits, &mut bad, &[json!(1), json!(2), json!(0)], 0)
                .unwrap_err();
            assert_eq!(err.message, "symbol must be an integer in [0, 1]");
            assert_eq!(bad, value);
        }
        let mut six = BigUint::from(6u32);
        assert!(model_advance(&config, bits, &mut six, &[json!(0)], 0).is_err());
        assert!(model_advance(&config, 4, &mut BigUint::zero(), &[json!(0)], 0).is_err());
        assert!(model_create(&json!(null)).is_err());
        let zero = BigUint::zero();
        let err = model_read(&config, bits, &zero, 0, &Value::Null).unwrap_err();
        assert_eq!(err.message, "six_state.read needs field 'age'");
        let err = model_read(&config, bits, &zero, 0, &json!({"age": 1})).unwrap_err();
        assert_eq!(err.message, "age must not exceed elapsed time");
        assert!(model_read(&config, bits, &zero, 5, &json!({"age": 0, "elapsed": 9})).is_err());
        assert!(model_read(&config, bits, &zero, 5, &json!(1)).is_err());
    }

    #[test]
    fn encode_accepts_at_most_4096_symbols() {
        assert_eq!(
            run("encode", &json!({"history": vec![1; 4096]})).unwrap(),
            json!({"state": 4})
        );
        let err = run("encode", &json!({"history": vec![0; 4097]})).unwrap_err();
        assert_eq!(
            err.message,
            "history must be an array with 0 to 4096 entries"
        );
    }
}
