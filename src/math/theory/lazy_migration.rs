//! Port of `taskmem/lazy_migration.py`: pure lazy suffix widening with exact
//! rational midpoint readouts.
//!
//! Slots are newest first. JSON null denotes a bit discarded before widening,
//! not a zero; startup slots are zero because the recurrence's public initial
//! value is zero. The caller owns persistence and supplies the returned state
//! unchanged.

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, Zero};
use serde_json::{Map, Value, json};

use super::num::{self, Q, ij, invalid};
use crate::domain::StoreResult;

const MAX_WIDTH: i64 = 4096;
const MAX_NUMBER_BITS: u64 = 12000;
const MAX_ELAPSED: i64 = 1_000_000_000_000;

const NULL: Value = Value::Null;

fn arg<'a>(map: &'a Map<String, Value>, key: &str) -> &'a Value {
    map.get(key).unwrap_or(&NULL)
}

fn width_of(value: &Value, name: &str) -> StoreResult<i64> {
    num::integer(value, name, 0, MAX_WIDTH)
}

fn rho_of(value: &Value, from_state: bool) -> StoreResult<Q> {
    // A decimal input can expand to a numerator and denominator of its original length.
    let rho = num::rational_limits(value, "rho", if from_state { 514 } else { 256 }, 2048)?;
    if !(rho.is_positive() && rho < Q::one()) {
        return Err(invalid("rho must be strictly between 0 and 1"));
    }
    Ok(rho)
}

fn size(value: &Q) -> u64 {
    num::bit_length(value.numer()).max(num::bit_length(value.denom()))
}

fn budget(rho: &Q, width: i64) -> StoreResult<()> {
    if (2 * width as u64 + 2) * size(rho) > MAX_NUMBER_BITS {
        return Err(invalid("width and rho exceed rational resource limit"));
    }
    Ok(())
}

fn fraction(value: &Q) -> Value {
    json!({"numerator": ij(value.numer()), "denominator": ij(value.denom())})
}

fn power(base: &Q, exponent: i64) -> Q {
    let e = exponent as usize;
    // A reduced fraction stays reduced under integer powers.
    Q::new_raw(
        num_traits::pow(base.numer().clone(), e),
        num_traits::pow(base.denom().clone(), e),
    )
}

fn excess_bound(rho: &Q, known: i64, width: i64, age: i64) -> Q {
    (power(rho, 2 * (known - age).max(0)) - power(rho, 2 * (width - age).max(0)))
        / Q::from_integer(BigInt::from(4))
}

/// A validated lazy register state.
struct State {
    rho: Q,
    width: i64,
    elapsed: i64,
    slots: Vec<Option<u8>>,
}

impl State {
    fn unknown(&self) -> i64 {
        self.slots.iter().filter(|s| s.is_none()).count() as i64
    }
}

/// `_state`: the state object and its parsed fields.
fn parse_state(value: &Value) -> StoreResult<(&Map<String, Value>, State)> {
    let Some(map) = value.as_object() else {
        return Err(invalid("invalid lazy register state"));
    };
    if num::py_int(arg(map, "version")).is_none_or(|v| v != BigInt::one()) {
        return Err(invalid("invalid lazy register state"));
    }
    let width = width_of(arg(map, "width"), "width")?;
    let elapsed = num::integer(arg(map, "elapsed"), "elapsed", 0, MAX_ELAPSED)?;
    let rho = rho_of(arg(map, "rho"), true)?;
    budget(&rho, width)?;
    let slots = match map.get("slots") {
        Some(Value::Array(slots)) if slots.len() as i64 == width => slots,
        _ => return Err(invalid("slots must match width")),
    };
    let mut parsed = Vec::with_capacity(slots.len());
    let mut unknown = false;
    for (index, bit) in slots.iter().enumerate() {
        if bit.is_null() {
            unknown = true;
            parsed.push(None);
            continue;
        }
        let bit = match num::py_int(bit) {
            Some(b) if !unknown && (b.is_zero() || b.is_one()) => u8::from(b.is_one()),
            _ => {
                return Err(invalid(
                    "slots must be known bits followed by unknown slots",
                ));
            }
        };
        if index as i64 >= elapsed && bit != 0 {
            return Err(invalid("known startup padding must be zero"));
        }
        parsed.push(Some(bit));
    }
    Ok((
        map,
        State {
            rho,
            width,
            elapsed,
            slots: parsed,
        },
    ))
}

fn slots_json(slots: &[Option<u8>]) -> Value {
    Value::Array(
        slots
            .iter()
            .map(|s| s.map_or(Value::Null, |b| json!(b)))
            .collect(),
    )
}

/// `{**state, ...}` with the validated fields re-emitted canonically.
fn updated(original: &Map<String, Value>, state: &State) -> Value {
    let mut map = original.clone();
    map.insert("version".into(), json!(1));
    map.insert("width".into(), json!(state.width));
    map.insert("elapsed".into(), json!(state.elapsed));
    map.insert("slots".into(), slots_json(&state.slots));
    json!({"state": map})
}

fn age_of(value: &Value) -> StoreResult<i64> {
    num::integer(value, "age", 0, MAX_ELAPSED)
}

fn step(state: &mut State, event: &Value) -> StoreResult<()> {
    let bit = match num::py_int(event) {
        Some(b) if b.is_zero() || b.is_one() => u8::from(b.is_one()),
        _ => return Err(invalid("event must be 0 or 1")),
    };
    if state.elapsed == MAX_ELAPSED {
        return Err(invalid("elapsed time exceeds limit"));
    }
    state.elapsed += 1;
    if state.width > 0 {
        state.slots.pop();
        state.slots.insert(0, Some(bit));
    }
    Ok(())
}

fn query(state: &State, age: &Value) -> StoreResult<Value> {
    let age = age_of(age)?;
    if age > state.elapsed {
        return Err(invalid("age exceeds elapsed time"));
    }
    let known: Vec<u8> = state
        .slots
        .iter()
        .skip(age as usize)
        .map_while(|s| *s)
        .collect();
    // With rho = p/r, after i steps lo = L/r^i and hi = H/r^i where
    // L' = p L + (r - p) bit r^i (and likewise H), matching the Fraction recurrence.
    let (p, r) = (state.rho.numer(), state.rho.denom());
    let gap = r - p;
    let (mut lo, mut hi, mut scale) = (BigInt::zero(), BigInt::one(), BigInt::one());
    for &bit in known.iter().rev() {
        lo *= p;
        hi *= p;
        if bit == 1 {
            let add = &gap * &scale;
            lo += &add;
            hi += &add;
        }
        scale *= r;
    }
    let lower = Q::new(lo.clone(), scale.clone());
    let upper = Q::new(hi.clone(), scale.clone());
    let twice = &scale * 2u32;
    let midpoint = Q::new(&lo + &hi, twice.clone());
    let error = Q::new(&hi - &lo, twice);
    let bound = excess_bound(&state.rho, state.width - state.unknown(), state.width, age);
    Ok(json!({
        "age": age, "known_bits": known.len(), "lower": fraction(&lower), "upper": fraction(&upper),
        "midpoint": fraction(&midpoint), "excess_squared_error_bound": fraction(&bound),
        "error_bound": fraction(&error), "exact_arithmetic": true,
    }))
}

fn bound(args: &Map<String, Value>) -> StoreResult<Value> {
    let (rho, old, new, lag, basis);
    if let Some(state) = args.get("state") {
        if ["rho", "old_width", "new_width"]
            .iter()
            .any(|k| args.contains_key(*k))
        {
            return Err(invalid("a state supplies its own width and decay"));
        }
        let (_, parsed) = parse_state(state)?;
        old = parsed.width - parsed.unknown();
        new = parsed.width;
        rho = parsed.rho;
        lag = num::integer(args.get("lag").unwrap_or(&json!(0)), "lag", 0, MAX_ELAPSED)?;
        basis = "known suffix in supplied state";
    } else {
        rho = rho_of(arg(args, "rho"), false)?;
        old = width_of(arg(args, "old_width"), "old_width")?;
        new = width_of(arg(args, "new_width"), "new_width")?;
        if old >= new {
            return Err(invalid("new_width must exceed old_width"));
        }
        budget(&rho, new)?;
        lag = num::integer(arg(args, "lag"), "lag", 0, MAX_ELAPSED)?;
        basis = "hypothetical migration with old_width fully known bits";
    }
    let age = age_of(arg(args, "age"))?;
    let known = (old + lag).min(new);
    let excess = excess_bound(&rho, known, new, age);
    Ok(json!({
        "basis": basis, "known_width": known, "excess_squared_error_bound": fraction(&excess),
        "cumulative_bound": fraction(&Q::new(BigInt::from(new - old), BigInt::from(4))),
    }))
}

pub(crate) fn run(operation: &str, args: &Value) -> StoreResult<Value> {
    let Some(args) = args.as_object() else {
        return Err(invalid("args must be an object"));
    };
    match operation {
        "start" => {
            let width = width_of(arg(args, "width"), "width")?;
            let rho = rho_of(arg(args, "rho"), false)?;
            budget(&rho, width)?;
            Ok(
                json!({"state": {"version": 1, "rho": num::frac_str(&rho), "width": width,
                                "elapsed": 0, "slots": vec![0; width as usize]}}),
            )
        }
        "bound" => bound(args),
        "step" | "widen" | "query" => {
            let (original, mut state) = parse_state(arg(args, "state"))?;
            match operation {
                "widen" => {
                    let new = width_of(arg(args, "width"), "width")?;
                    if new <= state.width {
                        return Err(invalid("new width must exceed current width"));
                    }
                    budget(&state.rho, new)?;
                    state.slots.resize(new as usize, None);
                    state.width = new;
                    Ok(updated(original, &state))
                }
                "step" => {
                    step(&mut state, arg(args, "event"))?;
                    Ok(updated(original, &state))
                }
                _ => query(&state, arg(args, "age")),
            }
        }
        _ => Err(invalid(
            "operation must be start, step, widen, query, or bound",
        )),
    }
}

// ---------------------------------------------------------------------------
// Finite-model hooks.

/// Parsed model configuration.
struct Config {
    rho: Q,
    width: i64,
}

fn parse_config(config: &Value, bits: u32) -> StoreResult<Config> {
    let Some(map) = config.as_object() else {
        return Err(invalid(
            "lazy_migration model configuration must be an object",
        ));
    };
    if num::py_int(arg(map, "version")).is_none_or(|v| v != BigInt::one()) {
        return Err(invalid("invalid lazy register state"));
    }
    let width = width_of(arg(map, "width"), "width")?;
    let rho = rho_of(arg(map, "rho"), true)?;
    budget(&rho, width)?;
    if u64::from(bits) != width as u64 {
        return Err(invalid(
            "lazy_migration model payload width must equal its register width",
        ));
    }
    Ok(Config { rho, width })
}

fn unpack(config: &Config, value: &BigUint, version: u64) -> StoreResult<State> {
    if value.bits() > config.width as u64 {
        return Err(invalid(
            "model state is outside its configured payload width",
        ));
    }
    if version > MAX_ELAPSED as u64 {
        return Err(invalid(format!(
            "elapsed must be an integer in [0, {MAX_ELAPSED}]"
        )));
    }
    if value.bits() > version {
        return Err(invalid("known startup padding must be zero"));
    }
    let slots = (0..config.width as u64)
        .map(|i| Some(u8::from(value.bit(i))))
        .collect();
    Ok(State {
        rho: config.rho.clone(),
        width: config.width,
        elapsed: version as i64,
        slots,
    })
}

/// `(config, payload bits, initial packed state)` for a new lazy register model.
///
/// Configuration: `{"version": 1, "rho": RHO, "width": W}`, where `RHO` is the
/// reduced fraction as a string. It is the `start` state without its mutable
/// `elapsed` and `slots`.
///
/// Packed encoding: payload width `bits = W`. Slot `i` (newest first) is bit
/// `i` of the value, so `step` maps `value` to `((value << 1) | event) mod 2^W`.
/// A model only starts and steps, so its slots are never unknown. `elapsed` is
/// not stored: it equals the model version, the number of events applied since
/// creation (the register precedent), and the round trip is over
/// `(value, version)`. Unpacking rejects a value wider than `W` bits, a
/// version above 10^12, and a set bit at a position at or beyond the version
/// (startup padding must be zero).
///
/// `model_read` takes `query` as a JSON object of the remaining `query`
/// arguments (`age`); JSON null means no arguments. The model supplies `state`,
/// and a query that names it is rejected.
pub(crate) fn model_create(spec: &Value) -> StoreResult<(Value, u32, BigUint)> {
    let Some(spec) = spec.as_object() else {
        return Err(invalid("specification must be a JSON object"));
    };
    let width = width_of(arg(spec, "width"), "width")?;
    let rho = rho_of(arg(spec, "rho"), false)?;
    budget(&rho, width)?;
    let config = json!({"version": 1, "rho": num::frac_str(&rho), "width": width});
    Ok((config, width as u32, BigUint::zero()))
}

/// Apply `step` once per event. `version` is the model version before the
/// batch and equals the elapsed time. On error the packed value is unchanged.
pub(crate) fn model_advance(
    config: &Value,
    bits: u32,
    value: &mut BigUint,
    events: &[Value],
    version: u64,
) -> StoreResult<()> {
    let config = parse_config(config, bits)?;
    let state = unpack(&config, value, version)?;
    let width = config.width as u64;
    let count = events.len() as u64;
    let mut next = if count >= width {
        BigUint::zero()
    } else {
        (&*value << count) & ((BigUint::one() << width) - 1u32)
    };
    for (j, event) in events.iter().enumerate() {
        let bit = match num::py_int(event) {
            Some(b) if b.is_zero() || b.is_one() => b.is_one(),
            _ => return Err(invalid("event must be 0 or 1")),
        };
        if state.elapsed + j as i64 == MAX_ELAPSED {
            return Err(invalid("elapsed time exceeds limit"));
        }
        let position = count - 1 - j as u64;
        if bit && position < width {
            next.set_bit(position, true);
        }
    }
    *value = next;
    Ok(())
}

/// `query` on the unpacked state, with `elapsed` equal to the model version.
pub(crate) fn model_read(
    config: &Value,
    bits: u32,
    value: &BigUint,
    version: u64,
    query_args: &Value,
) -> StoreResult<Value> {
    let config = parse_config(config, bits)?;
    let state = unpack(&config, value, version)?;
    let age = match query_args {
        Value::Null => &NULL,
        Value::Object(map) if map.contains_key("state") => {
            return Err(invalid("the model supplies state; query may only name age"));
        }
        Value::Object(map) => arg(map, "age"),
        _ => return Err(invalid("query must be a JSON object of query arguments")),
    };
    query(&state, age)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fold(spec: &Value, events: &[Value]) -> StoreResult<Value> {
        let mut state = run("start", spec)?["state"].clone();
        for e in events {
            state = run("step", &json!({"state": state, "event": e}))?["state"].clone();
        }
        Ok(state)
    }

    fn pack(state: &Value) -> BigUint {
        let mut value = BigUint::zero();
        for (i, bit) in state["slots"].as_array().unwrap().iter().enumerate() {
            if bit == &json!(1) {
                value.set_bit(i as u64, true);
            }
        }
        value
    }

    #[test]
    fn advance_and_read_match_run() {
        for (width, rho) in [
            (0, "1/2"),
            (1, "1/3"),
            (5, "1/2"),
            (70, "3/4"),
            (200, "1/2"),
        ] {
            let spec = json!({"width": width, "rho": rho});
            let (config, bits, initial) = model_create(&spec).unwrap();
            assert_eq!(bits, width);
            let events: Vec<Value> = (0..150).map(|i| json!(((i * 7) % 5 % 2) as u8)).collect();
            for split in [0usize, 1, 3, 64, 149, 150] {
                let mut value = initial.clone();
                model_advance(&config, bits, &mut value, &events[..split], 0).unwrap();
                model_advance(&config, bits, &mut value, &events[split..], split as u64).unwrap();
                let state = fold(&spec, &events).unwrap();
                assert_eq!(value, pack(&state), "width {width} split {split}");
                for age in [0u64, 1, 4, 69, 150, 151] {
                    let got = model_read(&config, bits, &value, 150, &json!({"age": age}));
                    let want = run("query", &json!({"state": state, "age": age}));
                    match (got, want) {
                        (Ok(a), Ok(b)) => assert_eq!(a, b),
                        (Err(a), Err(b)) => assert_eq!(a.message, b.message),
                        (a, b) => panic!("{a:?} vs {b:?}"),
                    }
                }
            }
            // Round trip at every intermediate version.
            let mut value = initial.clone();
            let mut state = run("start", &spec).unwrap()["state"].clone();
            for (i, e) in events.iter().take(20).enumerate() {
                model_advance(&config, bits, &mut value, std::slice::from_ref(e), i as u64)
                    .unwrap();
                state = run("step", &json!({"state": state, "event": e})).unwrap()["state"].clone();
                let unpacked =
                    unpack(&parse_config(&config, bits).unwrap(), &value, i as u64 + 1).unwrap();
                assert_eq!(slots_json(&unpacked.slots), state["slots"]);
                assert_eq!(pack(&state), value);
            }
        }
    }

    #[test]
    fn errors_abort_batch() {
        let (config, bits, initial) = model_create(&json!({"width": 3, "rho": "1/2"})).unwrap();
        let mut value = initial.clone();
        model_advance(&config, bits, &mut value, &[json!(1), json!(1)], 0).unwrap();
        let before = value.clone();
        let err = model_advance(
            &config,
            bits,
            &mut value,
            &[json!(0), json!(true), json!(1)],
            2,
        )
        .unwrap_err();
        assert_eq!(err.message, "event must be 0 or 1");
        assert_eq!(value, before);
        let err = model_advance(
            &config,
            bits,
            &mut value,
            &[json!(0), json!(1)],
            MAX_ELAPSED as u64 - 1,
        )
        .unwrap_err();
        assert_eq!(err.message, "elapsed time exceeds limit");
        assert_eq!(value, before);
        // Startup padding, width and version checks.
        assert!(model_advance(&config, bits, &mut value.clone(), &[json!(0)], 1).is_err());
        assert!(model_advance(&config, 4, &mut value.clone(), &[json!(0)], 2).is_err());
        assert!(model_read(&config, bits, &BigUint::from(8u32), 9, &Value::Null).is_err());
        assert!(
            model_read(
                &config,
                bits,
                &value,
                MAX_ELAPSED as u64 + 1,
                &json!({"age": 0})
            )
            .is_err()
        );
        let err = model_read(&config, bits, &value, 2, &Value::Null).unwrap_err();
        assert_eq!(err.message, "age must be an integer in [0, 1000000000000]");
        assert!(model_read(&config, bits, &value, 2, &json!({"age": 0, "state": {}})).is_err());
        assert!(model_create(&json!({"width": 3000, "rho": "1/2"})).is_err());
        assert_eq!(
            model_create(&json!({"width": 2, "rho": "0.50"})).unwrap().0["rho"],
            json!("1/2")
        );
        let (c0, b0, mut v0) = model_create(&json!({"width": 0, "rho": "1/2"})).unwrap();
        model_advance(&c0, b0, &mut v0, &[json!(1)], 0).unwrap();
        assert!(v0.is_zero());
        let read = model_read(&c0, b0, &v0, 1, &json!({"age": 1})).unwrap();
        assert_eq!(read, run("query", &json!({"state": fold(&json!({"width": 0, "rho": "1/2"}), &[json!(1)]).unwrap(), "age": 1})).unwrap());
    }
}
