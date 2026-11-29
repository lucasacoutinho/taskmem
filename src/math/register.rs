//! Register theory family: bounded binary retrospective registers, separated-similarity
//! word registers, the clockless overlap register, indexed recall and resolution bounds.
//!
//! Port of `taskmem/registers.py` (entry point `evaluate`), `taskmem/overlap.py` and the
//! arithmetic that `taskmem/bounded_engine.py` delegates to its optional Lean kernel. The
//! kernel is never invoked: every operation computes in-process and reports backend
//! `"rust"`. The kernel wrappers' own argument checks (widths and offsets at most 4096 bits,
//! bit positions below 4096, word capacities and midpoint work within 12000 bits) are implied
//! by the register checks for every input that reaches them, so they need no separate port.
//!
//! The `model_*` and `overlap_model_*` functions are the finite-model hooks used by the model
//! runtime (`taskmem/model_store.py` create/_apply/read for family `register`).

use num_bigint::{BigInt, BigUint};
use num_traits::{FromPrimitive, One, Signed, ToPrimitive, Zero};
use serde_json::{Map, Value, json};

use crate::domain::StoreResult;
use crate::math::theory::num::{
    Q, bit_length, ceil, fj, floordiv, frac_str, ij, invalid, py_float, py_int, py_repr_str, pymod,
    q, q_int, rational_limits, shorter_word_count, uj,
};

const BACKEND: &str = "rust";
const MAX_BITS: u32 = 4_096;
const MAX_NUMBER_BITS: u64 = 12_000;
const MAX_PARAMETER_BITS: u64 = 2_048;

pub(crate) fn run(operation: &str, args: &Value) -> StoreResult<Value> {
    if !args.is_object() {
        return Err(invalid("args must be an object"));
    }
    match operation {
        "overlap_start" => return overlap::start(args),
        "overlap_step" => return overlap::step(args),
        "overlap_query" => return overlap::query(args),
        "indexed" => return indexed(args),
        "resolution" => return resolution(args),
        _ => {}
    }
    let spec = if matches!(operation, "step" | "query") {
        get(args, "state")
    } else {
        Some(args)
    };
    if let Some(spec) = spec
        && matches!(operation, "plan" | "start" | "step" | "query")
        && spec.is_object()
        && get(spec, "family").and_then(Value::as_str) == Some("similarities")
    {
        return similar::operate(operation, args, spec);
    }
    match operation {
        "plan" => {
            let config = Config::parse(args)?;
            config.plan()?.1.json(config.family)
        }
        "start" => start(args),
        "step" => step(args),
        "query" => query(args),
        _ => Err(invalid(
            "op must be plan, start, step, query, indexed, or resolution",
        )),
    }
}

// ---------------------------------------------------------------------------
// Finite-model hooks.

/// `registers.run("start", spec)["state"]` without its payload: the fixed catalogue, the
/// payload width in bits (`config["width"]`) and the initial payload (zero).
pub(crate) fn model_create(spec: &Value) -> StoreResult<(Value, u32, BigUint)> {
    if !spec.is_object() {
        return Err(invalid("specification must be a JSON object"));
    }
    let started = run("start", spec)?;
    let Some(Value::Object(mut config)) = started.get("state").cloned() else {
        return Err(invalid("invalid register state"));
    };
    config.remove("payload");
    let bits = config
        .get("width")
        .and_then(py_int)
        .and_then(|width| width.to_u32())
        .ok_or_else(|| invalid("invalid register state"))?;
    Ok((Value::Object(config), bits, BigUint::zero()))
}

/// `registers.advance_stored(config, value, events, version)` on the pure-Python path,
/// followed by the model store's payload width check. The catalogue is read once; events
/// are applied in order and any invalid event fails the whole batch without touching
/// `value`.
pub(crate) fn model_advance(
    config: &Value,
    bits: u32,
    value: &mut BigUint,
    events: &[Value],
    version: u64,
) -> StoreResult<()> {
    let next = if get(config, "family").and_then(Value::as_str) == Some("similarities") {
        // Python re-validates the catalogue per event; an empty batch has no result there.
        if events.is_empty() {
            return Err(invalid(
                "a similarity register advance needs at least one event",
            ));
        }
        similar::Register::from_spec(config)?.advance(value, events, version)?
    } else {
        let (family, width, stride) = catalogue(config)?;
        let elapsed = BigInt::from(version);
        advance_binary(
            family,
            width,
            stride,
            value,
            events.iter().map(Some),
            Some(&elapsed),
        )?
    };
    *value = within_width(next, bits)?;
    Ok(())
}

/// `registers.evaluate("query", {"state": {**config, "payload": value}, "time": version,
/// "age": query})`. The payload width is not rechecked here, as in the model store.
pub(crate) fn model_read(
    config: &Value,
    _bits: u32,
    value: &BigUint,
    version: u64,
    query: &Value,
) -> StoreResult<Value> {
    let Value::Object(config) = config else {
        return Err(invalid("invalid register state"));
    };
    let mut state = config.clone();
    state.insert("payload".into(), ij(&BigInt::from(value.clone())));
    let mut args = Map::new();
    args.insert("state".into(), Value::Object(state));
    args.insert("time".into(), uj(version));
    args.insert("age".into(), query.clone());
    run("query", &Value::Object(args))
}

/// Finite model of the clockless overlap register (no Python model-store oracle exists).
///
/// The catalogue is `{"rho", "epsilon", "horizon", "width"}`: the normalized parameters of
/// `overlap_start` plus its `width_bits`. The payload packs the state as
/// `(grid << horizon) | suffix`, which is below `state_count = bins << horizon` and so fits
/// `width = (state_count - 1).bit_length()` bits. The initial payload is zero (grid 0,
/// empty suffix).
pub(crate) fn overlap_model_create(spec: &Value) -> StoreResult<(Value, u32, BigUint)> {
    if !spec.is_object() {
        return Err(invalid("specification must be a JSON object"));
    }
    let register =
        overlap::Overlap::parameters(get(spec, "rho"), get(spec, "epsilon"), get(spec, "horizon"))?;
    let width = register.width_bits();
    let mut config = register.parameters_json();
    config.insert("width".into(), uj(width));
    let bits = u32::try_from(width)
        .map_err(|_| invalid("overlap register width exceeds resource limit"))?;
    Ok((Value::Object(config), bits, BigUint::zero()))
}

/// Applies `overlap_step` for each event to the packed state. The register is clockless,
/// so `version` is not used.
pub(crate) fn overlap_model_advance(
    config: &Value,
    bits: u32,
    value: &mut BigUint,
    events: &[Value],
    _version: u64,
) -> StoreResult<()> {
    let register = overlap::Overlap::from_state(config)?;
    let next = register.advance(value, events)?;
    *value = within_width(next, bits)?;
    Ok(())
}

/// `overlap_query` on the unpacked state with elapsed `time = version` and `age = query`.
/// Like `overlap_query`, the answer carries no `backend` field.
pub(crate) fn overlap_model_read(
    config: &Value,
    _bits: u32,
    value: &BigUint,
    version: u64,
    query: &Value,
) -> StoreResult<Value> {
    let register = overlap::Overlap::from_state(config)?;
    let (grid, suffix) = register.unpack(value)?;
    let mut args = Map::new();
    args.insert("state".into(), register.state_json(&grid, &suffix));
    args.insert("time".into(), uj(version));
    args.insert("age".into(), query.clone());
    overlap::query(&Value::Object(args))
}

/// `model_store._payload`: the stored value must fit the configured width.
fn within_width(value: BigUint, bits: u32) -> StoreResult<BigUint> {
    if value.bits() > u64::from(bits) {
        return Err(invalid(
            "model state is outside its configured payload width",
        ));
    }
    Ok(value)
}

/// The catalogue fields `_advance_binary` reads, checked so that no input can panic.
fn catalogue(config: &Value) -> StoreResult<(Family, u32, u32)> {
    let bad = || invalid("invalid register state configuration");
    let family = get(config, "family")
        .and_then(Value::as_str)
        .and_then(Family::parse)
        .ok_or_else(bad)?;
    let width = get(config, "width")
        .and_then(py_int)
        .and_then(|w| w.to_u32())
        .filter(|w| *w <= MAX_BITS)
        .ok_or_else(bad)?;
    let stride = if family != Family::Full && width > 0 {
        get(config, "stride")
            .and_then(py_int)
            .and_then(|s| s.to_u32())
            .filter(|s| (1..=MAX_BITS).contains(s))
            .ok_or_else(bad)?
    } else {
        1
    };
    Ok((family, width, stride))
}

// ---------------------------------------------------------------------------
// Shared helpers.

fn get<'a>(value: &'a Value, key: &str) -> Option<&'a Value> {
    value.as_object()?.get(key)
}

fn has(value: &Value, key: &str) -> bool {
    value.as_object().is_some_and(|map| map.contains_key(key))
}

/// `_int(value, name, minimum)`: a JSON integer (bools excluded) of at least `minimum`.
fn int_at_least(value: Option<&Value>, name: &str, minimum: u32) -> StoreResult<BigInt> {
    match value.and_then(py_int) {
        Some(v) if v >= BigInt::from(minimum) => Ok(v),
        _ => Err(invalid(format!("{name} must be an integer >= {minimum}"))),
    }
}

/// Narrows an integer whose Python bound check (at most 4096) has already passed.
fn small(value: &BigInt) -> u32 {
    value.to_u32().unwrap_or(u32::MAX)
}

fn size(value: &Q) -> u64 {
    bit_length(value.numer()).max(bit_length(value.denom()))
}

/// `_rational(value, name)`
fn rational(value: Option<&Value>, name: &str) -> StoreResult<Q> {
    let result = rational_limits(value.unwrap_or(&Value::Null), name, 1250, 2048)?;
    if size(&result) > MAX_PARAMETER_BITS {
        return Err(invalid(format!("{name} exceeds rational resource limit")));
    }
    Ok(result)
}

/// `_fraction(value)`
fn fraction(value: &Q) -> StoreResult<Value> {
    if size(value) > MAX_NUMBER_BITS {
        return Err(invalid("result exceeds rational resource limit"));
    }
    Ok(json!({"numerator": ij(value.numer()), "denominator": ij(value.denom())}))
}

/// `base ** exponent` for a reduced fraction (powers of coprime parts stay coprime).
fn power(base: &Q, exponent: u32) -> Q {
    Q::new_raw(
        num_traits::pow(base.numer().clone(), exponent as usize),
        num_traits::pow(base.denom().clone(), exponent as usize),
    )
}

/// `_bounded_sum(values)`: the reduced running total is checked after every addition.
fn bounded_sum(values: impl IntoIterator<Item = Q>) -> StoreResult<Q> {
    let mut total = Q::zero();
    for value in values {
        total += value;
        if size(&total) > MAX_NUMBER_BITS {
            return Err(invalid("sum exceeds rational resource limit"));
        }
    }
    Ok(total)
}

/// `_least_power`: least n with `rho**n <= target`, bounded by the kernel resource limit.
fn least_power(rho: &Q, target: &Q) -> StoreResult<u32> {
    if *target >= Q::one() {
        return Ok(0);
    }
    let limit = (MAX_NUMBER_BITS / size(rho).max(1)).min(u64::from(MAX_BITS)) as u32;
    let (mut lo, mut hi) = (0u32, 1u32);
    while power(rho, hi) > *target {
        if hi == limit {
            return Err(invalid(
                "required precision exceeds register resource limit",
            ));
        }
        lo = hi;
        hi = (hi * 2).min(limit);
    }
    while lo + 1 < hi {
        let mid = (lo + hi) / 2;
        if power(rho, mid) <= *target {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    Ok(hi)
}

/// Re-renders echoed caller numbers as `json.dumps(json.loads(text))` would. Iterative, so
/// nesting depth cannot exhaust the stack.
fn normalize_numbers(value: &mut Value) -> StoreResult<()> {
    let mut stack = vec![value];
    while let Some(item) = stack.pop() {
        if let Value::Number(_) = item {
            let replacement = if let Some(integer) = py_int(item) {
                ij(&integer)
            } else if let Some(float) = py_float(item) {
                fj(float)?
            } else {
                continue;
            };
            *item = replacement;
            continue;
        }
        match item {
            Value::Array(items) => stack.extend(items.iter_mut()),
            Value::Object(map) => stack.extend(map.values_mut()),
            _ => {}
        }
    }
    Ok(())
}

/// A fixed-width bit register shifted in place; the newest bit is bit zero.
struct Shift {
    limbs: Vec<u64>,
    width: u32,
}

impl Shift {
    /// The low `width` bits of `value`.
    fn new(value: &BigUint, width: u32) -> Self {
        let count = width.div_ceil(64) as usize;
        let mut limbs = value.to_u64_digits();
        limbs.resize(count, 0);
        let mut shift = Self { limbs, width };
        shift.mask();
        shift
    }

    fn mask(&mut self) {
        let rem = self.width % 64;
        if rem != 0
            && let Some(last) = self.limbs.last_mut()
        {
            *last &= (1u64 << rem) - 1;
        }
    }

    /// Bit `width - 1`, the bit that the next push drops.
    fn top(&self) -> bool {
        if self.width == 0 {
            return false;
        }
        let index = self.width - 1;
        self.limbs
            .get((index / 64) as usize)
            .is_some_and(|limb| (limb >> (index % 64)) & 1 == 1)
    }

    /// `((value << 1) | bit) & ((1 << width) - 1)`
    fn push(&mut self, bit: bool) {
        let mut carry = u64::from(bit);
        for limb in &mut self.limbs {
            let next = *limb >> 63;
            *limb = (*limb << 1) | carry;
            carry = next;
        }
        self.mask();
    }

    fn value(&self) -> BigUint {
        let bytes: Vec<u8> = self
            .limbs
            .iter()
            .flat_map(|limb| limb.to_le_bytes())
            .collect();
        BigUint::from_bytes_le(&bytes)
    }
}

// ---------------------------------------------------------------------------
// Binary registers: full, stride and phase.

#[derive(Clone, Copy, PartialEq, Eq)]
enum Family {
    Full,
    Stride,
    Phase,
}

impl Family {
    fn parse(name: &str) -> Option<Self> {
        match name {
            "full" => Some(Self::Full),
            "stride" => Some(Self::Stride),
            "phase" => Some(Self::Phase),
            _ => None,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Full => "full",
            Self::Stride => "stride",
            Self::Phase => "phase",
        }
    }
}

/// `_config(args)`
struct Config {
    family: Family,
    rho: Q,
    epsilon: Q,
    horizon: BigInt,
    stride: BigInt,
}

enum Plan {
    /// `epsilon >= 1/2`: a zero-bit constant midpoint decoder.
    Constant,
    /// Full register with zero tolerance.
    Unbounded { proved: bool },
    Full {
        width: u32,
        tail: u32,
        error: Q,
        exact: bool,
    },
    Sampled {
        feasible: bool,
        width: u32,
        samples: u32,
        phase_bits: u32,
        error: Q,
        minimum: Option<u32>,
        public_minimum: Option<u32>,
    },
}

impl Config {
    fn parse(args: &Value) -> StoreResult<Self> {
        let family = get(args, "family")
            .and_then(Value::as_str)
            .and_then(Family::parse)
            .ok_or_else(|| invalid("family must be full, stride, or phase"))?;
        let rho = rational(get(args, "rho"), "rho")?;
        let epsilon = rational(get(args, "epsilon"), "epsilon")?;
        let horizon = int_at_least(get(args, "horizon"), "horizon", 0)?;
        if !(rho.is_positive() && rho < Q::one()) {
            return Err(invalid("rho must be strictly between 0 and 1"));
        }
        if epsilon.is_negative() {
            return Err(invalid("epsilon must be nonnegative"));
        }
        let stride = if family == Family::Full {
            BigInt::one()
        } else {
            int_at_least(get(args, "stride"), "stride", 1)?
        };
        if family != Family::Full && !(&horizon % &stride).is_zero() {
            return Err(invalid("horizon must be divisible by stride"));
        }
        Ok(Self {
            family,
            rho,
            epsilon,
            horizon,
            stride,
        })
    }

    /// `_plan(args)`, returning the narrowed horizon with the plan.
    fn plan(&self) -> StoreResult<(u32, Plan)> {
        if self.horizon > BigInt::from(MAX_BITS) {
            return Err(invalid("horizon exceeds register resource limit"));
        }
        let horizon = small(&self.horizon);
        let (rho, epsilon) = (&self.rho, &self.epsilon);
        let (one, two, half) = (Q::one(), q_int(2), q(1, 2));
        if *epsilon >= half {
            return Ok((horizon, Plan::Constant));
        }
        if self.family == Family::Full {
            if epsilon.is_zero() {
                return Ok((
                    horizon,
                    Plan::Unbounded {
                        proved: *rho <= half,
                    },
                ));
            }
            let tail = least_power(rho, &(&two * epsilon))?;
            let width = if tail == 0 { 0 } else { horizon + tail };
            if width > MAX_BITS {
                return Err(invalid("register width exceeds resource limit"));
            }
            let exact = *rho <= half && (horizon == 0 || &two * epsilon < &one - rho);
            let error = power(rho, tail) / &two;
            return Ok((
                horizon,
                Plan::Full {
                    width,
                    tail,
                    error,
                    exact,
                },
            ));
        }
        let samples = small(&(&self.horizon / &self.stride)) + 1;
        let phase_bits = if self.family == Family::Phase {
            bit_length(&(&self.stride - 1))
        } else {
            0
        };
        let width = u64::from(samples) + phase_bits;
        if width > u64::from(MAX_BITS) {
            return Err(invalid("register width exceeds resource limit"));
        }
        if self.stride > BigInt::from(MAX_BITS)
            || (&self.stride + 1) * BigInt::from(size(rho)) > BigInt::from(MAX_NUMBER_BITS)
        {
            return Err(invalid("stride exceeds rational resource limit"));
        }
        let (width, phase_bits, stride) = (width as u32, phase_bits as u32, small(&self.stride));
        let weight = (&one - rho) * power(rho, stride - 1);
        let error = (&one - &weight) / &two;
        let feasible = error <= *epsilon;
        let coarse_exact = *rho < half && &two * epsilon < &one - power(rho, stride) && feasible;
        let phase_exact = self.family == Family::Phase
            && stride == 2
            && samples >= 2
            && *rho < q(1, 3)
            && feasible
            && &two * epsilon < &one - &two * power(rho, 2);
        let minimum = if self.family == Family::Stride && coarse_exact {
            Some(samples)
        } else if phase_exact {
            Some(width)
        } else {
            None
        };
        let public_minimum = coarse_exact.then_some(samples);
        Ok((
            horizon,
            Plan::Sampled {
                feasible,
                width,
                samples,
                phase_bits,
                error,
                minimum,
                public_minimum,
            },
        ))
    }
}

fn resources(payload: u32, phase: u32, clock: bool) -> Value {
    json!({"payload_bits": payload, "phase_bits": phase, "public_clock_for_update_or_read": clock,
           "elapsed_time_for_query_validation": true})
}

impl Plan {
    fn constructible(&self) -> bool {
        match self {
            Self::Constant | Self::Full { .. } => true,
            Self::Unbounded { .. } => false,
            Self::Sampled { feasible, .. } => *feasible,
        }
    }

    fn width(&self) -> u32 {
        match self {
            Self::Constant | Self::Unbounded { .. } => 0,
            Self::Full { width, .. } | Self::Sampled { width, .. } => *width,
        }
    }

    fn phase_bits(&self) -> u32 {
        match self {
            Self::Sampled { phase_bits, .. } => *phase_bits,
            _ => 0,
        }
    }

    fn public_clock(&self, family: Family) -> bool {
        matches!(self, Self::Sampled { .. }) && family == Family::Stride
    }

    fn json(&self, family: Family) -> StoreResult<Value> {
        let name = family.name();
        Ok(match self {
            Self::Constant => json!({
                "family": name, "constructible": true, "width_bits": 0, "tail_bits": 0, "sample_bits": 0,
                "error_bound": fraction(&q(1, 2))?, "minimum_bits": 0, "capacity_basis": "exact",
                "public_clock_minimum_bits": 0, "resources": resources(0, 0, false)}),
            Self::Unbounded { proved } => json!({
                "family": name, "constructible": false,
                "reason": "zero tolerance has no finite full-register truncation",
                "minimum_bits": null, "no_finite_memory_proved": proved}),
            Self::Full {
                width,
                tail,
                error,
                exact,
            } => json!({
                "family": name, "constructible": true, "width_bits": width, "tail_bits": tail,
                "error_bound": fraction(error)?, "minimum_bits": if *exact { Some(*width) } else { None },
                "capacity_basis": if *exact { "exact" } else { "upper_bound_only" },
                "resources": resources(*width, 0, false)}),
            Self::Sampled {
                feasible,
                width,
                samples,
                phase_bits,
                error,
                minimum,
                public_minimum,
            } => json!({
                "family": name, "constructible": feasible, "width_bits": width, "sample_bits": samples,
                "error_bound": fraction(error)?, "minimum_bits": minimum,
                "capacity_basis": if minimum.is_some() { "exact" } else if *feasible { "upper_bound_only" }
                                  else { "sampler_tolerance_not_met" },
                "public_clock_minimum_bits": public_minimum,
                "resources": resources(*samples, *phase_bits, family == Family::Stride)}),
        })
    }
}

fn start(args: &Value) -> StoreResult<Value> {
    let config = Config::parse(args)?;
    let (horizon, plan) = config.plan()?;
    let plan_json = plan.json(config.family)?;
    if !plan.constructible() {
        return Err(invalid("requested register cannot meet the tolerance"));
    }
    let state = json!({"version": 1, "family": config.family.name(), "rho": frac_str(&config.rho),
                       "epsilon": frac_str(&config.epsilon), "horizon": horizon, "stride": ij(&config.stride),
                       "width": plan.width(), "payload": 0});
    Ok(json!({"state": state, "plan": plan_json}))
}

/// A validated binary register state (`_state(value)`).
struct Stored<'a> {
    state: &'a Map<String, Value>,
    config: Config,
    horizon: u32,
    plan: Plan,
    plan_json: Value,
    payload: BigUint,
}

impl Stored<'_> {
    /// The stride as `_advance_binary` uses it; only meaningful for nonzero sampled widths.
    fn stride(&self) -> u32 {
        if self.config.family != Family::Full && self.plan.width() > 0 {
            small(&self.config.stride)
        } else {
            1
        }
    }

    /// Elapsed time: required by the public-clock sampler, otherwise validated when given.
    fn time(&self, args: &Value, minimum: u32) -> StoreResult<Option<BigInt>> {
        if self.plan.public_clock(self.config.family) || has(args, "time") {
            return Ok(Some(int_at_least(get(args, "time"), "time", minimum)?));
        }
        Ok(None)
    }
}

/// Python `value.get("stride") == stride` for a JSON value (ints, bools and floats compare
/// numerically).
fn same_number(value: Option<&Value>, expected: &BigInt) -> bool {
    match value {
        Some(Value::Bool(flag)) => BigInt::from(u8::from(*flag)) == *expected,
        Some(number @ Value::Number(_)) => match py_int(number) {
            Some(integer) => integer == *expected,
            None => py_float(number)
                .filter(|f| f.is_finite() && f.fract() == 0.0)
                .and_then(BigInt::from_f64)
                .is_some_and(|integer| integer == *expected),
        },
        _ => false,
    }
}

fn stored(value: Option<&Value>) -> StoreResult<Stored<'_>> {
    let state = match value {
        Some(Value::Object(map))
            if map
                .get("version")
                .and_then(py_int)
                .is_some_and(|v| v.is_one()) =>
        {
            map
        }
        _ => return Err(invalid("invalid register state")),
    };
    let source = value.unwrap_or(&Value::Null);
    let config = Config::parse(source)?;
    let (horizon, plan) = config.plan()?;
    let plan_json = plan.json(config.family)?;
    let width_matches = state
        .get("width")
        .and_then(py_int)
        .is_some_and(|w| w == BigInt::from(plan.width()));
    if !plan.constructible() || !width_matches || !same_number(state.get("stride"), &config.stride)
    {
        return Err(invalid("invalid register state configuration"));
    }
    let payload = int_at_least(state.get("payload"), "payload", 0)?
        .to_biguint()
        .unwrap_or_default();
    if payload.bits() > u64::from(plan.width()) {
        return Err(invalid("payload exceeds register width"));
    }
    let phase_mask = (BigUint::one() << plan.phase_bits()) - 1u32;
    if config.family == Family::Phase && BigInt::from(&payload & phase_mask) >= config.stride {
        return Err(invalid("invalid stored phase"));
    }
    Ok(Stored {
        state,
        config,
        horizon,
        plan,
        plan_json,
        payload,
    })
}

/// `_advance_binary`: applies the events to a validated catalogue. `stride` is used only
/// for sampled families with a nonzero width.
fn advance_binary<'a>(
    family: Family,
    width: u32,
    stride: u32,
    payload: &BigUint,
    events: impl Iterator<Item = Option<&'a Value>>,
    elapsed: Option<&BigInt>,
) -> StoreResult<BigUint> {
    let sampled = family != Family::Full && width > 0;
    let stride = if sampled { stride.max(1) } else { 1 };
    let phase_bits = if family == Family::Phase && width > 0 {
        32 - (stride - 1).leading_zeros()
    } else {
        0
    };
    if phase_bits > width {
        return Err(invalid("invalid register state configuration"));
    }
    let mut phase = (payload & BigUint::from((1u32 << phase_bits) - 1))
        .to_u32()
        .unwrap_or(0);
    if family == Family::Phase
        && width > 0
        && let Some(elapsed) = elapsed
        && BigInt::from(phase) != pymod(elapsed, &BigInt::from(stride))
    {
        return Err(invalid("time disagrees with stored phase"));
    }
    let samples = payload >> phase_bits;
    let sample_width = width - phase_bits;
    let start = elapsed.map_or_else(BigInt::one, |e| e + 1u32);
    let mut clock = pymod(&start, &BigInt::from(stride)).to_u32().unwrap_or(0);
    let mut pushed: Option<Shift> = None;
    for event in events {
        let bit = match event.and_then(py_int) {
            Some(v) if v.is_zero() => false,
            Some(v) if v.is_one() => true,
            _ => return Err(invalid("event must be 0 or 1")),
        };
        if width == 0 {
            continue;
        }
        match family {
            Family::Phase => {
                phase = (phase + 1) % stride;
                if phase != 0 {
                    continue;
                }
            }
            Family::Stride => {
                let skip = clock != 0;
                clock = (clock + 1) % stride;
                if skip {
                    continue;
                }
            }
            Family::Full => {}
        }
        pushed
            .get_or_insert_with(|| Shift::new(&samples, sample_width))
            .push(bit);
    }
    let samples = pushed.map_or(samples, |shift| shift.value());
    Ok((samples << phase_bits) | BigUint::from(phase))
}

fn step(args: &Value) -> StoreResult<Value> {
    let stored = stored(get(args, "state"))?;
    let elapsed = stored.time(args, 1)?.map(|time| time - 1u32);
    let payload = advance_binary(
        stored.config.family,
        stored.plan.width(),
        stored.stride(),
        &stored.payload,
        std::iter::once(get(args, "event")),
        elapsed.as_ref(),
    )?;
    let mut state = Value::Object(stored.state.clone());
    normalize_numbers(&mut state)?;
    if let Value::Object(map) = &mut state {
        map.insert("payload".into(), ij(&BigInt::from(payload)));
    }
    Ok(json!({"state": state, "backend": BACKEND}))
}

fn query(args: &Value) -> StoreResult<Value> {
    let stored = stored(get(args, "state"))?;
    let time = stored.time(args, 0)?;
    let family = stored.config.family;
    let width = stored.plan.width();
    let stride = stored.stride();
    let phase_bits = stored.plan.phase_bits();
    let stored_phase = (&stored.payload & BigUint::from((1u32 << phase_bits) - 1))
        .to_u32()
        .unwrap_or(0);
    let samples = if family == Family::Phase && width > 0 {
        if let Some(time) = &time
            && BigInt::from(stored_phase) != pymod(time, &BigInt::from(stride))
        {
            return Err(invalid("time disagrees with stored phase"));
        }
        &stored.payload >> phase_bits
    } else {
        stored.payload.clone()
    };
    let age = int_at_least(get(args, "age"), "age", 0)?;
    if age > BigInt::from(stored.horizon) || time.as_ref().is_some_and(|time| &age > time) {
        return Err(invalid("age exceeds elapsed time or horizon"));
    }
    let age = small(&age);
    let rho = &stored.config.rho;
    let value = match &stored.plan {
        _ if width == 0 => q(1, 2),
        Plan::Full { tail, .. } => full_midpoint(rho, &stored.payload, age, *tail),
        _ => {
            let phase = if family == Family::Stride {
                time.as_ref().map_or(0, |time| {
                    pymod(time, &BigInt::from(stride)).to_u32().unwrap_or(0)
                })
            } else {
                stored_phase
            };
            let index = (age + stride - 1 - phase) / stride;
            let weight = (Q::one() - rho) * power(rho, stride - 1);
            let midpoint = if samples.bit(u64::from(index)) {
                Q::one() + weight
            } else {
                Q::one() - weight
            };
            midpoint / q_int(2)
        }
    };
    Ok(
        json!({"value": fraction(&value)?, "error_bound": stored.plan_json["error_bound"].clone(), "age": age,
              "backend": BACKEND}),
    )
}

/// The p/q cylinder midpoint of `tail` stored bits starting at `offset`, accumulated
/// unreduced and reduced once.
fn full_midpoint(rho: &Q, payload: &BigUint, offset: u32, tail: u32) -> Q {
    let (a, b) = (rho.numer(), rho.denom());
    let complement = b - a;
    let (mut numer, mut denom) = (BigInt::one(), BigInt::from(2));
    for i in (0..tail).rev() {
        numer *= a;
        if payload.bit(u64::from(offset) + u64::from(i)) {
            numer += &complement * &denom;
        }
        denom *= b;
    }
    Q::new(numer, denom)
}

// ---------------------------------------------------------------------------
// Word register arithmetic shared by the similarity register and `kernel`.

/// The rank after pushing `symbol` onto the word ranked `payload`. Ranks enumerate the
/// empty word, then all one-symbol words, and so on, with the newest symbol as the low
/// digit. `capacity` counts the words of at most `length` symbols, `wrap` those shorter
/// than `length` and `block = m^length`; a full word drops its oldest symbol.
fn word_push_rank(
    m: &BigInt,
    capacity: &BigInt,
    wrap: &BigInt,
    block: &BigInt,
    payload: &BigInt,
    symbol: &BigInt,
) -> BigInt {
    let rank = BigInt::one() + symbol + m * payload;
    if &rank >= capacity {
        wrap + (rank - capacity) % block
    } else {
        rank
    }
}

/// Chronological symbols of the word ranked `payload` after skipping its `age` newest
/// symbols, at most `count` of them.
fn word_read_symbols(m: &BigInt, payload: &BigInt, age: u32, count: u32) -> Vec<BigInt> {
    let mut rest = payload.clone();
    for _ in 0..age {
        if rest.is_zero() {
            return Vec::new();
        }
        rest = floordiv(&(rest - 1), m);
    }
    let mut word = Vec::new();
    while !rest.is_zero() && word.len() < count as usize {
        let shifted = rest - 1;
        word.push(pymod(&shifted, m));
        rest = floordiv(&shifted, m);
    }
    word.reverse();
    word
}

/// In-process port of the packed operations in `taskmem/bounded_engine.py`, which the
/// Python reference delegates to the Lean `bounded` executable (namespace
/// `TaskMemBounded`). Each function applies the wrapper's argument checks and then runs
/// the arithmetic the register operations above use, so the refinement tests can compare
/// it with the executable directly.
#[doc(hidden)]
pub mod kernel {
    use num_bigint::{BigInt, BigUint};
    use num_rational::BigRational;
    use num_traits::{One, Zero};

    use super::{MAX_BITS, MAX_NUMBER_BITS, MAX_PARAMETER_BITS, Shift, full_midpoint};
    use super::{word_push_rank, word_read_symbols};
    use crate::domain::StoreResult;
    use crate::math::theory::num::{invalid, shorter_word_count};

    fn below_power(value: &BigUint, bits: u32) -> bool {
        value.bits() <= u64::from(bits)
    }

    /// `((payload << 1) | bit) mod 2^width`; `payload < 2^width <= 2^4096`.
    pub fn push(payload: &BigUint, width: u32, bit: u8) -> StoreResult<BigUint> {
        if width > MAX_BITS || !below_power(payload, width) || bit > 1 {
            return Err(invalid("invalid packed push arguments"));
        }
        let mut shift = Shift::new(payload, width);
        shift.push(bit == 1);
        Ok(shift.value())
    }

    /// The rho = 1/2 midpoint of the low `count` bits, newest first.
    pub fn midpoint(payload: &BigUint, count: u32) -> StoreResult<BigRational> {
        if count > MAX_BITS || !below_power(payload, MAX_BITS) {
            return Err(invalid("invalid midpoint arguments"));
        }
        let half = BigRational::new(BigInt::one(), BigInt::from(2));
        Ok(full_midpoint(&half, payload, 0, count))
    }

    /// The p/q cylinder midpoint of `count` bits starting at bit `offset`.
    pub fn midpoint_rational(
        payload: &BigUint,
        count: u32,
        p: &BigUint,
        q: &BigUint,
        offset: u32,
    ) -> StoreResult<BigRational> {
        if !below_power(payload, MAX_BITS)
            || count > MAX_BITS
            || offset > MAX_BITS
            || p.is_zero()
            || p >= q
            || !below_power(q, MAX_PARAMETER_BITS as u32)
            || u64::from(count) * q.bits() > MAX_NUMBER_BITS
        {
            return Err(invalid("invalid rational midpoint arguments"));
        }
        let rho = BigRational::new(BigInt::from(p.clone()), BigInt::from(q.clone()));
        Ok(full_midpoint(&rho, payload, offset, count))
    }

    /// Bits of `payload` at `positions`, in order and with duplicates.
    pub fn read_bits(payload: &BigUint, positions: &[u32]) -> StoreResult<Vec<u8>> {
        if !below_power(payload, MAX_BITS)
            || positions.len() > MAX_BITS as usize
            || positions.iter().any(|&i| i >= MAX_BITS)
        {
            return Err(invalid("invalid packed read arguments"));
        }
        Ok(positions
            .iter()
            .map(|&i| u8::from(payload.bit(u64::from(i))))
            .collect())
    }

    /// Checks the word register dimensions and rank; returns `(m, payload)` as signed values.
    fn word(m: &BigUint, length: u32, payload: &BigUint) -> StoreResult<(BigInt, BigInt)> {
        if *m < BigUint::from(2u8)
            || length > MAX_BITS
            || (u64::from(length) + 1) * m.bits() > MAX_NUMBER_BITS
        {
            return Err(invalid("invalid word register dimensions"));
        }
        let (m, payload) = (BigInt::from(m.clone()), BigInt::from(payload.clone()));
        if payload >= shorter_word_count(&m, length + 1) {
            return Err(invalid("invalid word rank"));
        }
        Ok((m, payload))
    }

    /// The rank after pushing `symbol` onto a word register retaining `length` symbols.
    pub fn word_push(
        m: &BigUint,
        length: u32,
        payload: &BigUint,
        symbol: &BigUint,
    ) -> StoreResult<BigUint> {
        let (m, payload) = word(m, length, payload)?;
        let symbol = BigInt::from(symbol.clone());
        if symbol >= m {
            return Err(invalid("invalid word symbol"));
        }
        let capacity = shorter_word_count(&m, length + 1);
        let wrap = shorter_word_count(&m, length);
        let block = num_traits::pow(m.clone(), length as usize);
        let rank = word_push_rank(&m, &capacity, &wrap, &block, &payload, &symbol);
        rank.to_biguint()
            .ok_or_else(|| invalid("word register rank is negative"))
    }

    /// Chronological symbols after skipping the `age` newest, at most `count` of them.
    pub fn word_read(
        m: &BigUint,
        length: u32,
        payload: &BigUint,
        age: u32,
        count: u32,
    ) -> StoreResult<Vec<BigInt>> {
        let (m, payload) = word(m, length, payload)?;
        if u64::from(age) + u64::from(count) > u64::from(length) {
            return Err(invalid("invalid word query"));
        }
        Ok(word_read_symbols(&m, &payload, age, count))
    }
}

// ---------------------------------------------------------------------------
// Indexed recall and resolution.

fn indexed(args: &Value) -> StoreResult<Value> {
    let n = int_at_least(get(args, "n"), "n", 1)?;
    let bits = int_at_least(get(args, "bits"), "bits", 0)?;
    let limit = BigInt::from(MAX_BITS);
    if n > limit || bits > limit {
        return Err(invalid("indexed recall parameters exceed resource limit"));
    }
    let (n, bits) = (small(&n), small(&bits));
    // Inverts 1-h2(p) <= bits/n numerically, exactly as the binary64 oracle does.
    let lower = if bits >= n {
        0.0
    } else if bits == 0 {
        0.5
    } else {
        let target = f64::from(bits) / f64::from(n);
        let (mut lo, mut hi) = (0.0f64, 0.5f64);
        for _ in 0..64 {
            let p = (lo + hi) / 2.0;
            let entropy = -p * p.log2() - (1.0 - p) * (1.0 - p).log2();
            if 1.0 - entropy > target {
                lo = p;
            } else {
                hi = p;
            }
        }
        (lo + hi) / 2.0
    };
    let mut answer = json!({
        "n": n, "bits": bits, "fano_error_lower_bound_numerical": fj(lower)?,
        "fano_assumptions": ["independent fair source bits", "uniform independent query index",
                             "query-independent memory with at most 2^bits states",
                             "no uncounted history-dependent side information"],
        "exact": null});
    if n > 4 {
        answer["exact_unavailable"] = json!("exact codebook search is limited to n <= 4");
        return Ok(answer);
    }
    let words = 1usize << n;
    let count = 1usize << bits.min(n);
    let distance_to = |word: usize, centers: &[usize]| {
        centers
            .iter()
            .map(|center| (word ^ center).count_ones())
            .min()
            .unwrap_or(0)
    };
    // Lexicographic combinations, keeping the first strict minimum.
    let mut centers: Vec<usize> = (0..count).collect();
    let mut best: Option<(u32, Vec<usize>)> = None;
    loop {
        let distance: u32 = (0..words).map(|word| distance_to(word, &centers)).sum();
        if best.as_ref().is_none_or(|(least, _)| distance < *least) {
            best = Some((distance, centers.clone()));
        }
        let Some(i) = (0..count).rev().find(|&i| centers[i] != i + words - count) else {
            break;
        };
        centers[i] += 1;
        for j in i + 1..count {
            centers[j] = centers[j - 1] + 1;
        }
    }
    let (distance, centers) = best.unwrap_or_default();
    let assignments: Vec<usize> = (0..words)
        .map(|word| {
            centers
                .iter()
                .copied()
                .min_by_key(|&center| ((word ^ center).count_ones(), center))
                .unwrap_or(0)
        })
        .collect();
    let average = Q::new(BigInt::from(distance), BigInt::from(n as usize * words));
    answer["exact"] = json!({"average_error": fraction(&average)?, "centers": centers,
                             "decoded_word_by_input": assignments, "word_bit_order": "bit i is coordinate i",
                             "method": "exhaustive Hamming codebooks and nearest-center encoding"});
    Ok(answer)
}

fn resolution(args: &Value) -> StoreResult<Value> {
    let rho = rational(get(args, "rho"), "rho")?;
    let width = int_at_least(get(args, "width"), "width", 0)?;
    let probabilities = get(args, "age_probabilities");
    if !(rho.is_positive() && rho < Q::one()) {
        return Err(invalid("rho must be strictly between 0 and 1"));
    }
    if width > BigInt::from(MAX_BITS)
        || 2u32 * &width * BigInt::from(size(&rho)) > BigInt::from(MAX_NUMBER_BITS)
    {
        return Err(invalid("resolution exceeds rational resource limit"));
    }
    let width = small(&width);
    let probabilities = match probabilities {
        Some(Value::Array(items)) if !items.is_empty() && items.len() <= MAX_BITS as usize => items,
        _ => return Err(invalid("age_probabilities must be a nonempty bounded list")),
    };
    let probs = probabilities
        .iter()
        .map(|p| rational(Some(p), "age probability"))
        .collect::<StoreResult<Vec<Q>>>()?;
    if probs.iter().any(Signed::is_negative) || !bounded_sum(probs.iter().cloned())?.is_one() {
        return Err(invalid(
            "age probabilities must be nonnegative and sum to 1",
        ));
    }
    let two = q_int(2);
    let error: Vec<Q> = (0..probs.len())
        .map(|age| power(&rho, width.saturating_sub(age as u32)) / &two)
        .collect();
    let expected = bounded_sum(probs.iter().zip(&error).map(|(p, e)| p * e * e))?;
    Ok(json!({
        "absolute_error_bounds": error.iter().map(fraction).collect::<StoreResult<Vec<_>>>()?,
        "expected_squared_error_upper_bound": fraction(&expected)?,
        "capacity_bits": width, "exact_arithmetic": true,
        "assumptions": ["query age distribution is as supplied",
                        "each age with positive probability is valid at query time",
                        "binary recurrence starts at zero", "suffix register with midpoint readout"],
        "optimality_claimed": false}))
}

// ---------------------------------------------------------------------------
// Separated similarities: a ranked word register over a finite alphabet.

mod similar {
    use super::*;

    const ASSUMPTIONS: [&str; 4] = [
        "all symbol sequences admissible",
        "common similarity ratio",
        "distinct images separated by at least separation",
        "diameter at most diameter",
    ];

    struct Finite {
        lower_k: u32,
        upper_k: u32,
        lower_states: BigInt,
        upper_states: BigInt,
    }

    /// `_similarities(args)`; `plan` is `None` for zero tolerance.
    struct Similar {
        symbols: BigInt,
        horizon: u32,
        rho: Q,
        epsilon: Q,
        diameter: Q,
        separation: Q,
        plan: Option<Finite>,
    }

    /// `_interval_maps`: affine maps `x -> sign*rho*x + offset` and the public initial point.
    struct Geometry {
        maps: Vec<(i64, Q)>,
        initial: Q,
    }

    impl Similar {
        fn parse(spec: &Value) -> StoreResult<Self> {
            let symbols = int_at_least(get(spec, "symbols"), "symbols", 2)?;
            let horizon = int_at_least(get(spec, "horizon"), "horizon", 0)?;
            let rho = rational(get(spec, "rho"), "rho")?;
            let diameter = rational(get(spec, "diameter"), "diameter")?;
            let separation = rational(get(spec, "separation"), "separation")?;
            let epsilon = rational(get(spec, "epsilon"), "epsilon")?;
            if !(rho.is_positive() && rho < Q::one())
                || !diameter.is_positive()
                || !separation.is_positive()
                || epsilon.is_negative()
            {
                return Err(invalid(
                    "require 0 < rho < 1, positive diameter and separation, and nonnegative epsilon",
                ));
            }
            if separation > diameter {
                return Err(invalid("separation cannot exceed diameter"));
            }
            if horizon > BigInt::from(MAX_BITS) {
                return Err(invalid("horizon exceeds register resource limit"));
            }
            let horizon = small(&horizon);
            let mut result = Self {
                symbols,
                horizon,
                rho,
                epsilon,
                diameter,
                separation,
                plan: None,
            };
            if result.epsilon.is_zero() {
                return Ok(result);
            }
            let upper_k = least_power(&result.rho, &(&result.epsilon / &result.diameter))?;
            if horizon + upper_k > MAX_BITS {
                return Err(invalid("register width exceeds resource limit"));
            }
            let twice = q_int(2) * &result.epsilon;
            let lower_k = if twice < result.separation {
                least_power(&result.rho, &(twice / &result.separation))?
            } else {
                0
            };
            let span = u128::from(horizon + upper_k.max(lower_k) + 1);
            if span * u128::from(bit_length(&result.symbols)) > u128::from(MAX_NUMBER_BITS) {
                return Err(invalid("similarities state count exceeds resource limit"));
            }
            let lower_states = if lower_k > 0 {
                num_traits::pow(result.symbols.clone(), (horizon + lower_k) as usize)
            } else {
                BigInt::one()
            };
            let upper_states = shorter_word_count(&result.symbols, horizon + upper_k + 1);
            result.plan = Some(Finite {
                lower_k,
                upper_k,
                lower_states,
                upper_states,
            });
            Ok(result)
        }

        fn plan_json(&self) -> Value {
            match &self.plan {
                None => {
                    json!({"family": "similarities", "conditional_on": ASSUMPTIONS, "no_finite_memory": true,
                               "upper_bits": null, "lower_bits": null})
                }
                Some(plan) => json!({
                    "family": "similarities", "conditional_on": ASSUMPTIONS,
                    "lower_k": plan.lower_k, "upper_k": plan.upper_k,
                    "lower_states": ij(&plan.lower_states), "upper_states": ij(&plan.upper_states),
                    "lower_bits": bit_length(&(&plan.lower_states - 1)),
                    "upper_bits": bit_length(&(&plan.upper_states - 1))}),
            }
        }
    }

    impl Geometry {
        fn parse(spec: &Value, sim: &Similar) -> StoreResult<Option<Self>> {
            if !has(spec, "maps") && !has(spec, "initial") {
                return Ok(None);
            }
            let initial = rational(get(spec, "initial"), "initial")?;
            let shape = || {
                invalid(
                    "supply an initial point in [0, diameter] and one map per symbol (up to 128)",
                )
            };
            if initial.is_negative() || initial > sim.diameter {
                return Err(shape());
            }
            let maps = match get(spec, "maps") {
                Some(Value::Array(maps))
                    if BigInt::from(maps.len()) == sim.symbols && maps.len() <= 128 =>
                {
                    maps
                }
                _ => return Err(shape()),
            };
            let span = &sim.rho * &sim.diameter;
            let mut intervals = Vec::with_capacity(maps.len());
            let mut normalized = Vec::with_capacity(maps.len());
            for map in maps {
                let sign = match map {
                    Value::Object(fields)
                        if fields.len() == 2
                            && fields.contains_key("sign")
                            && fields.contains_key("offset") =>
                    {
                        fields
                            .get("sign")
                            .and_then(py_int)
                            .and_then(|s| s.to_i64())
                            .filter(|s| s.abs() == 1)
                    }
                    _ => None,
                };
                let sign = sign.ok_or_else(|| {
                    invalid("each map requires an offset and integer sign +1 or -1")
                })?;
                let offset = rational(get(map, "offset"), "offset")?;
                let image = if sign > 0 {
                    &offset + &span
                } else {
                    &offset - &span
                };
                let (lo, hi) = if offset <= image {
                    (offset.clone(), image)
                } else {
                    (image, offset.clone())
                };
                if lo.is_negative() || hi > sim.diameter {
                    return Err(invalid("map image leaves the declared interval"));
                }
                intervals.push((lo, hi));
                normalized.push((sign, offset));
            }
            intervals.sort();
            if intervals
                .windows(2)
                .any(|pair| &pair[1].0 - &pair[0].1 < sim.separation)
            {
                return Err(invalid("map images violate the declared separation"));
            }
            Ok(Some(Self {
                maps: normalized,
                initial,
            }))
        }
    }

    /// A constructible similarity register (positive tolerance).
    pub(super) struct Register {
        sim: Similar,
        geometry: Option<Geometry>,
        upper_k: u32,
        length: u32,
        capacity: BigInt,
        width: u64,
    }

    impl Register {
        fn new(sim: Similar, geometry: Option<Geometry>) -> StoreResult<Self> {
            let Some(plan) = &sim.plan else {
                return Err(invalid(
                    "zero tolerance has no finite separated-similarity register",
                ));
            };
            let (upper_k, capacity) = (plan.upper_k, plan.upper_states.clone());
            let width = bit_length(&(&capacity - 1));
            Ok(Self {
                length: sim.horizon + upper_k,
                sim,
                geometry,
                upper_k,
                capacity,
                width,
            })
        }

        /// A stored catalogue: full validation, then the version and width checks.
        pub(super) fn from_spec(spec: &Value) -> StoreResult<Self> {
            let sim = Similar::parse(spec)?;
            let geometry = Geometry::parse(spec, &sim)?;
            let register = Self::new(sim, geometry)?;
            register.check_catalogue(spec)?;
            Ok(register)
        }

        fn check_catalogue(&self, spec: &Value) -> StoreResult<()> {
            let version = get(spec, "version")
                .and_then(py_int)
                .is_some_and(|v| v.is_one());
            let width = get(spec, "width")
                .and_then(py_int)
                .is_some_and(|w| w == BigInt::from(self.width));
            if !version || !width {
                return Err(invalid("invalid similarity register state"));
            }
            Ok(())
        }

        fn config(&self) -> Map<String, Value> {
            let sim = &self.sim;
            let mut config = Map::new();
            config.insert("family".into(), json!("similarities"));
            config.insert("symbols".into(), ij(&sim.symbols));
            config.insert("horizon".into(), json!(sim.horizon));
            config.insert("rho".into(), json!(frac_str(&sim.rho)));
            config.insert("epsilon".into(), json!(frac_str(&sim.epsilon)));
            config.insert("diameter".into(), json!(frac_str(&sim.diameter)));
            config.insert("separation".into(), json!(frac_str(&sim.separation)));
            if let Some(geometry) = &self.geometry {
                let maps: Vec<Value> = geometry
                    .maps
                    .iter()
                    .map(|(sign, offset)| json!({"sign": sign, "offset": frac_str(offset)}))
                    .collect();
                config.insert("maps".into(), Value::Array(maps));
                config.insert("initial".into(), json!(frac_str(&geometry.initial)));
            }
            config.insert("version".into(), json!(1));
            config.insert("width".into(), json!(self.width));
            config
        }

        fn state(&self, payload: &BigInt) -> Value {
            let mut state = self.config();
            state.insert("payload".into(), ij(payload));
            Value::Object(state)
        }

        /// The payload holds exactly `min(elapsed, length)` symbols.
        fn check_time(&self, payload: &BigInt, elapsed: &BigInt) -> StoreResult<()> {
            let retained = if *elapsed < BigInt::from(self.length) {
                small(elapsed)
            } else {
                self.length
            };
            let first = shorter_word_count(&self.sim.symbols, retained);
            if !(first <= *payload && *payload < &self.sim.symbols * &first + 1) {
                return Err(invalid("time disagrees with the retained word length"));
            }
            Ok(())
        }

        fn symbol(&self, event: Option<&Value>) -> StoreResult<BigInt> {
            let symbol = int_at_least(event, "event", 0)?;
            if symbol >= self.sim.symbols {
                return Err(invalid("event is outside the declared alphabet"));
            }
            Ok(symbol)
        }

        /// Ranks enumerate the empty word, then all one-symbol words, and so on; the newest
        /// symbol is the low digit. A full register drops its oldest symbol.
        fn push(&self, payload: &BigInt, symbol: &BigInt, wrap: &BigInt, block: &BigInt) -> BigInt {
            word_push_rank(
                &self.sim.symbols,
                &self.capacity,
                wrap,
                block,
                payload,
                symbol,
            )
        }

        fn wrap_and_block(&self) -> (BigInt, BigInt) {
            let m = &self.sim.symbols;
            (
                shorter_word_count(m, self.length),
                num_traits::pow(m.clone(), self.length as usize),
            )
        }

        /// `advance_stored` for similarities: the per-event `step` checks with time
        /// `version + 1 + i`, tracking the retained-length bounds incrementally.
        pub(super) fn advance(
            &self,
            value: &BigUint,
            events: &[Value],
            version: u64,
        ) -> StoreResult<BigUint> {
            let m = &self.sim.symbols;
            let (wrap, block) = self.wrap_and_block();
            let length = u64::from(self.length);
            let mut retained = version.min(length);
            let mut first = shorter_word_count(m, retained as u32);
            let mut next = m * &first + 1;
            let mut payload = BigInt::from(value.clone());
            for (i, event) in events.iter().enumerate() {
                if payload >= self.capacity {
                    return Err(invalid("similarity register payload exceeds capacity"));
                }
                if !(first <= payload && payload < next) {
                    return Err(invalid("time disagrees with the retained word length"));
                }
                let symbol = self.symbol(Some(event))?;
                payload = self.push(&payload, &symbol, &wrap, &block);
                let following = version.saturating_add(i as u64 + 1).min(length);
                if following > retained {
                    retained = following;
                    first = std::mem::replace(&mut next, BigInt::zero());
                    next = m * &first + 1;
                }
            }
            Ok(payload.to_biguint().unwrap_or_default())
        }

        /// Chronological symbols of the retained word at `age`, at most `upper_k` of them.
        fn read(&self, payload: &BigInt, age: u32) -> Vec<BigInt> {
            word_read_symbols(&self.sim.symbols, payload, age, self.upper_k)
        }
    }

    pub(super) fn operate(op: &str, args: &Value, spec: &Value) -> StoreResult<Value> {
        let sim = Similar::parse(spec)?;
        let geometry = Geometry::parse(spec, &sim)?;
        if op == "plan" {
            return Ok(sim.plan_json());
        }
        let plan_json = sim.plan_json();
        let register = Register::new(sim, geometry)?;
        if op == "start" {
            return Ok(json!({"plan": plan_json, "state": register.state(&BigInt::zero())}));
        }
        register.check_catalogue(spec)?;
        let payload = int_at_least(get(spec, "payload"), "payload", 0)?;
        if payload >= register.capacity {
            return Err(invalid("similarity register payload exceeds capacity"));
        }
        let stepping = op == "step";
        let mut elapsed = None;
        if has(args, "time") {
            let time = int_at_least(get(args, "time"), "time", u32::from(stepping))?;
            let value = time - u32::from(stepping);
            register.check_time(&payload, &value)?;
            elapsed = Some(value);
        }
        if stepping {
            let symbol = register.symbol(get(args, "event"))?;
            let (wrap, block) = register.wrap_and_block();
            let rank = register.push(&payload, &symbol, &wrap, &block);
            return Ok(json!({"state": register.state(&rank), "backend": BACKEND}));
        }
        let age = int_at_least(get(args, "age"), "age", 0)?;
        if age > BigInt::from(register.sim.horizon) || elapsed.as_ref().is_some_and(|e| &age > e) {
            return Err(invalid("age exceeds elapsed time or horizon"));
        }
        let age = small(&age);
        let m = &register.sim.symbols;
        if payload < shorter_word_count(m, age) {
            return Err(invalid("age exceeds retained startup history"));
        }
        let word = register.read(&payload, age);
        let k = register.upper_k;
        let full = payload >= shorter_word_count(m, register.length);
        let exact = elapsed.as_ref().is_some_and(|e| e - age <= BigInt::from(k))
            || (!full && payload < shorter_word_count(m, age + k + 1));
        let bound = if exact {
            Q::zero()
        } else {
            &register.sim.diameter * power(&register.sim.rho, k)
        };
        let mut result = json!({
            "age": age, "symbols_chronological": word.iter().map(ij).collect::<Vec<_>>(),
            "apply_to": "public_initial", "error_bound": fraction(&bound)?, "backend": BACKEND});
        if let Some(geometry) = &register.geometry {
            let mut value = geometry.initial.clone();
            for symbol in &word {
                let Some((sign, offset)) = symbol.to_usize().and_then(|i| geometry.maps.get(i))
                else {
                    return Err(invalid("event is outside the declared alphabet"));
                };
                value = q_int(*sign) * &register.sim.rho * value + offset;
                if size(&value) > MAX_NUMBER_BITS {
                    return Err(invalid("interval readout exceeds rational resource limit"));
                }
            }
            result["value"] = fraction(&value)?;
        }
        Ok(result)
    }
}

// ---------------------------------------------------------------------------
// Clockless overlap register: a midpoint grid with a bounded delayed suffix.

mod overlap {
    use super::*;

    pub(super) struct Overlap {
        rho: Q,
        epsilon: Q,
        horizon: u32,
        bins: BigInt,
    }

    impl Overlap {
        /// `_parameters(rho, epsilon, horizon)`
        pub(super) fn parameters(
            rho: Option<&Value>,
            epsilon: Option<&Value>,
            horizon: Option<&Value>,
        ) -> StoreResult<Self> {
            let rho = rational(rho, "rho")?;
            let epsilon = rational(epsilon, "epsilon")?;
            let horizon = int_at_least(horizon, "horizon", 0)?;
            if !(rho.is_positive() && rho < Q::one()) || !epsilon.is_positive() {
                return Err(invalid("require 0 < rho < 1 and positive epsilon"));
            }
            if horizon > BigInt::from(MAX_BITS) {
                return Err(invalid("horizon exceeds register resource limit"));
            }
            let horizon = small(&horizon);
            let bins = ceil(&(Q::one() / (q_int(2) * (Q::one() - &rho) * &epsilon)));
            if bit_length(&bins) > u64::from(MAX_BITS) {
                return Err(invalid("grid exceeds register resource limit"));
            }
            if u64::from(horizon + 2) * size(&rho) + 2 * bit_length(&bins) > MAX_NUMBER_BITS {
                return Err(invalid("query exceeds rational resource limit"));
            }
            Ok(Self {
                rho,
                epsilon,
                horizon,
                bins,
            })
        }

        /// The parameter fields of a state (`rho`, `epsilon`, `horizon`), each required.
        pub(super) fn from_state(state: &Value) -> StoreResult<Self> {
            let Value::Object(fields) = state else {
                return Err(invalid("state must be an object"));
            };
            let field = |key: &str| {
                fields
                    .get(key)
                    .ok_or_else(|| invalid(format!("state needs field {}", py_repr_str(key))))
            };
            let (rho, epsilon, horizon) = (field("rho")?, field("epsilon")?, field("horizon")?);
            Self::parameters(Some(rho), Some(epsilon), Some(horizon))
        }

        pub(super) fn parameters_json(&self) -> Map<String, Value> {
            let mut state = Map::new();
            state.insert("rho".into(), json!(frac_str(&self.rho)));
            state.insert("epsilon".into(), json!(frac_str(&self.epsilon)));
            state.insert("horizon".into(), json!(self.horizon));
            state
        }

        pub(super) fn state_json(&self, grid: &BigInt, suffix: &BigInt) -> Value {
            let mut state = self.parameters_json();
            state.insert("grid".into(), ij(grid));
            state.insert("suffix".into(), ij(suffix));
            Value::Object(state)
        }

        fn state_count(&self) -> BigInt {
            &self.bins << self.horizon
        }

        pub(super) fn width_bits(&self) -> u64 {
            bit_length(&(self.state_count() - 1))
        }

        fn check(&self, grid: &BigInt, suffix: &BigInt) -> StoreResult<()> {
            if *grid >= self.bins || bit_length(suffix) > u64::from(self.horizon) {
                return Err(invalid("state grid or suffix out of range"));
            }
            Ok(())
        }

        /// Splits a packed payload `(grid << horizon) | suffix`.
        pub(super) fn unpack(&self, value: &BigUint) -> StoreResult<(BigInt, BigInt)> {
            let grid = BigInt::from(value >> self.horizon);
            let suffix = BigInt::from(value & ((BigUint::one() << self.horizon) - 1u32));
            self.check(&grid, &suffix)?;
            Ok((grid, suffix))
        }

        /// `floor(F_leaving(midpoint(grid)) * bins)`, clamped to the last bin. With
        /// rho = a/b and midpoint (2g+1)/(2N) this is
        /// `(a(2g+1) + 2(b-a)N*leaving) // (2b)`.
        fn next_grid(&self, grid: &BigInt, leaving: bool) -> BigInt {
            let (a, b) = (self.rho.numer(), self.rho.denom());
            let mut numer = a * (2u32 * grid + 1u32);
            if leaving {
                numer += 2u32 * (b - a) * &self.bins;
            }
            let next = numer / (2u32 * b);
            let last = &self.bins - 1;
            if next > last { last } else { next }
        }

        pub(super) fn advance(&self, value: &BigUint, events: &[Value]) -> StoreResult<BigUint> {
            let (mut grid, suffix) = self.unpack(value)?;
            let mut suffix = Shift::new(&suffix.to_biguint().unwrap_or_default(), self.horizon);
            for event in events {
                let event = event_bit(Some(event))?;
                let leaving = if self.horizon > 0 {
                    suffix.top()
                } else {
                    event
                };
                grid = self.next_grid(&grid, leaving);
                suffix.push(event);
            }
            let grid = grid.to_biguint().unwrap_or_default();
            Ok((grid << self.horizon) | suffix.value())
        }

        /// The midpoint of the stored bin advanced through the retained suffix down to `age`,
        /// accumulated unreduced and reduced once.
        fn value(&self, grid: &BigInt, suffix: &BigInt, age: u32) -> Q {
            let (a, b) = (self.rho.numer(), self.rho.denom());
            let complement = b - a;
            let mut numer = 2u32 * grid + 1u32;
            let mut denom = 2u32 * &self.bins;
            for position in (age..self.horizon).rev() {
                numer *= a;
                if suffix.bit(u64::from(position)) {
                    numer += &complement * &denom;
                }
                denom *= b;
            }
            Q::new(numer, denom)
        }
    }

    fn event_bit(value: Option<&Value>) -> StoreResult<bool> {
        let event = int_at_least(value, "event", 0)?;
        if event > BigInt::one() {
            return Err(invalid("event must be 0 or 1"));
        }
        Ok(event.is_one())
    }

    /// `_read_state(state)`
    fn read_state(state: Option<&Value>) -> StoreResult<(Overlap, BigInt, BigInt)> {
        let state = match state {
            Some(state @ Value::Object(_)) => state,
            _ => return Err(invalid("state must be an object")),
        };
        let register = Overlap::from_state(state)?;
        let field = |key: &str| {
            get(state, key)
                .ok_or_else(|| invalid(format!("state needs field {}", py_repr_str(key))))
        };
        let grid = int_at_least(Some(field("grid")?), "grid", 0)?;
        let suffix = int_at_least(Some(field("suffix")?), "suffix", 0)?;
        register.check(&grid, &suffix)?;
        Ok((register, grid, suffix))
    }

    pub(super) fn start(args: &Value) -> StoreResult<Value> {
        let register =
            Overlap::parameters(get(args, "rho"), get(args, "epsilon"), get(args, "horizon"))?;
        let state_count = register.state_count();
        let mut result = json!({
            "state": register.state_json(&BigInt::zero(), &BigInt::zero()), "bins": ij(&register.bins),
            "state_count": ij(&state_count), "width_bits": register.width_bits()});
        let (rho, epsilon) = (&register.rho, &register.epsilon);
        let two = q_int(2);
        if &two * rho >= Q::one() && (register.horizon == 0 || &two * epsilon < Q::one() - rho) {
            let lower = ceil(&(Q::one() / (&two * epsilon))) << register.horizon;
            result["packing_lower_states"] = ij(&lower);
            result["packing_lower_bits"] = json!(bit_length(&(lower - 1)));
        }
        Ok(result)
    }

    pub(super) fn step(args: &Value) -> StoreResult<Value> {
        let (register, grid, suffix) = read_state(get(args, "state"))?;
        let event = event_bit(get(args, "event"))?;
        let horizon = register.horizon;
        let leaving = if horizon > 0 {
            suffix.bit(u64::from(horizon - 1))
        } else {
            event
        };
        let grid = register.next_grid(&grid, leaving);
        let suffix =
            ((suffix << 1u32) | BigInt::from(u8::from(event))) & ((BigInt::one() << horizon) - 1);
        Ok(json!({"state": register.state_json(&grid, &suffix)}))
    }

    pub(crate) fn query(args: &Value) -> StoreResult<Value> {
        let (register, grid, suffix) = read_state(get(args, "state"))?;
        let age = int_at_least(get(args, "age"), "age", 0)?;
        if age > BigInt::from(register.horizon) {
            return Err(invalid("age exceeds horizon"));
        }
        if has(args, "time") && age > int_at_least(get(args, "time"), "time", 0)? {
            return Err(invalid("age exceeds elapsed time"));
        }
        let value = register.value(&grid, &suffix, small(&age));
        Ok(json!({"value": fraction(&value)?, "error_bound": fraction(&register.epsilon)?}))
    }
}
