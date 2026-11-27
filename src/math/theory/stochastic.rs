//! Squared-error calculations for independent fair-bit sources
//! (port of `taskmem/stochastic_recall.py`).

use num_bigint::BigInt;
use num_traits::{One, Zero};
use serde_json::{Map, Value, json};

use super::num::{self, Q, invalid, qj, uj};
use crate::domain::StoreResult;

const SAMPLER_SCOPE: &str = "optimal conditional MSE for the retained bits at fixed age S";
const UNIFORM_SCOPE: &str = "i.i.d. fair bits, independent uniform age, finite randomized encoder, \
                             all information available to the decoder counted in the bit budget";

pub(crate) fn run(operation: &str, args: &Value) -> StoreResult<Value> {
    let map = args
        .as_object()
        .ok_or_else(|| invalid("arguments must be a JSON object"))?;
    let field = |key: &str| {
        map.get(key)
            .ok_or_else(|| invalid(format!("{operation} needs field {}", num::py_repr_str(key))))
    };
    match operation {
        "sampler_risk" => {
            let (rho, bits, time, initial) = (
                field("rho")?,
                field("bits")?,
                field("time")?,
                field("initial")?,
            );
            sampler_risk(rho, bits, time, initial)
        }
        "uniform_age_lower_bound" => {
            if map
                .keys()
                .any(|k| !matches!(k.as_str(), "rho" | "bits" | "window" | "precision_bits"))
            {
                return Err(invalid(
                    "uniform_age_lower_bound received unexpected fields",
                ));
            }
            let (rho, bits, window) = (field("rho")?, field("bits")?, field("window")?);
            let default = json!(8);
            uniform_age_lower_bound(
                rho,
                bits,
                window,
                map.get("precision_bits").unwrap_or(&default),
            )
        }
        _ => Err(invalid(format!(
            "unknown stochastic recall operation {}",
            num::py_repr_str(operation)
        ))),
    }
}

fn decay(rho: &Value) -> StoreResult<Q> {
    let rho = num::rational_limits(rho, "rho", 32, 64)?;
    let limit = BigInt::from(1_000);
    if !(rho > Q::zero() && rho < Q::one()) || rho.numer() > &limit || rho.denom() > &limit {
        return Err(invalid(
            "rho must be in (0, 1) with numerator and denominator at most 1000",
        ));
    }
    Ok(rho)
}

fn pow(base: &Q, exponent: i64) -> Q {
    num_traits::pow(base.clone(), exponent as usize)
}

fn sampler_risk(rho: &Value, bits: &Value, time: &Value, initial: &Value) -> StoreResult<Value> {
    let rho = decay(rho)?;
    let bits = num::integer(bits, "bits", 4, 128)?;
    let time = num::integer(time, "time", bits, 256)?;
    let stationary = match initial.as_str() {
        Some("zero") => false,
        Some("stationary") => true,
        _ => return Err(invalid("initial must be 'zero' or 'stationary'")),
    };
    let target = time - bits;
    let used: Vec<i64> = (0..bits - 1)
        .map(|k| 2 * (time / 2 - k))
        .filter(|&i| i <= target && (stationary || i >= 1))
        .collect();
    let one = Q::one();
    let four = num::q_int(4);
    let variance = if stationary {
        (&one - &rho) / (&four * (&one + &rho))
    } else {
        let total = (0..target).fold(Q::zero(), |acc, a| acc + pow(&rho, 2 * a));
        pow(&(&one - &rho), 2) * total / &four
    };
    let total = used
        .iter()
        .fold(Q::zero(), |acc, &i| acc + pow(&rho, 2 * (target - i)));
    let gain = pow(&(&one - &rho), 2) * total / &four;
    let mut out = Map::new();
    out.insert("target_time".into(), uj(target));
    out.insert("target_phase".into(), uj(target % 2));
    out.insert(
        "retained_target_samples".into(),
        Value::Array(used.into_iter().map(uj).collect()),
    );
    out.insert("suffix_risk".into(), qj(&variance));
    out.insert("sampler_risk".into(), qj(&(&variance - &gain)));
    out.insert("gain".into(), qj(&gain));
    out.insert("scope".into(), json!(SAMPLER_SCOPE));
    Ok(Value::Object(out))
}

fn gcd(a: i64, b: i64) -> i64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

fn uniform_age_lower_bound(
    rho: &Value,
    bits: &Value,
    window: &Value,
    precision: &Value,
) -> StoreResult<Value> {
    let rho = decay(rho)?;
    let bits = num::integer(bits, "bits", 0, 256)?;
    let window = num::integer(window, "window", 1, 256)?;
    let precision = num::integer(precision, "precision_bits", 1, 10)?;
    let scale: i64 = 1 << precision;
    let (lo, hi) = if bits >= window {
        (Q::zero(), Q::zero())
    } else if bits == 0 {
        (num::q(1, 2), num::q(1, 2))
    } else {
        let divisor = gcd(bits, window);
        let (n, s) = (window / divisor, bits / divisor);
        let exponent = (scale * (n * (precision - 1) + s)) as u64;
        // Exponentiating the entropy inequality gives an integer comparison with 2**exponent.
        let entropy_at_most_target = |k: i64| {
            let base = num_traits::pow(BigInt::from(k), k as usize)
                * num_traits::pow(BigInt::from(scale - k), (scale - k) as usize);
            num::bit_length(&num_traits::pow(base, n as usize)) > exponent
        };
        let (mut left, mut right) = (0i64, scale / 2);
        while left < right {
            let mid = (left + right + 1) / 2;
            if entropy_at_most_target(mid) {
                left = mid;
            } else {
                right = mid - 1;
            }
        }
        (num::q(left, scale), num::q(left + 1, scale))
    };
    let factor = pow(&(Q::one() - &rho), 2) / num::q_int(2);
    let mut out = Map::new();
    out.insert("posterior_error_interval".into(), json!([qj(&lo), qj(&hi)]));
    out.insert("mse_lower_bound".into(), qj(&(&factor * &lo)));
    out.insert(
        "lower_bound_error_at_most".into(),
        qj(&(&factor * (&hi - &lo))),
    );
    out.insert("scope".into(), json!(UNIFORM_SCOPE));
    Ok(Value::Object(out))
}
