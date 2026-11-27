//! Port of `taskmem/simplex_quantization.py`: exact finite simplex and
//! midpoint encodings for proposition simplex-quantization.
//!
//! The simplex theory operations use exact rational inputs and outputs.

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde_json::{Map, Value, json};

use super::num::{self, Q, invalid, qj, uj};
use crate::domain::StoreResult;

const MAX_K: usize = 128;
const MAX_BITS: u32 = 64;

/// `math.comb(n, k)` for `n < 2^65` and `k <= 127`; zero when `k > n`.
fn comb(n: u128, k: u32) -> BigUint {
    if u128::from(k) > n {
        return BigUint::zero();
    }
    let mut result = BigUint::one();
    for i in 0..k {
        // result is C(n, i); result * (n - i) = C(n, i + 1) * (i + 1) exactly.
        result *= n - u128::from(i);
        result /= i + 1;
    }
    result
}

/// `composition_count(total, parts)`: weak compositions of `total` into `parts >= 1` parts.
fn composition_count(total: u128, parts: u32) -> BigUint {
    comb(total + u128::from(parts) - 1, parts - 1)
}

/// Compositions with this many parts whose first entry is at least `first`.
fn tail(total: u128, parts: u32, first: u128) -> BigUint {
    comb(total - first + u128::from(parts) - 1, parts - 1)
}

/// `rank_composition` for counts that already passed its validation.
fn rank_composition(counts: &[u128]) -> BigUint {
    let mut total: u128 = counts.iter().sum();
    let mut rank = BigUint::zero();
    let k = counts.len() as u32;
    for (i, &count) in counts
        .iter()
        .take(counts.len().saturating_sub(1))
        .enumerate()
    {
        let parts = k - i as u32;
        rank += composition_count(total, parts) - tail(total, parts, count);
        total -= count;
    }
    rank
}

/// `rank_composition(counts)` with its argument checks: one to 128 integer counts in
/// `[0, 2^64]` whose sum is at most `2^64`.
pub(crate) fn rank_counts(counts: &Value) -> StoreResult<BigUint> {
    let max = BigInt::one() << MAX_BITS;
    let mut parsed = Vec::new();
    for item in num::array(counts, "counts", MAX_K, 1)? {
        let count = num::integer_big(item, "count", &BigInt::zero(), &max)?;
        parsed.push(count.to_u128().unwrap_or(u128::MAX));
    }
    let total = parsed
        .iter()
        .try_fold(0u128, |sum, &count| sum.checked_add(count));
    if total.is_none_or(|total| total > 1u128 << MAX_BITS) {
        return Err(invalid("sum of counts exceeds supported denominator"));
    }
    Ok(rank_composition(&parsed))
}

fn unrank_composition(total: &Value, parts: &Value, rank: &Value) -> StoreResult<Vec<u128>> {
    let max = BigInt::one() << MAX_BITS;
    let total = num::integer_big(total, "total", &BigInt::zero(), &max)?;
    let mut total = total
        .to_u128()
        .ok_or_else(|| invalid("total is out of range"))?;
    let mut parts = num::integer(parts, "parts", 1, MAX_K as i64)? as u32;
    let count = composition_count(total, parts);
    let mut rank = match num::py_int(rank).and_then(|r| r.to_biguint()) {
        Some(r) if r < count => r,
        _ => return Err(invalid("rank must be an integer in the composition range")),
    };
    let mut result = Vec::with_capacity(parts as usize);
    while parts > 1 {
        // Largest first entry `lo` with prefix(lo) = count - tail(lo) <= rank,
        // that is tail(lo) >= count - rank.
        let block = composition_count(total, parts);
        let target = &block - &rank;
        let (mut lo, mut hi) = (0u128, total + 1);
        while lo + 1 < hi {
            let mid = (lo + hi) / 2;
            if tail(total, parts, mid) >= target {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        rank -= block - tail(total, parts, lo);
        result.push(lo);
        total -= lo;
        parts -= 1;
    }
    result.push(total);
    Ok(result)
}

struct Masses {
    counts: Vec<u128>,
    value: Value,
    code_bits: u64,
}

fn encode_masses(weights: &Value, mass_bits: &Value) -> StoreResult<Masses> {
    let weights = num::array(weights, "weights", MAX_K, 1)?
        .iter()
        .map(|w| num::rational(w, "weight"))
        .collect::<StoreResult<Vec<Q>>>()?;
    let mass_bits = num::integer(mass_bits, "mass_bits", 0, i64::from(MAX_BITS))? as u32;
    if weights.iter().any(Signed::is_negative) || weights.iter().sum::<Q>() != Q::one() {
        return Err(invalid("weights must be nonnegative and sum to one"));
    }
    let m: u128 = 1 << mass_bits;
    let scale = Q::from_integer(BigInt::from(m));
    let scaled: Vec<Q> = weights.iter().map(|w| w * &scale).collect();
    let mut counts = Vec::with_capacity(weights.len());
    for x in &scaled {
        // 0 <= x <= m, so the floor fits.
        counts.push(
            num::floor(x)
                .to_u128()
                .ok_or_else(|| invalid("scaled weight is out of range"))?,
        );
    }
    let fractions: Vec<Q> = scaled
        .iter()
        .zip(&counts)
        .map(|(x, &c)| x - Q::from_integer(BigInt::from(c)))
        .collect();
    let remaining = (m - counts.iter().sum::<u128>()) as usize;
    let mut order: Vec<usize> = (0..weights.len()).collect();
    order.sort_by(|&a, &b| fractions[b].cmp(&fractions[a]).then(a.cmp(&b)));
    for &i in order.iter().take(remaining) {
        counts[i] += 1;
    }
    let k = weights.len() as u32;
    let cardinality = composition_count(m, k);
    let encoded: Vec<Q> = counts
        .iter()
        .map(|&c| Q::new(BigInt::from(c), BigInt::from(m)))
        .collect();
    let code_bits = (&cardinality - 1u32).bits();
    let total_variation = weights
        .iter()
        .zip(&encoded)
        .map(|(a, b)| (a - b).abs())
        .sum::<Q>()
        / Q::from_integer(BigInt::from(2));
    let k = u128::from(k);
    let bound = Q::new(BigInt::from(k * k / 4), BigInt::from(k) * BigInt::from(m));
    let value = json!({
        "denominator": uj(m), "counts": counts.iter().map(|&c| uj(c)).collect::<Vec<_>>(),
        "masses": encoded.iter().map(qj).collect::<Vec<_>>(), "rank": uj(rank_composition(&counts)),
        "cardinality": uj(cardinality), "mass_code_bits": code_bits,
        "total_variation": qj(&total_variation), "total_variation_bound": qj(&bound),
    });
    Ok(Masses {
        counts,
        value,
        code_bits,
    })
}

struct Coordinates {
    rows: usize,
    value: Value,
    code_bits: u64,
}

fn encode_coordinates(coordinates: &Value, coordinate_bits: &Value) -> StoreResult<Coordinates> {
    let bits = num::integer(coordinate_bits, "coordinate_bits", 0, i64::from(MAX_BITS))? as u32;
    let rows = num::array(coordinates, "coordinates", MAX_K, 1)?;
    let mut values = Vec::with_capacity(rows.len());
    for row in rows {
        let row = num::array(row, "coordinate row", 128, 1)?;
        values.push(
            row.iter()
                .map(|x| num::rational(x, "coordinate"))
                .collect::<StoreResult<Vec<Q>>>()?,
        );
    }
    let dimension = values[0].len();
    let (zero, one) = (Q::zero(), Q::one());
    if values.iter().any(|row| row.len() != dimension)
        || values.iter().flatten().any(|x| *x < zero || *x > one)
    {
        return Err(invalid("coordinates must be rectangular and in [0, 1]"));
    }
    let bins: u128 = 1 << bits;
    let scale = Q::from_integer(BigInt::from(bins));
    let mut indices = Vec::with_capacity(values.len());
    for row in &values {
        let mut out = Vec::with_capacity(row.len());
        for x in row {
            // 0 <= x * bins <= bins, so the floor fits.
            let index = num::floor(&(x * &scale))
                .to_u128()
                .ok_or_else(|| invalid("coordinate is out of range"))?;
            out.push(index.min(bins - 1));
        }
        indices.push(out);
    }
    let twice = BigInt::from(bins) * 2u32;
    let midpoints: Vec<Vec<Value>> = indices
        .iter()
        .map(|row| {
            row.iter()
                .map(|&i| qj(&Q::new(BigInt::from(2 * i + 1), twice.clone())))
                .collect()
        })
        .collect();
    let code_bits = (values.len() * dimension) as u64 * u64::from(bits);
    let value = json!({
        "indices": indices.iter().map(|row| row.iter().map(|&i| uj(i)).collect::<Vec<_>>()).collect::<Vec<_>>(),
        "midpoints": midpoints, "coordinate_error_bound": qj(&Q::new(BigInt::one(), twice)),
        "coordinate_code_bits": code_bits,
    });
    Ok(Coordinates {
        rows: values.len(),
        value,
        code_bits,
    })
}

fn arg<'a>(args: &'a Map<String, Value>, key: &str) -> StoreResult<&'a Value> {
    args.get(key)
        .ok_or_else(|| invalid(format!("missing required argument: {key}")))
}

pub(crate) fn run(operation: &str, args: &Value) -> StoreResult<Value> {
    let Some(args) = args.as_object() else {
        return Err(invalid("args must be an object"));
    };
    match operation {
        "masses" => {
            let (weights, mass_bits) = (arg(args, "weights")?, arg(args, "mass_bits")?);
            Ok(encode_masses(weights, mass_bits)?.value)
        }
        "unrank" => {
            let (total, parts, rank) =
                (arg(args, "total")?, arg(args, "parts")?, arg(args, "rank")?);
            let counts = unrank_composition(total, parts, rank)?;
            Ok(json!({"counts": counts.into_iter().map(uj).collect::<Vec<_>>()}))
        }
        "coordinates" => {
            let (coordinates, bits) = (arg(args, "coordinates")?, arg(args, "coordinate_bits")?);
            Ok(encode_coordinates(coordinates, bits)?.value)
        }
        "encode" => {
            let masses = encode_masses(arg(args, "weights")?, arg(args, "mass_bits")?)?;
            let location =
                encode_coordinates(arg(args, "coordinates")?, arg(args, "coordinate_bits")?)?;
            if masses.counts.len() != location.rows {
                return Err(invalid("weights and coordinates must have equal length"));
            }
            let total = masses.code_bits + location.code_bits;
            Ok(json!({"mass": masses.value, "location": location.value, "total_code_bits": total}))
        }
        _ => Err(invalid("unknown operation")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rank_inverts_unrank_at_the_limits() {
        let total = 1u128 << 64;
        for parts in [1u32, 2, 3, 17, 128] {
            let count = composition_count(total, parts);
            for rank in [
                BigUint::zero(),
                BigUint::one(),
                &count / 3u32,
                &count - 1u32,
            ]
            .into_iter()
            .filter(|r| r < &count)
            {
                let counts =
                    unrank_composition(&uj(total), &json!(parts), &uj(rank.clone())).unwrap();
                assert_eq!(counts.len(), parts as usize);
                assert_eq!(counts.iter().sum::<u128>(), total);
                assert_eq!(rank_composition(&counts), rank);
            }
            let err = unrank_composition(&uj(total), &json!(parts), &uj(count)).unwrap_err();
            assert_eq!(
                err.message,
                "rank must be an integer in the composition range"
            );
        }
        let err = run("encode", &json!({"weights": ["1"], "mass_bits": 0})).unwrap_err();
        assert_eq!(err.message, "missing required argument: coordinates");
    }
}
