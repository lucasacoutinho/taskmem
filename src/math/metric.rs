//! Binary64 arithmetic for lexical vectors, reranking, and metric index bounds.

use crate::domain::{StoreError, StoreResult};
use crate::features::{unicode::UnicodeVersion, vector::check_coordinates};
use num_bigint::{BigInt, BigUint};

/// Shewchuk partials with the half-even tie correction used by Python math.fsum.
/// An unrepresentable intermediate sum is signaled by a nonfinite return value.
pub fn fsum(values: &[f64]) -> f64 {
    let mut partials = Vec::<f64>::new();
    let mut special = 0.0;
    for &value in values {
        if !value.is_finite() {
            special += value;
            partials.clear();
            continue;
        }
        let mut x = value;
        partials.retain_mut(|partial| {
            let y = *partial;
            let (large, small) = if x.abs() >= y.abs() { (x, y) } else { (y, x) };
            x = large + small;
            *partial = small - (x - large);
            *partial != 0.0
        });
        if x != 0.0 {
            if !x.is_finite() {
                return x;
            }
            partials.push(x);
        }
    }
    if special != 0.0 {
        return special;
    }
    let mut high = partials.pop().unwrap_or(0.0);
    while let Some(next) = partials.pop() {
        let total = high + next;
        let low = next - (total - high);
        high = total;
        if low != 0.0 {
            if partials
                .last()
                .is_some_and(|p| p.is_sign_positive() == low.is_sign_positive())
            {
                let twice = low * 2.0;
                let rounded = high + twice;
                if rounded - high == twice {
                    high = rounded;
                }
            }
            break;
        }
    }
    high
}

fn power_of_two(exponent: i32) -> f64 {
    if exponent >= -1022 {
        f64::from_bits(((exponent + 1023) as u64) << 52)
    } else {
        f64::from_bits(1 << (exponent + 1074))
    }
}

/// CPython 3.13's scaled vector norm with a double-length product and
/// differential square-root correction (Modules/mathmodule.c, vector_norm).
pub(crate) fn vector_norm(values: &[f64]) -> f64 {
    let max = values.iter().fold(0.0_f64, |m, x| m.max(x.abs()));
    if max.is_infinite() {
        return max;
    }
    if values.iter().any(|x| x.is_nan()) {
        return f64::NAN;
    }
    if max == 0.0 || values.len() == 1 {
        return max;
    }
    let bits = max.to_bits();
    let biased = (bits >> 52) as i32;
    let exponent = if biased == 0 {
        -1010 - bits.leading_zeros() as i32
    } else {
        biased - 1022
    };
    if exponent < -1023 {
        let normal: Vec<_> = values.iter().map(|v| v / f64::MIN_POSITIVE).collect();
        return f64::MIN_POSITIVE * vector_norm(&normal);
    }
    let scale = power_of_two(-exponent);
    let mut sum = 1.0;
    let mut product_error = 0.0;
    let mut addition_error = 0.0;
    let mut add_product = |a: f64, b: f64| {
        let product = a * b;
        product_error += a.mul_add(b, -product);
        let total = sum + product;
        addition_error += product - (total - sum);
        sum = total;
        (sum - 1.0) + (product_error + addition_error)
    };
    let mut square = 0.0;
    for x in values {
        let scaled = x * scale;
        square = add_product(scaled, scaled);
    }
    let h = square.sqrt();
    let residual = add_product(-h, h);
    (h + residual / (2.0 * h)) / scale
}

fn check_pair(a: &[f64], b: &[f64]) -> StoreResult<()> {
    check_coordinates(a, None)?;
    check_coordinates(b, Some(a.len()))
}

/// Match Python math.dist, including scaled norms of very large and subnormal inputs.
pub fn euclidean_distance(a: &[f64], b: &[f64]) -> StoreResult<f64> {
    check_pair(a, b)?;
    let deltas: Vec<_> = a.iter().zip(b).map(|(x, y)| x - y).collect();
    let d = vector_norm(&deltas);
    if !d.is_finite() {
        return Err(StoreError::invalid(
            "distance exceeds the supported floating-point range",
        ));
    }
    Ok(d)
}

/// Sum rounded binary64 squared differences with math.fsum semantics.
pub fn squared_distance(a: &[f64], b: &[f64]) -> StoreResult<f64> {
    check_pair(a, b)?;
    let squares: Vec<_> = a
        .iter()
        .zip(b)
        .map(|(x, y)| {
            let d = x - y;
            d * d
        })
        .collect();
    let d = fsum(&squares);
    if !d.is_finite() {
        return Err(StoreError::invalid(
            "squared distance exceeds the floating-point range",
        ));
    }
    Ok(d)
}

// Every finite binary64 is an exact integer multiple of 2^-1074. In this
// coordinate system equality and ordering of squared radii require no roots.
fn dyadic_units(x: f64) -> BigInt {
    let bits = x.abs().to_bits();
    let exponent = (bits >> 52) as usize;
    let mantissa = bits & ((1 << 52) - 1);
    let units = if exponent == 0 {
        BigInt::from(mantissa)
    } else {
        BigInt::from(mantissa | (1 << 52)) << (exponent - 1)
    };
    if x.is_sign_negative() { -units } else { units }
}

fn square_units(x: f64) -> BigUint {
    let n = dyadic_units(x);
    n.magnitude() * n.magnitude()
}

/// Preserve the legacy outward step when it encloses all members, otherwise
/// return the least finite binary64 whose exact square covers the cluster.
pub fn covering_radius_enclosing<T: AsRef<[f64]>>(
    midpoint: &[f64],
    members: &[T],
) -> StoreResult<f64> {
    check_coordinates(midpoint, None)?;
    let center: Vec<_> = midpoint.iter().copied().map(dyadic_units).collect();
    let mut farthest = 0.0_f64;
    let mut maximum = BigUint::default();
    for member in members {
        let member = member.as_ref();
        check_coordinates(member, Some(center.len()))?;
        let mut exact = BigUint::default();
        let mut deltas = Vec::with_capacity(center.len());
        for ((&x, &y), cy) in member.iter().zip(midpoint).zip(&center) {
            deltas.push(x - y);
            if x != y {
                let diff = dyadic_units(x) - cy;
                exact += diff.magnitude() * diff.magnitude();
            }
        }
        maximum = maximum.max(exact);
        farthest = farthest.max(vector_norm(&deltas));
    }
    if maximum == BigUint::default() {
        return Ok(0.0);
    }
    let mut radius = farthest.next_up().min(f64::MAX);
    while square_units(radius) < maximum {
        radius = radius.next_up();
        if !radius.is_finite() {
            return Err(StoreError::invalid(
                "covering radius exceeds the floating-point range",
            ));
        }
    }
    Ok(radius)
}

/// Return the ordered dot-product sum, before the caller's similarity clamp.
pub fn hybrid_sum_for_version(a: &[f64], b: &[f64], version: UnicodeVersion) -> StoreResult<f64> {
    check_pair(a, b)?;
    let mut sum = 0.0_f64;
    let mut correction = 0.0;
    let compensated = !matches!(version, UnicodeVersion::V13_0 | UnicodeVersion::V14_0);
    for (&x, &y) in a.iter().zip(b) {
        let term = x * y;
        let next = sum + term;
        if compensated {
            correction += if sum.abs() >= term.abs() {
                (sum - next) + term
            } else {
                (term - next) + sum
            };
        }
        sum = next;
    }
    if correction != 0.0 && correction.is_finite() {
        sum += correction;
    }
    Ok(sum)
}

/// Dot-product sum for a new store.
pub fn hybrid_sum(a: &[f64], b: &[f64]) -> StoreResult<f64> {
    hybrid_sum_for_version(a, b, UnicodeVersion::DEFAULT)
}

mod filter;
pub use filter::filter_rows_le;
