//! Checked JSON inputs and exact arithmetic shared by the theory families.
//!
//! Mirrors `taskmem/theory_numbers.py`: argument validation, Python-compatible
//! rational parsing and formatting, and correctly rounded float conversions.

use num_bigint::{BigInt, BigUint, Sign};
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde_json::{Number, Value};

use crate::domain::{StoreError, StoreResult};

pub(crate) type Q = BigRational;

/// Marker prefix for a Python `KeyError`; the dispatcher rewrites it to
/// `"{family}.{operation} needs field {repr}"`.
pub(crate) const MISSING_FIELD: &str = "\u{0}missing-field:";

pub(crate) fn invalid(message: impl Into<String>) -> StoreError {
    StoreError::invalid(message)
}

/// A Python `KeyError` whose argument has the given Python `repr`.
pub(crate) fn missing_repr(repr: impl Into<String>) -> StoreError {
    StoreError::invalid(format!("{MISSING_FIELD}{}", repr.into()))
}

/// A Python `KeyError` for a string key.
pub(crate) fn missing(key: &str) -> StoreError {
    missing_repr(py_repr_str(key))
}

/// `obj[key]` for a JSON object; a missing key is a Python `KeyError`.
pub(crate) fn need<'a>(obj: &'a Value, key: &str) -> StoreResult<&'a Value> {
    match obj {
        Value::Object(map) => map.get(key).ok_or_else(|| missing(key)),
        _ => Err(invalid(format!(
            "expected a JSON object containing {}",
            py_repr_str(key)
        ))),
    }
}

/// `obj.get(key)` treating JSON null like an absent key only when `null_is_absent`.
pub(crate) fn get<'a>(obj: &'a Value, key: &str) -> Option<&'a Value> {
    obj.as_object().and_then(|m| m.get(key))
}

// ---------------------------------------------------------------------------
// Python type tests on JSON values (as produced by `json.loads`).

/// `type(v) is int`: a JSON number without fraction or exponent (bools excluded).
pub(crate) fn py_int(value: &Value) -> Option<BigInt> {
    match value {
        Value::Number(n) => {
            let text = n.to_string();
            if text.bytes().any(|b| matches!(b, b'.' | b'e' | b'E')) {
                None
            } else {
                text.parse::<BigInt>().ok()
            }
        }
        _ => None,
    }
}

/// `type(v) is float` (JSON number with fraction or exponent).
pub(crate) fn py_float(value: &Value) -> Option<f64> {
    match value {
        Value::Number(n) => {
            let text = n.to_string();
            if text.bytes().any(|b| matches!(b, b'.' | b'e' | b'E')) {
                // Python's float() parse is correctly rounded, as is Rust's.
                text.parse::<f64>().ok()
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(crate) fn bit_length(value: &BigInt) -> u64 {
    value.magnitude().bits()
}

// ---------------------------------------------------------------------------
// theory_numbers.py

/// `(symbols**length - 1) // (symbols - 1)`
pub(crate) fn shorter_word_count(symbols: &BigInt, length: u32) -> BigInt {
    (num_traits::pow(symbols.clone(), length as usize) - 1) / (symbols - 1)
}

/// `integer(value, name, minimum, maximum)` with i64 bounds.
pub(crate) fn integer(value: &Value, name: &str, minimum: i64, maximum: i64) -> StoreResult<i64> {
    match py_int(value).and_then(|v| v.to_i64()) {
        Some(v) if minimum <= v && v <= maximum => Ok(v),
        _ => Err(invalid(format!(
            "{name} must be an integer in [{minimum}, {maximum}]"
        ))),
    }
}

/// `integer` with arbitrary-precision bounds.
pub(crate) fn integer_big(
    value: &Value,
    name: &str,
    minimum: &BigInt,
    maximum: &BigInt,
) -> StoreResult<BigInt> {
    match py_int(value) {
        Some(v) if minimum <= &v && &v <= maximum => Ok(v),
        _ => Err(invalid(format!(
            "{name} must be an integer in [{minimum}, {maximum}]"
        ))),
    }
}

fn rational_text_ok(text: &str) -> bool {
    // [+-]?(?:[0-9]+(?:/[0-9]+|\.[0-9]+)?|\.[0-9]+)
    let b = text.as_bytes();
    let mut i = 0;
    if i < b.len() && (b[i] == b'+' || b[i] == b'-') {
        i += 1;
    }
    let digits = |i: &mut usize| {
        let start = *i;
        while *i < b.len() && b[*i].is_ascii_digit() {
            *i += 1;
        }
        *i > start
    };
    if i < b.len() && b[i] == b'.' {
        i += 1;
        return digits(&mut i) && i == b.len();
    }
    if !digits(&mut i) {
        return false;
    }
    if i == b.len() {
        return true;
    }
    if b[i] == b'/' || b[i] == b'.' {
        i += 1;
        return digits(&mut i) && i == b.len();
    }
    false
}

/// Parse a string already accepted by `rational_text_ok` (Python `Fraction(str)`).
fn parse_fraction_text(text: &str) -> Option<Q> {
    let (negative, body) = match text.as_bytes()[0] {
        b'-' => (true, &text[1..]),
        b'+' => (false, &text[1..]),
        _ => (false, text),
    };
    let value = if let Some((n, d)) = body.split_once('/') {
        let d: BigInt = d.parse().ok()?;
        if d.is_zero() {
            return None;
        }
        Q::new(n.parse().ok()?, d)
    } else if let Some((whole, frac)) = body.split_once('.') {
        let digits = format!("{whole}{frac}");
        let n: BigInt = digits.parse().ok()?;
        Q::new(n, num_traits::pow(BigInt::from(10), frac.len()))
    } else {
        Q::from_integer(body.parse().ok()?)
    };
    Some(if negative { -value } else { value })
}

pub(crate) fn rational_limits(
    value: &Value,
    name: &str,
    max_chars: usize,
    max_int_bits: u64,
) -> StoreResult<Q> {
    if let Some(v) = py_int(value)
        && bit_length(&v) <= max_int_bits
    {
        return Ok(Q::from_integer(v));
    }
    if let Value::String(s) = value
        && s.chars().count() <= max_chars
        && rational_text_ok(s)
        && let Some(q) = parse_fraction_text(s)
    {
        return Ok(q);
    }
    Err(invalid(format!(
        "{name} must be an integer or a finite decimal or fraction string"
    )))
}

/// `rational(value, name)`
pub(crate) fn rational(value: &Value, name: &str) -> StoreResult<Q> {
    rational_limits(value, name, 256, 2048)
}

/// `array(value, name, maximum, minimum)`
pub(crate) fn array<'a>(
    value: &'a Value,
    name: &str,
    maximum: usize,
    minimum: usize,
) -> StoreResult<&'a Vec<Value>> {
    match value {
        Value::Array(items) if minimum <= items.len() && items.len() <= maximum => Ok(items),
        _ => Err(invalid(format!(
            "{name} must be an array with {minimum} to {maximum} entries"
        ))),
    }
}

/// `vector(value, name, maximum, minimum)`
pub(crate) fn vector(
    value: &Value,
    name: &str,
    maximum: usize,
    minimum: usize,
) -> StoreResult<Vec<Q>> {
    array(value, name, maximum, minimum)?
        .iter()
        .map(|x| rational(x, name))
        .collect()
}

/// `matrix(value, name, maximum)`
pub(crate) fn matrix(value: &Value, name: &str, maximum: usize) -> StoreResult<Vec<Vec<Q>>> {
    let rows = array(value, name, maximum, 1)?
        .iter()
        .map(|row| vector(row, name, maximum, 1))
        .collect::<StoreResult<Vec<_>>>()?;
    if rows.iter().any(|row| row.len() != rows[0].len()) {
        return Err(invalid(format!("{name} must be rectangular")));
    }
    Ok(rows)
}

pub(crate) fn ensure_nonnegative(v: Q, name: &str) -> StoreResult<Q> {
    if v.is_negative() {
        return Err(invalid(format!("{name} must be nonnegative")));
    }
    Ok(v)
}

pub(crate) fn nonnegative(value: &Value, name: &str) -> StoreResult<Q> {
    ensure_nonnegative(rational(value, name)?, name)
}

/// First index of a minimum in a non-empty slice.
pub(crate) fn first_min<T: Ord>(values: &[T]) -> usize {
    let mut best = 0;
    for (i, value) in values.iter().enumerate() {
        if value < &values[best] {
            best = i;
        }
    }
    best
}

/// `base ** exponent` for a reduced fraction (powers of coprime parts stay coprime).
pub(crate) fn q_power(base: &Q, exponent: usize) -> Q {
    Q::new_raw(
        num_traits::pow(base.numer().clone(), exponent),
        num_traits::pow(base.denom().clone(), exponent),
    )
}

// ---------------------------------------------------------------------------
// Output formatting.

/// `str(Fraction)`
pub(crate) fn frac_str(value: &Q) -> String {
    if value.denom().is_one() {
        value.numer().to_string()
    } else {
        format!("{}/{}", value.numer(), value.denom())
    }
}

/// A Fraction rendered by `json_numbers` (a JSON string).
pub(crate) fn qj(value: &Q) -> Value {
    Value::String(frac_str(value))
}

/// A Python int rendered as a JSON number of any size.
pub(crate) fn ij(value: &BigInt) -> Value {
    Value::Number(Number::from_string_unchecked(value.to_string()))
}

pub(crate) fn uj(value: impl Into<BigInt>) -> Value {
    ij(&value.into())
}

/// A Python float rendered by `json.dumps` (its `repr`). Non-finite values
/// have no JSON form and are rejected (`allow_nan=False`).
pub(crate) fn fj(value: f64) -> StoreResult<Value> {
    if !value.is_finite() {
        return Err(invalid("Out of range float values are not JSON compliant"));
    }
    Ok(Value::Number(Number::from_string_unchecked(py_float_repr(
        value,
    ))))
}

/// Python `repr(float)`.
pub(crate) fn py_float_repr(value: f64) -> String {
    if value.is_nan() {
        return "nan".into();
    }
    if value.is_infinite() {
        return if value > 0.0 {
            "inf".into()
        } else {
            "-inf".into()
        };
    }
    let (digits, exponent) = shortest_digits(value.abs());
    let sign = if value.is_sign_negative() { "-" } else { "" };
    let body = if (-4..16).contains(&exponent) {
        if exponent >= 0 {
            let point = exponent as usize + 1;
            if digits.len() <= point {
                format!("{}{}.0", digits, "0".repeat(point - digits.len()))
            } else {
                format!("{}.{}", &digits[..point], &digits[point..])
            }
        } else {
            format!("0.{}{}", "0".repeat((-exponent - 1) as usize), digits)
        }
    } else {
        let head = &digits[..1];
        let tail = &digits[1..];
        let mant = if tail.is_empty() {
            head.to_string()
        } else {
            format!("{head}.{tail}")
        };
        let esign = if exponent < 0 { '-' } else { '+' };
        format!("{mant}e{esign}{:02}", exponent.abs())
    };
    format!("{sign}{body}")
}

/// Shortest round-tripping significant digits and decimal exponent, choosing
/// among equally short candidates the one nearest the exact value (ties to
/// even), as CPython's `repr` does.
fn shortest_digits(value: f64) -> (String, i32) {
    let sci = format!("{:e}", value);
    let (mantissa, exponent) = sci.split_once('e').expect("scientific format");
    let exponent: i32 = exponent.parse().expect("exponent");
    let digits: String = mantissa.chars().filter(|c| *c != '.').collect();
    if value == 0.0 {
        return (digits, exponent);
    }
    let n = digits.len() as i32;
    // exact = value * 10**(n - 1 - exponent), rounded half-even to an integer.
    let bits = value.to_bits();
    let raw_exp = ((bits >> 52) & 0x7ff) as i32;
    let frac = bits & ((1u64 << 52) - 1);
    let (mant, e2) = if raw_exp == 0 {
        (frac, -1074)
    } else {
        (frac | (1u64 << 52), raw_exp - 1075)
    };
    let mut numer = BigInt::from(mant);
    let mut denom = BigInt::one();
    if e2 >= 0 {
        numer <<= e2 as u32
    } else {
        denom <<= (-e2) as u32
    }
    let scale = n - 1 - exponent;
    let ten = BigInt::from(10);
    if scale >= 0 {
        numer *= num_traits::pow(ten, scale as usize)
    } else {
        denom *= num_traits::pow(ten, (-scale) as usize)
    }
    let (quot, rem) = (&numer / &denom, &numer % &denom);
    let twice = &rem * 2;
    let rounded = if twice > denom || (twice == denom && (&quot % 2u32) == BigInt::one()) {
        quot + 1
    } else {
        quot
    };
    let candidate = rounded.to_string();
    if candidate.len() as i32 != n {
        return (digits, exponent);
    }
    let text = format!("{}.{}e{}", &candidate[..1], &candidate[1..], exponent);
    if text.parse::<f64>().ok() == Some(value) {
        let trimmed = candidate.trim_end_matches('0');
        (
            if trimmed.is_empty() {
                "0".into()
            } else {
                trimmed.to_string()
            },
            exponent,
        )
    } else {
        (digits, exponent)
    }
}

/// Python `repr(str)`.
pub(crate) fn py_repr_str(text: &str) -> String {
    let quote = if text.contains('\'') && !text.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut out = String::with_capacity(text.len() + 2);
    out.push(quote);
    for c in text.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            c if (c as u32) < 0x20 || (0x7f..=0xa0).contains(&(c as u32)) || c == '\u{ad}' => {
                out.push_str(&format!("\\x{:02x}", c as u32));
            }
            c if matches!(c as u32, 0x2028 | 0x2029 | 0xfeff | 0xd800..=0xdfff) => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push(quote);
    out
}

// ---------------------------------------------------------------------------
// Correctly rounded float conversions (CPython semantics).

fn pow2(exp: i32) -> f64 {
    debug_assert!((-1022..=1023).contains(&exp));
    f64::from_bits(((exp + 1023) as u64) << 52)
}

/// Correctly rounded `a / b` (round-half-even) for nonnegative integers,
/// matching CPython's `int.__truediv__`. `None` on overflow.
pub(crate) fn ratio_to_f64(a: &BigUint, b: &BigUint) -> Option<f64> {
    assert!(!b.is_zero(), "division by zero");
    if a.is_zero() {
        return Some(0.0);
    }
    let k = a.bits() as i64 - b.bits() as i64;
    let s = 55 - k;
    let (num, den) = if s >= 0 {
        (a << (s as u64), b.clone())
    } else {
        (a.clone(), b << ((-s) as u64))
    };
    let (q, r) = (&num / &den, &num % &den);
    let sticky = !r.is_zero();
    let q = q.to_u128().expect("quotient fits");
    let qb = 128 - q.leading_zeros() as i64;
    let top = qb - 1 - s; // binary exponent of the leading bit
    if top > 1023 {
        return None;
    }
    let drop = if top >= -1022 {
        qb - 53
    } else {
        qb - 53 + (-1022 - top)
    };
    let (mut mant, low_exp) = if drop <= 0 {
        (q << ((-drop) as u32), -s - (-drop))
    } else if drop >= 120 {
        (0, 0)
    } else {
        let mant = q >> drop;
        let rem = q & ((1u128 << drop) - 1);
        let half = 1u128 << (drop - 1);
        let up = rem > half || (rem == half && (sticky || mant & 1 == 1));
        (mant + up as u128, drop - s)
    };
    if mant == 0 {
        return Some(0.0);
    }
    // Normalize a carry into 2**53.
    let mut low_exp = low_exp as i32;
    while mant >= (1u128 << 53) && mant & 1 == 0 {
        mant >>= 1;
        low_exp += 1;
    }
    let mantf = mant as f64; // exact: at most 53 significant bits
    let result = if low_exp >= -1022 {
        if low_exp > 1023 {
            return None;
        }
        let v = mantf * pow2(low_exp.min(1023));
        if !v.is_finite() {
            return None;
        }
        v
    } else {
        mantf * pow2(low_exp + 1000) * pow2(-1000)
    };
    if !result.is_finite() {
        return None;
    }
    Some(result)
}

/// Python `float(Fraction)`.
pub(crate) fn q_to_f64(value: &Q) -> StoreResult<f64> {
    let magnitude = ratio_to_f64(value.numer().magnitude(), value.denom().magnitude())
        .ok_or_else(|| invalid("integer division result too large for a float"))?;
    Ok(if value.numer().sign() == Sign::Minus {
        -magnitude
    } else {
        magnitude
    })
}

/// Python `math.log2(int)` for a positive int, including ints beyond float range.
pub(crate) fn log2_int(value: &BigInt) -> StoreResult<f64> {
    if !value.is_positive() {
        return Err(invalid("math domain error"));
    }
    match ratio_to_f64(value.magnitude(), &BigUint::one()) {
        Some(x) => Ok(x.log2()),
        None => {
            // _PyLong_Frexp: value = m * 2**e with 0.5 <= m < 1 (m correctly rounded).
            let e = value.magnitude().bits() as i64;
            let shift = e - 60;
            let top = value.magnitude() >> (shift as u64);
            let sticky =
                !(value.magnitude() & ((BigUint::one() << (shift as u64)) - 1u32)).is_zero();
            let top = top.to_u64().unwrap() | sticky as u64;
            let m = ratio_to_f64(&BigUint::from(top), &(BigUint::one() << 60u32)).unwrap();
            Ok(m.log2() + (e as f64) * 2f64.log2())
        }
    }
}

/// Python `math.isqrt`.
pub(crate) fn isqrt(value: &BigInt) -> BigInt {
    value.sqrt()
}

/// `math.comb(n, k)` for small arguments.
pub(crate) fn comb(n: u64, k: u64) -> BigInt {
    if k > n {
        return BigInt::zero();
    }
    let k = k.min(n - k);
    let mut result = BigInt::one();
    for i in 0..k {
        result = result * BigInt::from(n - i) / BigInt::from(i + 1);
    }
    result
}

/// Python `math.floor(Fraction)` / `Fraction.__floor__`.
pub(crate) fn floor(value: &Q) -> BigInt {
    value.floor().to_integer()
}

/// Python `math.ceil(Fraction)`.
pub(crate) fn ceil(value: &Q) -> BigInt {
    value.ceil().to_integer()
}

/// Python floor division for ints.
pub(crate) fn floordiv(a: &BigInt, b: &BigInt) -> BigInt {
    let (q, r) = (a / b, a % b);
    if !r.is_zero() && (r.is_negative() != b.is_negative()) {
        q - 1
    } else {
        q
    }
}

/// Python `%` for ints (sign of divisor).
pub(crate) fn pymod(a: &BigInt, b: &BigInt) -> BigInt {
    let r = a % b;
    if !r.is_zero() && (r.is_negative() != b.is_negative()) {
        r + b
    } else {
        r
    }
}

pub(crate) fn q_int(value: i64) -> Q {
    Q::from_integer(BigInt::from(value))
}

pub(crate) fn q(numer: i64, denom: i64) -> Q {
    Q::new(BigInt::from(numer), BigInt::from(denom))
}

/// CPython 3.12 built-in `sum()` over floats (start 0): Neumaier-compensated.
/// Explicit `total += x` loops in the oracle stay naive and must not use this.
pub(crate) fn py_sum(values: impl IntoIterator<Item = f64>) -> f64 {
    let mut total = 0.0f64;
    let mut compensation = 0.0f64;
    for x in values {
        let t = total + x;
        if total.abs() >= x.abs() {
            compensation += (total - t) + x;
        } else {
            compensation += (x - t) + total;
        }
        total = t;
    }
    if compensation != 0.0 && compensation.is_finite() {
        total += compensation;
    }
    total
}
