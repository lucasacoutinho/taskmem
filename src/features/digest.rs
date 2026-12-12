//! Canonical Python-compatible JSON and SHA-256 identities.

use crate::domain::{StoreError, StoreResult};
use std::fmt::Write;

/// Serialize a JSON value as UTF-8 with Python's canonical separators and number spelling.
pub fn canonical_json(value: &serde_json::Value) -> StoreResult<String> {
    let mut out = String::new();
    write_canonical_json(value, &mut out)?;
    Ok(out)
}

fn write_number(number: &serde_json::Number, out: &mut String) -> StoreResult<()> {
    let raw = number.as_str();
    if !raw.contains(['.', 'e', 'E'])
        && raw
            .trim_start_matches('-')
            .bytes()
            .all(|c| c.is_ascii_digit())
    {
        out.push_str(if raw == "-0" { "0" } else { raw });
        return Ok(());
    }
    let f = number
        .as_f64()
        .filter(|v| v.is_finite())
        .ok_or_else(|| StoreError::invalid("Out of range float values are not JSON compliant"))?;
    if f.is_sign_negative() {
        out.push('-');
    }
    if f == 0.0 {
        out.push_str("0.0");
        return Ok(());
    }
    // serde_json uses Ryū for the shortest round-tripping significand.
    // Python chooses fixed notation for decimal exponents -4 through 15.
    let shortest = serde_json::Number::from_f64(f.abs())
        .ok_or_else(|| StoreError::invalid("expected finite float"))?;
    let (mantissa, exponent) = shortest
        .as_str()
        .split_once(['e', 'E'])
        .unwrap_or((shortest.as_str(), "0"));
    let digits = mantissa.replace('.', "");
    let significant = digits.trim_start_matches('0');
    let decimal = mantissa.find('.').unwrap_or(mantissa.len()) as i32
        - (digits.len() - significant.len()) as i32
        + exponent
            .parse::<i32>()
            .map_err(|_| StoreError::invalid("invalid decimal exponent"))?;
    let digits = significant.trim_end_matches('0');
    if !(-3..=16).contains(&decimal) {
        let (first, rest) = digits.split_at(1);
        out.push_str(first);
        if !rest.is_empty() {
            out.push('.');
            out.push_str(rest);
        }
        write!(out, "e{:+03}", decimal - 1)
            .map_err(|_| StoreError::invalid("formatting exponent"))?;
    } else if decimal <= 0 {
        out.push_str("0.");
        out.extend(std::iter::repeat_n('0', (-decimal) as usize));
        out.push_str(digits);
    } else if decimal as usize >= digits.len() {
        out.push_str(digits);
        out.extend(std::iter::repeat_n('0', decimal as usize - digits.len()));
        out.push_str(".0");
    } else {
        let (whole, fraction) = digits.split_at(decimal as usize);
        out.push_str(whole);
        out.push('.');
        out.push_str(fraction);
    }
    Ok(())
}

fn write_canonical_json(value: &serde_json::Value, out: &mut String) -> StoreResult<()> {
    use serde_json::Value;
    match value {
        Value::Null => out.push_str("null"),
        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Value::Number(n) => write_number(n, out)?,
        Value::String(s) => {
            out.push_str(&serde_json::to_string(s)?);
        }
        Value::Array(arr) => {
            out.push('[');
            for (i, item) in arr.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_canonical_json(item, out)?;
            }
            out.push(']');
        }
        Value::Object(map) => {
            out.push('{');
            let mut entries: Vec<_> = map.iter().collect();
            entries.sort_unstable_by_key(|(k, _)| *k);
            for (i, (k, v)) in entries.into_iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push_str(&serde_json::to_string(k)?);
                out.push(':');
                write_canonical_json(v, out)?;
            }
            out.push('}');
        }
    }
    Ok(())
}

/// Return SHA-256 in lowercase hexadecimal.
pub fn sha256_hex(bytes: &[u8]) -> String {
    use sha2::{Digest, Sha256};
    let mut h = Sha256::new();
    h.update(bytes);
    hex::encode(h.finalize())
}

/// Hash the canonical UTF-8 representation.
pub fn json_digest(value: &serde_json::Value) -> StoreResult<String> {
    let canonical = canonical_json(value)?;
    Ok(sha256_hex(canonical.as_bytes()))
}

/// Encode arbitrary bytes as lowercase hexadecimal.
pub fn hex_lower(bytes: &[u8]) -> String {
    hex::encode(bytes)
}

/// Return true if `s` has exact length `len` and contains only lowercase ASCII hex digits.
pub(crate) fn is_lower_hex(s: &str, len: usize) -> bool {
    s.len() == len
        && s.bytes()
            .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
}

/// Append a JSON string literal with Python-compatible escapes.
pub(crate) fn write_json_string(out: &mut String, text: &str, ensure_ascii: bool) {
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c if !ensure_ascii || (' '..='~').contains(&c) => out.push(c),
            c => {
                let mut units = [0u16; 2];
                for unit in c.encode_utf16(&mut units) {
                    let _ = write!(out, "\\u{unit:04x}");
                }
            }
        }
    }
    out.push('"');
}
