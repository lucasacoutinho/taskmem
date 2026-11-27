use super::args::Input;
use crate::domain::{
    Claim, StoreError, StoreResult,
    evidence::{MAX_QUERY_ITEMS, validate_key},
};
use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive};
use serde_json::{Number, Value};
use std::{
    fs,
    io::{self, IsTerminal, Read},
    path::{Path, PathBuf},
};

pub(super) fn expand_home(path: &Path) -> StoreResult<PathBuf> {
    if let Ok(relative) = path.strip_prefix("~") {
        return Ok(std::env::home_dir()
            .ok_or_else(|| StoreError::invalid("could not resolve home directory"))?
            .join(relative));
    }
    let mut components = path.components();
    if let Some(std::path::Component::Normal(first)) = components.next()
        && let Some(user) = first.to_str().and_then(|s| s.strip_prefix('~'))
    {
        #[cfg(unix)]
        if let Ok(records) = fs::read_to_string("/etc/passwd") {
            for record in records.lines() {
                let mut fields = record.split(':');
                if fields.next() == Some(user)
                    && let Some(base) = fields.nth(4)
                {
                    return Ok(Path::new(base).join(components.as_path()));
                }
            }
        }
        #[cfg(not(unix))]
        let _ = user;
        return Err(StoreError::internal("Could not determine home directory."));
    }
    Ok(path.to_owned())
}

// Unicode 15.1 General_Category=Nd, decimal value zero for each ten-digit run.
const DECIMAL_ZERO: &[u32] = &[
    0x30, 0x660, 0x6f0, 0x7c0, 0x966, 0x9e6, 0xa66, 0xae6, 0xb66, 0xbe6, 0xc66, 0xce6, 0xd66,
    0xde6, 0xe50, 0xed0, 0xf20, 0x1040, 0x1090, 0x17e0, 0x1810, 0x1946, 0x19d0, 0x1a80, 0x1a90,
    0x1b50, 0x1bb0, 0x1c40, 0x1c50, 0xa620, 0xa8d0, 0xa900, 0xa9d0, 0xa9f0, 0xaa50, 0xabf0, 0xff10,
    0x104a0, 0x10d30, 0x11066, 0x110f0, 0x11136, 0x111d0, 0x112f0, 0x11450, 0x114d0, 0x11650,
    0x116c0, 0x11730, 0x118e0, 0x11950, 0x11c50, 0x11d50, 0x11da0, 0x11f50, 0x16a60, 0x16ac0,
    0x16b50, 0x1d7ce, 0x1d7d8, 0x1d7e2, 0x1d7ec, 0x1d7f6, 0x1e140, 0x1e2f0, 0x1e4f0, 0x1e950,
    0x1fbf0,
];

pub(super) fn decimal(c: char) -> Option<u8> {
    let cp = u32::from(c);
    let i = DECIMAL_ZERO
        .partition_point(|&zero| zero <= cp)
        .checked_sub(1)?;
    let value = cp - DECIMAL_ZERO[i];
    (value < 10).then_some(value as u8)
}

fn ascii_decimals(s: &str) -> std::borrow::Cow<'_, str> {
    if s.is_ascii() {
        return s.into();
    }
    s.chars()
        .map(|c| decimal(c).map_or(c, |n| char::from(b'0' + n)))
        .collect()
}

fn numeric_separators(s: &str) -> bool {
    s.as_bytes().iter().enumerate().all(|(i, &b)| {
        b != b'_'
            || (i > 0
                && s.as_bytes()[i - 1].is_ascii_digit()
                && s.as_bytes().get(i + 1).is_some_and(u8::is_ascii_digit))
    })
}

// argparse accepts arbitrary-size decimal integers. Check storage widths only
// when the command actually needs the value, after its payload and store open.
#[derive(Clone, Debug)]
pub(super) struct CliInteger(BigInt);

impl CliInteger {
    pub fn bounded(self, name: &str, high: i64) -> StoreResult<i64> {
        self.0
            .to_i64()
            .filter(|v| (0..=high).contains(v))
            .ok_or_else(|| {
                StoreError::invalid(format!("{name} must be an integer between 0 and {high}"))
            })
    }

    pub fn source(self, name: &str) -> StoreResult<i64> {
        self.bounded(name, i64::MAX)
    }

    pub fn revision(self) -> StoreResult<i64> {
        self.0.to_i64().ok_or_else(|| {
            StoreError::invalid("revision must be null or an integer between -1 and 2**63-1")
        })
    }

    pub fn json(self) -> StoreResult<Value> {
        Ok(serde_json::from_str(&self.0.to_string())?)
    }
}

fn integer(s: &str) -> Result<CliInteger, &'static str> {
    let s = ascii_decimals(s.trim());
    if !numeric_separators(&s) || s.bytes().filter(u8::is_ascii_digit).count() > 4300 {
        return Err("must be an integer");
    }
    s.replace('_', "")
        .parse()
        .map(CliInteger)
        .map_err(|_| "must be an integer")
}
pub(super) fn max_reads(s: &str) -> Result<i64, &'static str> {
    Ok(sequence(s)?.0.to_i64().unwrap_or(i64::MAX))
}
pub(super) fn seed(s: &str) -> Result<CliInteger, String> {
    integer(s).map_err(|_| format!("invalid int value: '{s}'"))
}
pub(super) fn sequence(s: &str) -> Result<CliInteger, &'static str> {
    let n = integer(s.strip_prefix('#').unwrap_or(s))?;
    if n.0.is_negative() {
        Err("must be a zero-based, nonnegative sequence number")
    } else {
        Ok(n)
    }
}
pub(super) fn revision(s: &str) -> Result<CliInteger, &'static str> {
    let n = integer(s)?;
    if n.0 < (-1).into() {
        Err("revision must be -1 (empty history) or a nonnegative source sequence")
    } else {
        Ok(n)
    }
}
pub(super) fn positive(s: &str) -> Result<usize, &'static str> {
    let n = integer(s)?;
    if !n.0.is_positive() {
        Err("must be greater than zero")
    } else {
        Ok(usize::try_from(n.0.to_i64().unwrap_or(i64::MAX)).unwrap_or(usize::MAX))
    }
}
pub(super) fn budget_chars(s: &str) -> Result<usize, &'static str> {
    integer(s)?
        .0
        .to_usize()
        .filter(|&n| n <= 100_000)
        .ok_or("character budget must be between 0 and 100000")
}

const ISO_ERROR: &str = "use Unix seconds or ISO-8601 with a timezone, e.g. 2026-11-15T12:00:00Z";
fn digits(s: &str) -> Option<i64> {
    s.bytes()
        .all(|b| b.is_ascii_digit())
        .then(|| s.parse().ok())
        .flatten()
}
fn calendar_day(year: i64, month: i64, day: i64) -> Option<i64> {
    let leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
    let length = match month {
        2 => 28 + i64::from(leap),
        4 | 6 | 9 | 11 => 30,
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        _ => return None,
    };
    if !(1..=9999).contains(&year) || !(1..=length).contains(&day) {
        return None;
    }
    // Days from civil, with March as the first month and the Unix epoch as origin.
    let y = year - i64::from(month <= 2);
    let m = if month <= 2 { month + 9 } else { month - 3 };
    Some(365 * y + y / 4 - y / 100 + y / 400 + (153 * m + 2) / 5 + day - 1 - 719468)
}

fn clock_micros(s: &str, offset: bool) -> Option<i64> {
    let (whole, fraction) = s
        .split_once(['.', ','])
        .map_or((s, None), |(w, f)| (w, Some(f)));
    let mut hms = [0; 3];
    let parts: Vec<&str> = if whole.contains(':') {
        whole.split(':').collect()
    } else {
        if !whole.is_ascii() || !whole.len().is_multiple_of(2) {
            return None;
        }
        (0..whole.len())
            .step_by(2)
            .map(|i| &whole[i..i + 2])
            .collect()
    };
    if !(1..=3).contains(&parts.len()) {
        return None;
    }
    for (index, part) in parts.iter().enumerate() {
        if part.len() != 2 {
            return None;
        }
        hms[index] = digits(part)?;
    }
    if !offset && (hms[0] >= 24 || hms[1] >= 60 || hms[2] >= 60) {
        return None;
    }
    let sub = if let Some(f) = fraction {
        if f.is_empty() || !f.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let count = f.len().min(6);
        digits(&f[..count])? * 10i64.pow(6 - count as u32)
    } else {
        0
    };
    let seconds = hms[0] * 3600 + hms[1] * 60 + hms[2];
    let micros = if offset && seconds == 0 {
        0
    } else {
        seconds * 1_000_000 + sub
    };
    (micros < 86_400_000_000).then_some(micros)
}

fn iso_time(s: &str) -> Result<f64, &'static str> {
    let extended = s.as_bytes().get(4) == Some(&b'-');
    let week = s.as_bytes().get(if extended { 5 } else { 4 }) == Some(&b'W');
    let size = if week {
        if extended { 8 } else { 7 }
    } else if extended {
        10
    } else {
        8
    };
    let date = s.get(..size).ok_or(ISO_ERROR)?;
    let year = digits(date.get(..4).ok_or(ISO_ERROR)?).ok_or(ISO_ERROR)?;
    let mut rest = &s[size..];
    let days = if week {
        let w = digits(date.get(size - 2..).ok_or(ISO_ERROR)?)
            .filter(|w| (1..=53).contains(w))
            .ok_or(ISO_ERROR)?;
        let day = if extended && rest.starts_with('-')
            || !extended && rest.starts_with(|c: char| c.is_ascii_digit())
        {
            let offset = usize::from(extended);
            let d = digits(rest.get(offset..offset + 1).ok_or(ISO_ERROR)?)
                .filter(|d| (1..=7).contains(d))
                .ok_or(ISO_ERROR)?;
            rest = &rest[offset + 1..];
            d
        } else {
            1
        };
        let jan4 = calendar_day(year, 1, 4).ok_or(ISO_ERROR)?;
        let monday = jan4 - (jan4 + 3).rem_euclid(7);
        let result = monday + 7 * (w - 1) + day - 1;
        if w == 53 && monday + 7 * 52 + 3 > calendar_day(year, 12, 31).ok_or(ISO_ERROR)? {
            return Err(ISO_ERROR);
        }
        result
    } else {
        if extended && date.as_bytes().get(7) != Some(&b'-') {
            return Err(ISO_ERROR);
        }
        let m = if extended { 5 } else { 4 };
        calendar_day(
            year,
            digits(date.get(m..m + 2).ok_or(ISO_ERROR)?).ok_or(ISO_ERROR)?,
            digits(date.get(size - 2..).ok_or(ISO_ERROR)?).ok_or(ISO_ERROR)?,
        )
        .ok_or(ISO_ERROR)?
    };
    let missing = "ISO-8601 event time must include a timezone";
    let sep = rest.chars().next().ok_or(missing)?;
    let time = &rest[sep.len_utf8()..];
    let (hms, offset) = if let Some(hms) = time.strip_suffix('Z') {
        (hms, 0)
    } else if let Some(pos) = time.find(['+', '-']) {
        let delta = clock_micros(&time[pos + 1..], true).ok_or(ISO_ERROR)?;
        (
            &time[..pos],
            if time.as_bytes()[pos] == b'+' {
                delta
            } else {
                -delta
            },
        )
    } else {
        clock_micros(time, false).ok_or(ISO_ERROR)?;
        return Err(missing);
    };
    let micros = days * 86_400_000_000 + clock_micros(hms, false).ok_or(ISO_ERROR)? - offset;
    Ok((micros / 1_000_000) as f64 + (micros % 1_000_000) as f64 / 1e6)
}

pub(super) fn event_time(s: &str) -> Result<Number, &'static str> {
    let s = s.trim();
    let digits = ascii_decimals(s);
    let numeric = numeric_separators(&digits)
        .then(|| digits.replace('_', "").parse::<f64>().ok())
        .flatten();
    let n = match numeric {
        Some(n) => n,
        None => iso_time(s)?,
    };
    Number::from_f64(n).ok_or("event time must be finite")
}

pub(super) fn file_error(err: io::Error, path: &Path) -> StoreError {
    path_diagnostic(StoreError::from(err), path)
}
pub(super) fn path_diagnostic(mut result: StoreError, path: &Path) -> StoreError {
    if let Some((msg, number)) = result.message.rsplit_once(" (os error ") {
        let errno = number.trim_end_matches(')');
        result.message = format!("[Errno {errno}] {msg}: '{}'", path.display());
    }
    result
}

fn utf8(bytes: Vec<u8>) -> StoreResult<String> {
    String::from_utf8(bytes).map_err(|error| {
        let invalid = error.utf8_error();
        let start = invalid.valid_up_to();
        let bytes = error.as_bytes();
        let first = bytes[start];
        let length = invalid.error_len().unwrap_or(bytes.len() - start);
        let region = if length == 1 {
            format!("byte 0x{first:02x} in position {start}")
        } else {
            format!("bytes in position {start}-{}", start + length - 1)
        };
        let reason = if invalid.error_len().is_none() {
            "unexpected end of data"
        } else if (0xc2..=0xf4).contains(&first) {
            "invalid continuation byte"
        } else {
            "invalid start byte"
        };
        StoreError::new(
            crate::domain::ErrorClass::Invalid,
            "UnicodeDecodeError",
            format!("'utf-8' codec can't decode {region}: {reason}"),
        )
    })
}

impl Input {
    pub fn text(self, inline: Option<String>, name: &str) -> StoreResult<String> {
        self.read(inline, name, None)
    }
    pub fn read(
        self,
        inline: Option<String>,
        name: &str,
        option: Option<String>,
    ) -> StoreResult<String> {
        let supplied = [
            inline.is_some(),
            option.is_some(),
            self.file.is_some(),
            self.stdin,
        ];
        if supplied.into_iter().filter(|&x| x).count() > 1 {
            let alias = if name == "summary" { ", --summary" } else { "" };
            return Err(StoreError::invalid(format!(
                "supply {name} once: positional text{alias}, --file, or --stdin"
            )));
        }
        let text = if let Some(s) = inline.or(option) {
            s
        } else if let Some(path) = self.file.as_deref().filter(|p| *p != Path::new("-")) {
            let path = expand_home(path)?;
            utf8(fs::read(&path).map_err(|err| file_error(err, &path))?)?
                .replace("\r\n", "\n")
                .replace('\r', "\n")
        } else if self.stdin || self.file.is_some() || !io::stdin().is_terminal() {
            let mut buf = Vec::new();
            io::stdin().read_to_end(&mut buf)?;
            utf8(buf)?
        } else {
            return Err(StoreError::invalid(format!(
                "{name} is required; use positional text, --file PATH, or --stdin"
            )));
        };
        if text.chars().all(crate::harness::profile::is_py_space) {
            return Err(StoreError::invalid(format!("{name} must not be empty")));
        }
        Ok(text)
    }
    pub fn json(self, inline: Option<String>, name: &str) -> StoreResult<Value> {
        let text = self.text(inline, name)?;
        super::json::parse(&text)
    }
}

pub(super) fn claims(value: &Value) -> StoreResult<Vec<Claim>> {
    let items = value
        .as_array()
        .filter(|a| a.len() <= MAX_QUERY_ITEMS)
        .ok_or_else(|| StoreError::invalid("claims must be a list of at most 128 objects"))?;
    items
        .iter()
        .map(|item| {
            let obj = item
                .as_object()
                .filter(|o| {
                    o.len() == 2
                        && o.contains_key("key")
                        && (o.contains_key("equals") || o.contains_key("exists"))
                })
                .ok_or_else(|| {
                    StoreError::invalid(
                        "Each claim must contain exactly key and either equals or exists",
                    )
                })?;
            let key = obj["key"].as_str().unwrap_or_default();
            validate_key(key)?;
            Ok(if let Some(v) = obj.get("equals") {
                Claim::Equals {
                    key: key.to_owned(),
                    equals: v
                        .as_str()
                        .ok_or_else(|| {
                            StoreError::invalid(
                                "equals must be text up to 64000 characters, without NUL",
                            )
                        })?
                        .to_owned(),
                }
            } else {
                Claim::Exists {
                    key: key.to_owned(),
                    exists: obj["exists"]
                        .as_bool()
                        .ok_or_else(|| StoreError::invalid("exists must be a boolean"))?,
                }
            })
        })
        .collect()
}
