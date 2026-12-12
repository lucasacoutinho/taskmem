//! Shared support for the `proof_correspondence` and `register_refinement` targets:
//! keyed-case checks and chunked checked-in fixtures.
//!
//! Each fixture is split at line boundaries into `STEM.N.jsonl` files of at most
//! `MAX_FIXTURE_BYTES`.
#![allow(dead_code)]

use std::collections::{HashMap, HashSet};
use std::fmt::Debug;
use std::hash::Hash;
use std::path::{Path, PathBuf};

use num_bigint::{BigInt, BigUint};
use serde_json::Value;

/// Size limit for one checked-in fixture file.
pub const MAX_FIXTURE_BYTES: usize = 64 * 1024;

/// Why a keyed case list differs from the expected sequence.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum KeyedError<K> {
    Duplicate {
        key: K,
        first: usize,
        second: usize,
    },
    Extra {
        key: K,
        position: usize,
    },
    Missing {
        key: K,
    },
    Misordered {
        position: usize,
        expected: K,
        found: K,
    },
}

/// Why a fixture was rejected.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Rejection<K> {
    /// A row does not have the shape the Lean executable prints.
    Malformed(String),
    /// The keyed cases are not exactly the expected sequence.
    Keyed(KeyedError<K>),
    /// Rust disagrees with a Lean value.
    Mismatch(String),
}

impl<K> From<KeyedError<K>> for Rejection<K> {
    fn from(error: KeyedError<K>) -> Self {
        Self::Keyed(error)
    }
}

/// Require `actual` to be exactly `expected`, in order, without repeats.
pub fn check_keyed<K: Eq + Hash + Clone + Debug>(
    expected: &[K],
    actual: &[K],
) -> Result<(), KeyedError<K>> {
    let wanted: HashSet<&K> = expected.iter().collect();
    assert_eq!(wanted.len(), expected.len(), "expected keys must be unique");
    let mut seen: HashMap<&K, usize> = HashMap::new();
    for (position, key) in actual.iter().enumerate() {
        if let Some(&first) = seen.get(key) {
            return Err(KeyedError::Duplicate {
                key: key.clone(),
                first,
                second: position,
            });
        }
        seen.insert(key, position);
    }
    if let Some((position, key)) = actual.iter().enumerate().find(|(_, k)| !wanted.contains(k)) {
        return Err(KeyedError::Extra {
            key: key.clone(),
            position,
        });
    }
    if let Some(key) = expected.iter().find(|k| !seen.contains_key(k)) {
        return Err(KeyedError::Missing { key: key.clone() });
    }
    if let Some((position, (expected, found))) = expected
        .iter()
        .zip(actual)
        .enumerate()
        .find(|(_, (e, a))| e != a)
    {
        return Err(KeyedError::Misordered {
            position,
            expected: expected.clone(),
            found: found.clone(),
        });
    }
    Ok(())
}

pub fn fixture_dir(target: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("fixtures")
        .join(target)
}

fn chunk_path(dir: &Path, stem: &str, index: usize) -> PathBuf {
    dir.join(format!("{stem}.{index}.jsonl"))
}

/// Checked-in chunks of one fixture, in order. The numbering must be contiguous from 1.
pub fn fixture_chunks(dir: &Path, stem: &str) -> Vec<(PathBuf, String)> {
    let prefix = format!("{stem}.");
    let mut names: Vec<String> = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("read {}: {e}", dir.display()))
        .map(|entry| entry.expect("directory entry").file_name())
        .filter_map(|name| name.into_string().ok())
        .filter(|name| name.starts_with(&prefix))
        .collect();
    names.sort();
    let chunks: Vec<(PathBuf, String)> = (1..)
        .map(|index| chunk_path(dir, stem, index))
        .take_while(|path| path.is_file())
        .map(|path| {
            let text = std::fs::read_to_string(&path)
                .unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
            (path, text)
        })
        .collect();
    assert!(!chunks.is_empty(), "no fixture chunks for {stem}");
    assert_eq!(
        names.len(),
        chunks.len(),
        "fixture {stem} has files outside the contiguous chunk sequence: {names:?}"
    );
    chunks
}

/// The concatenated fixture text, which equals the original executable output.
pub fn fixture_text(target: &str, stem: &str) -> String {
    fixture_chunks(&fixture_dir(target), stem)
        .into_iter()
        .map(|(_, text)| text)
        .collect()
}

/// Every file under a fixture directory is at most `MAX_FIXTURE_BYTES`.
pub fn assert_fixture_sizes(target: &str) -> usize {
    let dir = fixture_dir(target);
    let mut count = 0;
    for entry in std::fs::read_dir(&dir).expect("fixture directory") {
        let path = entry.expect("directory entry").path();
        let size = std::fs::metadata(&path).expect("fixture metadata").len();
        assert!(
            size as usize <= MAX_FIXTURE_BYTES,
            "{} has {size} bytes, above {MAX_FIXTURE_BYTES}",
            path.display()
        );
        count += 1;
    }
    count
}

/// A JSON integer (never a boolean, float or string) as an arbitrary-precision value.
pub fn json_int(value: &Value) -> Option<BigInt> {
    match value {
        Value::Number(number) => number.to_string().parse().ok(),
        _ => None,
    }
}

pub fn json_nat(value: &Value) -> Option<BigUint> {
    json_int(value).and_then(|v| v.to_biguint())
}

/// A JSON value for an arbitrary-precision integer.
pub fn int_json(value: impl ToString) -> Value {
    serde_json::from_str(&value.to_string()).expect("integer JSON")
}
