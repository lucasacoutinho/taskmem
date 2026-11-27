//! Shared support for the `proof_correspondence` and `register_refinement` targets:
//! keyed-case checks, chunked fixtures and the optional live Lean project.
//!
//! Each fixture is the verbatim output of a Lean executable, split at line boundaries into
//! `STEM.N.jsonl` files of at most `MAX_FIXTURE_BYTES`. The ignored live tests regenerate
//! the text from the Lean project named by `TASKMEM_LEAN_PROJECT` and compare it with the
//! checked-in files, or rewrite them when `TASKMEM_WRITE_FIXTURES=1`.
#![allow(dead_code)]

use std::collections::{HashMap, HashSet};
use std::fmt::Debug;
use std::hash::Hash;
use std::path::{Path, PathBuf};
use std::process::Command;

use num_bigint::{BigInt, BigUint};
use serde_json::Value;

/// Size limit for one checked-in fixture file.
pub const MAX_FIXTURE_BYTES: usize = 64 * 1024;
/// Chunk target, leaving room below the limit.
const CHUNK_BYTES: usize = 60 * 1024;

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

/// Split at line boundaries into chunks of at most `CHUNK_BYTES`.
pub fn split_chunks(text: &str) -> Vec<String> {
    let mut chunks = vec![String::new()];
    for line in text.split_inclusive('\n') {
        assert!(line.len() <= CHUNK_BYTES, "one line exceeds the chunk size");
        if chunks.last().expect("one chunk").len() + line.len() > CHUNK_BYTES {
            chunks.push(String::new());
        }
        chunks.last_mut().expect("one chunk").push_str(line);
    }
    chunks
}

/// Compare regenerated executable output with the checked-in chunks, or rewrite them when
/// `TASKMEM_WRITE_FIXTURES=1`.
pub fn sync_fixture(target: &str, stem: &str, text: &str) {
    let dir = fixture_dir(target);
    if std::env::var("TASKMEM_WRITE_FIXTURES").as_deref() == Ok("1") {
        std::fs::create_dir_all(&dir).expect("create fixture directory");
        let prefix = format!("{stem}.");
        for entry in std::fs::read_dir(&dir).expect("fixture directory") {
            let entry = entry.expect("directory entry");
            if entry.file_name().to_string_lossy().starts_with(&prefix) {
                std::fs::remove_file(entry.path()).expect("remove old chunk");
            }
        }
        for (index, chunk) in split_chunks(text).iter().enumerate() {
            std::fs::write(chunk_path(&dir, stem, index + 1), chunk).expect("write chunk");
        }
        return;
    }
    let stored = fixture_text(target, stem);
    assert!(
        stored == text,
        "checked-in fixture {target}/{stem} differs from the live Lean output; \
         rerun with TASKMEM_WRITE_FIXTURES=1 after reviewing the change"
    );
}

/// The built Lean manuscript project, or a panic naming the variable to set.
pub fn lean_project() -> PathBuf {
    let path = std::env::var_os("TASKMEM_LEAN_PROJECT").unwrap_or_else(|| {
        panic!("set TASKMEM_LEAN_PROJECT to the built manuscript directory to run this test")
    });
    let path = PathBuf::from(path);
    assert!(
        path.join("lakefile.toml").is_file(),
        "{} is not the Lean manuscript project",
        path.display()
    );
    path
}

/// Stdout of `lake env lean -j1 --run FILE` in the Lean project.
pub fn lean_run(project: &Path, file: &str) -> String {
    let output = Command::new("lake")
        .args(["env", "lean", "-j1", "--run", file])
        .current_dir(project)
        .output()
        .expect("run lake");
    assert!(
        output.status.success(),
        "lean --run {file} failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("UTF-8 Lean output")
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
