//! Portable lexical hashing and little-endian vector storage.

use crate::domain::{StoreError, StoreResult};
use crate::features::unicode::{UnicodeVersion, tokenize_words_for_version};
use crate::math::metric::{fsum, vector_norm};
use std::collections::BTreeMap;

/// Lexical hashing algorithm recorded in store metadata.
pub const ENCODER_VERSION: &str = "taskmem-lexical-hash-v1";

fn check_dimension(dim: usize) -> StoreResult<()> {
    if dim == 0 {
        return Err(StoreError::invalid("dimension must be a positive integer"));
    }
    Ok(())
}

/// Fingerprint for the default encoder and specified dimension.
pub fn encoder_fingerprint(dim: usize) -> StoreResult<String> {
    encoder_fingerprint_for_version(dim, UnicodeVersion::DEFAULT)
}

/// Hash the original Python encoder configuration for a particular database and dimension.
pub fn encoder_fingerprint_for_version(dim: usize, version: UnicodeVersion) -> StoreResult<String> {
    check_dimension(dim)?;
    let config = serde_json::json!({
        "version": ENCODER_VERSION,
        "dimension": dim,
        "text_normalization": "Unicode NFKC then casefold",
        "unicode_version": version.as_str(),
        "tokens": "Unicode regex \\w+",
        "features": "signed unigrams + adjacent bigrams weighted 0.5",
        "term_frequency": "1 + natural_log(count)",
        "hash": "BLAKE2b-128; first 8 bytes little-endian bucket; byte 8 sign",
        "normalization": "Euclidean unit norm; empty or cancelled is zero",
    });
    let digest = crate::features::digest::json_digest(&config)?;
    Ok(format!("{ENCODER_VERSION}:{digest}"))
}

/// Select the matching tables for an existing store identity.
pub fn version_for_fingerprint(dim: usize, fingerprint: &str) -> StoreResult<UnicodeVersion> {
    for version in UnicodeVersion::ALL {
        if encoder_fingerprint_for_version(dim, version)? == fingerprint {
            return Ok(version);
        }
    }
    Err(StoreError::invalid(
        "unknown encoder fingerprint for this dimension; export and re-embed with a supported encoder",
    ))
}

/// Embed text using the default database.
pub fn embed(text: &str, dim: usize) -> StoreResult<Vec<f64>> {
    embed_for_version(text, dim, UnicodeVersion::DEFAULT)
}

/// Embed versioned word unigrams and adjacent bigrams in sorted feature order.
pub fn embed_for_version(text: &str, dim: usize, version: UnicodeVersion) -> StoreResult<Vec<f64>> {
    check_dimension(dim)?;
    let tokens = tokenize_words_for_version(text, version);
    let mut words = BTreeMap::<String, usize>::new();
    let mut pairs = BTreeMap::<String, usize>::new();
    for token in &tokens {
        *words.entry(format!("w:{token}")).or_default() += 1;
    }
    for (a, b) in tokens.iter().zip(tokens.iter().skip(1)) {
        *pairs.entry(format!("b:{a}\x1f{b}")).or_default() += 1;
    }

    let mut buckets = Vec::new();
    buckets
        .try_reserve_exact(dim)
        .map_err(|_| StoreError::invalid("vector dimension exceeds available memory"))?;
    buckets.resize_with(dim, Vec::new);
    let mut params = blake2b_simd::Params::new();
    params.hash_length(16);
    for (counts, weight) in [(words, 1.0), (pairs, 0.5)] {
        for (term, count) in counts {
            let hash = params.hash(term.as_bytes());
            let Some((bucket, &[sign, ..])) = hash.as_bytes().split_first_chunk::<8>() else {
                return Err(StoreError::internal("incomplete BLAKE2b-128 digest"));
            };
            let index = u64::from_le_bytes(*bucket) % dim as u64;
            let weight = if sign & 1 == 0 { -weight } else { weight };
            buckets[index as usize].push(weight * (1.0 + (count as f64).ln()));
        }
    }
    let mut vector: Vec<_> = buckets.into_iter().map(|bucket| fsum(&bucket)).collect();
    let norm = vector_norm(&vector);
    if norm != 0.0 {
        for x in &mut vector {
            *x /= norm;
        }
    }
    Ok(vector)
}

pub(crate) fn check_coordinates(values: &[f64], dim: Option<usize>) -> StoreResult<()> {
    if values.is_empty() {
        return Err(StoreError::invalid("vector must be nonempty"));
    }
    if dim.is_some_and(|d| d != values.len()) {
        return Err(StoreError::invalid("vector dimension does not match"));
    }
    if values.iter().any(|x| !x.is_finite()) {
        return Err(StoreError::invalid(
            "vector coordinates must be finite numbers",
        ));
    }
    Ok(())
}

/// Check dimension and finiteness, preserving supplied coordinate bits.
pub fn validate_vector(values: &[f64], dim: Option<usize>) -> StoreResult<Vec<f64>> {
    check_coordinates(values, dim)?;
    Ok(values.to_vec())
}

/// Encode raw binary64 bits, including signed zeros, in little-endian order.
pub fn encode_vector_le(v: &[f64]) -> Vec<u8> {
    v.iter().flat_map(|x| x.to_le_bytes()).collect()
}

/// Decode an authoritative vector, rejecting invalid dimensions and nonfinite coordinates.
pub fn decode_vector_le(raw: &[u8], dim: usize) -> StoreResult<Vec<f64>> {
    check_dimension(dim)?;
    let bytes = dim
        .checked_mul(8)
        .ok_or_else(|| StoreError::invalid("vector dimension exceeds address space"))?;
    if raw.len() != bytes {
        return Err(StoreError::invalid(format!(
            "Stored binary vector has {} bytes; expected {bytes}",
            raw.len()
        )));
    }
    let values: Vec<_> = raw
        .as_chunks::<8>()
        .0
        .iter()
        .copied()
        .map(f64::from_le_bytes)
        .collect();
    check_coordinates(&values, Some(dim))?;
    Ok(values)
}
