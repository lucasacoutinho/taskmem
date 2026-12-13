use serde_json::Value;
use std::{path::PathBuf, process::Command};
use taskmem::features::{
    digest::{canonical_json, json_digest, sha256_hex},
    unicode::{
        UNICODE_VERSION, UnicodeVersion, normalize_nfkc_casefold_for_version,
        tokenize_words_for_version,
    },
    vector::*,
};
use taskmem::math::metric::*;

fn contract() -> Value {
    serde_json::from_str(include_str!("fixtures/contract.json")).unwrap()
}

fn floats(v: &Value) -> Vec<f64> {
    v.as_array()
        .unwrap()
        .iter()
        .map(|x| x.as_f64().unwrap())
        .collect()
}

fn hex_f64(v: &Value) -> f64 {
    let s = v.as_str().unwrap();
    let (mantissa, exp) = s
        .trim_start_matches('-')
        .strip_prefix("0x")
        .unwrap()
        .split_once('p')
        .unwrap();
    let (whole, fraction) = mantissa.split_once('.').unwrap();
    let integer = u64::from_str_radix(&format!("{whole}{fraction}"), 16).unwrap();
    let f = integer as f64 * 2_f64.powi(exp.parse::<i32>().unwrap() - fraction.len() as i32 * 4);
    if s.starts_with('-') { -f } else { f }
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

#[test]
fn contract_encoder_identities_and_vectors() {
    let c = contract();
    assert_eq!(c["encoder"]["new_store_ucd"], UNICODE_VERSION);
    assert_eq!(
        c["encoder"]["per_store_ucd_fingerprints"]
            .as_object()
            .unwrap()
            .len(),
        UnicodeVersion::ALL.len()
    );
    for (python, oracle) in c["unicode_vectors"]["cpython"].as_object().unwrap() {
        let name = oracle["unidata_version"].as_str().unwrap();
        let version = UnicodeVersion::parse(name).unwrap();
        let fp = encoder_fingerprint_for_version(128, version).unwrap();
        assert_eq!(c["encoder"]["per_store_ucd_fingerprints"][name], fp);
        assert_eq!(version_for_fingerprint(128, &fp).unwrap(), version);
        assert!(version_for_fingerprint(129, &fp).is_err());
        if name == UNICODE_VERSION {
            assert_eq!(encoder_fingerprint(128).unwrap(), fp);
        }
        let inputs = c["unicode_vectors"]["input_strings"].as_array().unwrap();
        let hashes = oracle["expected_embedding_sha256"].as_array().unwrap();
        assert_eq!(inputs.len(), hashes.len());
        for (text, digest) in inputs.iter().zip(hashes) {
            let text = text.as_str().unwrap();
            let vector = embed_for_version(text, 128, version).unwrap();
            assert_eq!(
                *digest,
                sha256_hex(&encode_vector_le(&vector)),
                "{python} {text:?}"
            );
            if name == UNICODE_VERSION {
                assert_eq!(vector, embed(text, 128).unwrap());
            }
        }
    }
    assert!(UnicodeVersion::parse("18.0.0").is_err());
    assert!(encoder_fingerprint(0).is_err());
    assert!(version_for_fingerprint(128, "unknown").is_err());
}

#[test]
fn contract_metric_filter_vectors() {
    let c = contract();
    let abi = &c["metric_filter_abi"];
    for v in abi["vectors"]
        .as_array()
        .unwrap()
        .iter()
        .chain(abi["raw_vectors"].as_array().unwrap())
    {
        let data = if let Some(raw) = v["data_hex"].as_str() {
            unhex(raw)
        } else {
            v["rows"]
                .as_array()
                .unwrap()
                .iter()
                .flat_map(|r| encode_vector_le(&floats(r)))
                .collect()
        };
        let query = floats(&v["query"]);
        let dim = v["dimension"].as_u64().unwrap() as usize;
        let capacity = v["capacity"].as_u64().unwrap() as usize;
        let cutoff = v["cutoff"].as_f64().unwrap();
        let bytes = v["bytes"].as_u64().unwrap() as usize;
        assert_eq!(bytes, data.len());
        let ordinals = v["ordinals"]
            .as_array()
            .map(|r| r.iter().map(|x| x.as_u64().unwrap()).collect::<Vec<_>>());
        let mut safe = vec![u64::MAX; capacity];
        let n = filter_rows_le(&data, &query, dim, cutoff, &mut safe);
        assert_eq!(n, ordinals.as_ref().map(Vec::len));
        if let Some(rows) = ordinals {
            assert_eq!(&safe[..rows.len()], rows);
        } else {
            assert!(safe.iter().all(|&x| x == u64::MAX));
        }
    }
}

#[test]
fn filter_margin_and_fallback() {
    let data = encode_vector_le(&[1.0_f64.next_up(), 1.01, f64::MAX, f64::INFINITY, f64::NAN]);
    let mut out = [0; 5];
    assert_eq!(filter_rows_le(&data, &[0.0], 1, 1.0, &mut out), Some(4));
    assert_eq!(out[..4], [0, 2, 3, 4]);
    let tiny = encode_vector_le(&[f64::from_bits(1), 1.0e-155, 1.0e-100]);
    assert_eq!(filter_rows_le(&tiny, &[0.0], 1, 0.0, &mut out), Some(2));
    for cutoff in [-1.0, f64::NAN, f64::INFINITY, 1e-155, 1e155] {
        assert_eq!(filter_rows_le(&data, &[0.0], 1, cutoff, &mut out), None);
    }
    assert_eq!(filter_rows_le(&data, &[f64::NAN], 1, 1.0, &mut out), None);
    assert_eq!(filter_rows_le(&data, &[], 1, 1.0, &mut out), None);
    assert_eq!(filter_rows_le(&data[..7], &[0.0], 1, 1.0, &mut out), None);
    assert_eq!(filter_rows_le(&[], &[], 0, 1.0, &mut []), None);
    assert_eq!(filter_rows_le(&[], &[0.0; 4097], 4097, 1.0, &mut []), None);
    assert_eq!(filter_rows_le(&[], &[0.0], 1, 0.0, &mut out), Some(0));
}

#[test]
fn contract_covering_radius() {
    let c = contract();
    let v = &c["covering_radius"];
    let vectors: Vec<Vec<f64>> = v["vectors_hex"]
        .as_array()
        .unwrap()
        .iter()
        .map(|r| r.as_array().unwrap().iter().map(hex_f64).collect())
        .collect();
    let midpoint: Vec<_> = v["stored_midpoint_hex"]
        .as_array()
        .unwrap()
        .iter()
        .map(hex_f64)
        .collect();
    for dim in [v["dimension"].as_u64().unwrap() as usize, 128] {
        let mut center = midpoint.clone();
        center.resize(dim, 0.0);
        let mut members = vectors.clone();
        for member in &mut members {
            member.resize(dim, 0.0);
        }
        let legacy = members
            .iter()
            .map(|m| euclidean_distance(m, &center).unwrap())
            .fold(0.0, f64::max)
            .next_up();
        assert_eq!(legacy.to_bits(), hex_f64(&v["legacy_radius_hex"]).to_bits());
        let corrected = covering_radius_enclosing(&center, &members).unwrap();
        assert_eq!(
            corrected.to_le_bytes(),
            hex_f64(&v["corrected_radius_hex"]).to_le_bytes()
        );
    }
    assert_eq!(covering_radius_enclosing(&[0.0], &[[0.0]]).unwrap(), 0.0);
    assert_eq!(
        covering_radius_enclosing(&[0.0, 0.0], &[[3.0, 4.0]]).unwrap(),
        5.0_f64.next_up()
    );
    assert_eq!(
        covering_radius_enclosing(&[0.0], &[[f64::MAX]]).unwrap(),
        f64::MAX
    );
    assert!(covering_radius_enclosing(&[-f64::MAX], &[[f64::MAX]]).is_err());
    assert!(covering_radius_enclosing(&[0.0], &[[f64::NAN]]).is_err());
}

#[test]
fn contract_hybrid_sum_and_public_probe_vectors() {
    let c = contract();
    let h = &c["hybrid_sum"];
    let mut q = floats(&h["query_vector_prefix"]);
    q.resize(h["query_zero_pad_to"].as_u64().unwrap() as usize, 0.0);
    let record = vec![
        h["record_vector_fill"].as_f64().unwrap();
        h["record_dimension"].as_u64().unwrap() as usize
    ];
    let probe = &h["public_probe"];
    let stored = &probe["assign_stored_f64_vector"];
    let mut row =
        vec![stored["default"].as_f64().unwrap(); stored["dimension"].as_u64().unwrap() as usize];
    for (index, value) in stored["indices"]
        .as_array()
        .unwrap()
        .iter()
        .zip(stored["values_hex"].as_array().unwrap())
    {
        row[index.as_u64().unwrap() as usize] = hex_f64(value);
    }
    for (python, expected) in h["expected_sum_hex_by_cpython"].as_object().unwrap() {
        let version = UnicodeVersion::parse(
            c["unicode_vectors"]["cpython"][python]["unidata_version"]
                .as_str()
                .unwrap(),
        )
        .unwrap();
        assert_eq!(
            hybrid_sum_for_version(&q, &record, version)
                .unwrap()
                .to_bits(),
            hex_f64(expected).to_bits()
        );
        let query =
            embed_for_version(probe["query"].as_str().unwrap(), row.len(), version).unwrap();
        let similarity = hybrid_sum_for_version(&query, &row, version)
            .unwrap()
            .max(0.0);
        let ids: Vec<_> = (similarity > 0.0)
            .then(|| probe["id"].as_u64().unwrap())
            .into_iter()
            .collect();
        assert_eq!(
            serde_json::json!(ids),
            probe["expected_ids_by_cpython"][python]
        );
    }
    assert_eq!(hybrid_sum(&q, &record).unwrap(), 2_f64.powi(-53));
}

#[test]
fn canonical_json_types_and_vector_validation() {
    let input = r#"{"β":"\n\u0001/ß","Z":[1e+000,1.00e-5,0.0001,1e15,1e16,1e20,-0,-0.0,5e-324,123456789012345678901234567890]}"#;
    let expected = r#"{"Z":[1.0,1e-05,0.0001,1000000000000000.0,1e+16,1e+20,0,-0.0,5e-324,123456789012345678901234567890],"β":"\n\u0001/ß"}"#;
    let value: Value = serde_json::from_str(input).unwrap();
    assert_eq!(canonical_json(&value).unwrap(), expected);
    assert_eq!(
        json_digest(&value).unwrap(),
        sha256_hex(expected.as_bytes())
    );
    assert!(canonical_json(&serde_json::from_str("1e9999").unwrap()).is_err());
    let xs = [-0.0, f64::from_bits(1), f64::MAX, -1.5];
    assert_eq!(
        encode_vector_le(&decode_vector_le(&encode_vector_le(&xs), 4).unwrap()),
        encode_vector_le(&xs)
    );
    assert_eq!(
        validate_vector(&xs, Some(4)).unwrap()[0].to_bits(),
        (-0.0_f64).to_bits()
    );
    assert!(validate_vector(&xs, Some(3)).is_err());
    assert!(validate_vector(&[], None).is_err());
    assert!(validate_vector(&[f64::INFINITY], None).is_err());
    assert!(decode_vector_le(&[], usize::MAX).is_err());
    assert!(decode_vector_le(&[], 0).is_err());
    assert!(decode_vector_le(&[0; 7], 1).is_err());
    assert!(decode_vector_le(&f64::NAN.to_le_bytes(), 1).is_err());
    assert!(embed("hello", 0).is_err());
    assert!(embed("hello", usize::MAX).is_err());
    assert!(euclidean_distance(&[], &[]).is_err());
    assert!(euclidean_distance(&[0.0], &[f64::INFINITY]).is_err());
    assert!(squared_distance(&xs, &xs[..2]).is_err());
    assert!(squared_distance(&[f64::MAX], &[0.0]).is_err());
    assert!(euclidean_distance(&[f64::MAX], &[-f64::MAX]).is_err());
    assert_eq!(
        fsum(&[1.0, 2_f64.powi(-53), 2_f64.powi(-100)]),
        1.0_f64.next_up()
    );
    assert_eq!(fsum(&[-1e100, 1.0, 1e100]), 1.0);
    assert_eq!(fsum(&[-0.0]).to_bits(), 0);
}

fn stdlib_pythons() -> Vec<PathBuf> {
    std::env::var_os("TASKMEM_ORACLE_PYTHONS")
        .map(|s| std::env::split_paths(&s).collect())
        .unwrap_or_else(|| vec![PathBuf::from("python3")])
        .into_iter()
        .filter(|py| {
            Command::new(py)
                .args(["-c", "import unicodedata"])
                .stdout(std::process::Stdio::null())
                .stderr(std::process::Stdio::null())
                .status()
                .is_ok_and(|s| s.success())
        })
        .collect()
}

fn run_stdlib_python(python: &PathBuf, script: &str) -> Value {
    let result = Command::new(python)
        .env("PYTHONUTF8", "1")
        .env("PYTHONIOENCODING", "utf-8")
        .args(["-B", "-c", script])
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{python:?}: {}",
        String::from_utf8_lossy(&result.stderr)
    );
    serde_json::from_slice(&result.stdout).unwrap()
}

#[test]
fn unicode_scalar_tables_match_stdlib_unicode() {
    for python in stdlib_pythons() {
        let expected = run_stdlib_python(
            &python,
            r#"
import hashlib, json, re, unicodedata as u
hashtext = lambda s: hashlib.sha256(s.encode()).hexdigest()
blocks = []
for start in range(0,0x110000,4096):
    text = ''.join(chr(cp)+'|' for cp in range(start,start+4096) if not 0xd800 <= cp <= 0xdfff)
    folded = u.normalize('NFKC', text).casefold()
    blocks.append([hashtext(folded),hashtext('\0'.join(re.findall(r'\w+',folded)))])
print(json.dumps([u.unidata_version, blocks]))
"#,
        );
        let Ok(version) = UnicodeVersion::parse(expected[0].as_str().unwrap()) else {
            continue;
        };
        for (i, block) in expected[1].as_array().unwrap().iter().enumerate() {
            let start = (i * 4096) as u32;
            let mut text = String::new();
            for ch in (start..start + 4096).filter_map(char::from_u32) {
                text.push(ch);
                text.push('|');
            }
            let normalized = normalize_nfkc_casefold_for_version(&text, version);
            assert_eq!(
                sha256_hex(normalized.as_bytes()),
                block[0],
                "{version:?} NFKC/casefold U+{start:04X}"
            );
            let words = tokenize_words_for_version(&text, version).join("\0");
            assert_eq!(
                sha256_hex(words.as_bytes()),
                block[1],
                "{version:?} words U+{start:04X}"
            );
        }
    }
}

#[test]
fn unicode_multiscalar_composition_and_blocking() {
    for python in stdlib_pythons() {
        let batches = run_stdlib_python(
            &python,
            r#"
import hashlib, json, unicodedata as u
rows, inputs = [], []
def flush():
    text = '|'.join(inputs)
    rows.append([text, hashlib.sha256(u.normalize('NFKC', text).casefold().encode()).hexdigest()])
    inputs.clear()
for cp in range(0x110000):
    ch = chr(cp)
    decomp = u.normalize('NFKD', ch)
    if len(decomp) > 1:
        first, rest = decomp[0], decomp[1:]
        inputs.extend([decomp, first+'\u0315'+rest, first+'\u0300'+rest, '\u0301'+decomp+'\u0323'])
        if len(inputs) >= 1024: flush()
if inputs: flush()
print(json.dumps([u.unidata_version, rows],ensure_ascii=False))
"#,
        );
        let Ok(version) = UnicodeVersion::parse(batches[0].as_str().unwrap()) else {
            continue;
        };
        for (i, row) in batches[1].as_array().unwrap().iter().enumerate() {
            let folded = normalize_nfkc_casefold_for_version(row[0].as_str().unwrap(), version);
            assert_eq!(
                sha256_hex(folded.as_bytes()),
                row[1],
                "{version:?} composition batch {i}"
            );
        }
    }
}

#[test]
fn serialized_radius_pruning_and_exact_store_fallback() {
    use taskmem::service::{Note, Store, StoreConfig};
    use taskmem::storage::metric_index::{Identity, Member, MetricIndex, build};
    let c = contract();
    let witness = &c["covering_radius"];
    let points: Vec<Vec<f64>> = witness["vectors_hex"]
        .as_array()
        .unwrap()
        .iter()
        .map(|p| p.as_array().unwrap().iter().map(hex_f64).collect())
        .collect();
    let corrected = hex_f64(&witness["corrected_radius_hex"]);
    let layout = &c["binary_layouts"];
    let field = layout["cluster"]["fields"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f[0] == "radius_hi")
        .unwrap();
    let offset =
        (layout["index_header"]["bytes"].as_u64().unwrap() + field[1].as_u64().unwrap()) as usize;
    let make_index = |dim: usize, groups: &[Vec<Member>]| {
        let id = Identity {
            revision: 4,
            state_version: 4,
            feature_version: "radius-regression",
        };
        let bytes = build(dim, groups, &[], id, 0.0).unwrap();
        assert_eq!(&bytes[offset..offset + 8], &corrected.to_le_bytes());
        MetricIndex::validate(bytes, Some(id)).unwrap()
    };
    let member = |id, vector| Member {
        id,
        seq: id,
        created_at: 0.0,
        vector,
    };
    let mut groups = vec![
        vec![member(1, points[0].clone()), member(2, points[1].clone())],
        vec![member(3, vec![7.0; 2]), member(4, vec![8.0; 2])],
    ];
    let index = make_index(2, &groups);
    let mut queries: Vec<_> = groups.iter().flatten().map(|m| m.vector.clone()).collect();
    queries.push(
        witness["stored_midpoint_hex"]
            .as_array()
            .unwrap()
            .iter()
            .map(hex_f64)
            .collect(),
    );
    queries.extend([vec![3.0, 4.0], vec![0.0; 2], vec![7.5; 2]]);
    let mut pruned = false;
    for q in queries {
        let mut exact: Vec<_> = groups
            .iter()
            .flatten()
            .map(|m| (euclidean_distance(&q, &m.vector).unwrap().to_bits(), m.id))
            .collect();
        exact.sort_unstable();
        for k in [1, 2, 4] {
            let search = index.search(&q, k).unwrap();
            assert_eq!(
                search
                    .hits
                    .iter()
                    .map(|h| (h.distance.to_bits(), h.id))
                    .collect::<Vec<_>>(),
                exact[..k]
            );
            pruned |= search.searched_groups < search.total_groups;
        }
    }
    assert!(pruned);
    groups.truncate(1);
    for m in &mut groups[0] {
        m.vector.resize(128, 0.0);
    }
    let padded = make_index(128, &groups);
    let dir = tempfile::tempdir().unwrap();
    let db_path = dir.path().join("radius.sqlite3");
    let mut store = Store::open(StoreConfig::new(&db_path, "default")).unwrap();
    for i in 1..=points.len() {
        store
            .note(&Note {
                text: format!("radius source {i}"),
                kind: taskmem::domain::EventKind::Note,
                key: None,
                source: None,
                tags: Vec::new(),
                pin: false,
                event_time: None,
                idempotency_key: None,
            })
            .unwrap();
    }
    {
        let conn = rusqlite::Connection::open(&db_path).unwrap();
        for (idx, point) in points.iter().enumerate() {
            let mut full = point.clone();
            full.resize(128, 0.0);
            conn.execute(
                "INSERT INTO event_vector_overrides(vector,event_id) VALUES(?,?)",
                rusqlite::params![encode_vector_le(&full), (idx + 1) as i64],
            )
            .unwrap();
        }
    }
    let run_queries = |store: &Store, expected_status: &str| {
        let mut rows = Vec::new();
        for q in [
            "radius",
            "numerical witness",
            "source 1",
            "alternating signs",
        ] {
            for k in [1usize, 2] {
                let reply = store.recall(q, k, 4096, "metric", false).unwrap();
                assert_eq!(reply["retrieval"]["index_status"], expected_status);
                let hits: Vec<_> = reply["matches"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|m| {
                        (
                            m["id"].as_i64().unwrap(),
                            m["distance"].as_f64().unwrap().to_bits(),
                        )
                    })
                    .collect();
                rows.push((q, k, hits));
            }
        }
        rows
    };
    let before = run_queries(&store, "absent: exhaustive fallback");
    store.consolidate(1, 0, 1).unwrap();
    let after = run_queries(&store, "fresh");
    assert_eq!(after, before);
    for (q, k, hits) in &before {
        let vec = embed_for_version(q, 128, UnicodeVersion::V15_1).unwrap();
        let direct: Vec<_> = padded
            .search(&vec, *k)
            .unwrap()
            .hits
            .into_iter()
            .map(|h| (h.id, h.distance.to_bits()))
            .collect();
        assert_eq!(direct, *hits);
    }
}

#[test]
fn casefold_words_match_python_without_nfkc() {
    // Python: re.findall(r"\w+", "Ｒｅｃａｌｌ ﬁle".casefold()) == ["ｒｅｃａｌｌ", "file"]
    assert_eq!(
        taskmem::features::unicode::casefold_words("Ｒｅｃａｌｌ ﬁle"),
        ["ｒｅｃａｌｌ", "file"]
    );
    assert_eq!(
        taskmem::features::unicode::casefold("STRASSE Straße"),
        "strasse strasse"
    );
}

#[test]
fn guarded_tiles_match_binary64_top_k_across_tile_boundaries() {
    use taskmem::storage::metric_index::{Identity, Member, MetricIndex, build};
    let groups = vec![
        (1..=200)
            .map(|id| {
                let x = if id % 63 == 1 { 0.0 } else { (id % 29) as f64 };
                Member {
                    id,
                    seq: id - 1,
                    created_at: 0.0,
                    vector: vec![x, -x],
                }
            })
            .collect::<Vec<_>>(),
    ];
    let identity = Identity {
        revision: 199,
        state_version: 200,
        feature_version: "tile-fixture",
    };
    let data = build(2, &groups, &[], identity, 0.0).unwrap();
    let index = MetricIndex::validate(data, Some(identity)).unwrap();
    for query in [[0.0, 0.0], [1.0f64.next_up(), -1.0], [7.0, -8.0]] {
        let mut expected: Vec<_> = groups[0]
            .iter()
            .map(|m| {
                (
                    euclidean_distance(&query, &m.vector).unwrap().to_bits(),
                    m.id,
                )
            })
            .collect();
        expected.sort_unstable();
        for limit in [1, 7, 63, 64, 65, 128, 200] {
            let result = index.search(&query, limit).unwrap();
            let hits: Vec<_> = result
                .hits
                .iter()
                .map(|h| (h.distance.to_bits(), h.id))
                .collect();
            assert_eq!(hits, expected[..limit]);
            if limit == 1
                && query == [0.0, 0.0]
                && filter_rows_le(&[0u8; 16], &query, 2, 0., &mut [0u64; 1]).is_some()
            {
                assert!(result.distance_evaluations < result.examined_records);
            }
        }
    }
}
