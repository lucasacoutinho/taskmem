//! Exact correspondence between the Lean manuscript exports and the Rust arithmetic.
//!
//! The checked-in fixtures under `tests/fixtures/proof_correspondence/` are the verbatim
//! stdout of `examples/SixStateTables.lean` and `examples/ArithmeticChecks.lean`, the same
//! programs `scripts/check-six-state` and `scripts/check-manuscript-arithmetic` run. Unlike
//! those scripts, these checks also require the Lean emission order. The ignored test
//! `live_lean_exports_match_fixtures` regenerates both exports from a built project.

mod common;

use std::collections::{BTreeMap, BTreeSet};

use common::{
    KeyedError, Rejection, assert_fixture_sizes, check_keyed, fixture_text, int_json, json_int,
    lean_project, lean_run, sync_fixture,
};
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;
use num_traits::{One, Zero};
use serde_json::{Value, json};
use taskmem::math::theory::{self, kernels};

const TARGET: &str = "proof_correspondence";
const SIX_STATE: &str = "six-state";
const ARITHMETIC: &str = "arithmetic";

// ---------------------------------------------------------------------------------------
// Six-state tables
// ---------------------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum SixKey {
    Start,
    Transition { state: usize, symbol: usize },
    Readout { state: usize, age: usize },
}

#[derive(Debug, Default, PartialEq, Eq)]
struct SixCounts {
    starts: usize,
    transitions: usize,
    readouts: usize,
}

fn six_expected_keys() -> Vec<SixKey> {
    let mut keys = vec![SixKey::Start];
    keys.extend(
        (0..6).flat_map(|state| (0..2).map(move |symbol| SixKey::Transition { state, symbol })),
    );
    keys.extend((0..6).flat_map(|state| (0..3).map(move |age| SixKey::Readout { state, age })));
    keys
}

fn malformed<K>(message: impl Into<String>) -> Rejection<K> {
    Rejection::Malformed(message.into())
}

fn mismatch<K>(message: impl Into<String>) -> Rejection<K> {
    Rejection::Mismatch(message.into())
}

/// Flatten the Lean table into keyed cases in emission order.
fn six_rows(text: &str) -> Result<Vec<(SixKey, Value)>, Rejection<SixKey>> {
    let table: Value = serde_json::from_str(text.trim_end_matches('\n'))
        .map_err(|e| malformed(format!("six-state output is not one JSON value: {e}")))?;
    let object = table
        .as_object()
        .ok_or_else(|| malformed("six-state output must be an object"))?;
    let fields: BTreeSet<&str> = object.keys().map(String::as_str).collect();
    if fields != BTreeSet::from(["readouts", "start", "symbols", "transitions"]) {
        return Err(malformed(format!("unexpected six-state fields {fields:?}")));
    }
    if table["symbols"] != json!([0, 1])
        || table["symbols"]
            .as_array()
            .unwrap()
            .iter()
            .any(|s| !s.is_u64())
    {
        return Err(malformed("symbol order must be the integers 0, 1"));
    }
    if !table["start"].is_u64() {
        return Err(malformed("start must be a natural number"));
    }
    let mut rows = vec![(SixKey::Start, table["start"].clone())];
    let nested = |name: &str| -> Result<Vec<Vec<Value>>, Rejection<SixKey>> {
        table[name]
            .as_array()
            .ok_or_else(|| malformed(format!("{name} must be a list")))?
            .iter()
            .map(|row| {
                row.as_array()
                    .cloned()
                    .ok_or_else(|| malformed(format!("{name} rows must be lists")))
            })
            .collect()
    };
    for (state, row) in nested("transitions")?.into_iter().enumerate() {
        for (symbol, target) in row.into_iter().enumerate() {
            if !target.is_u64() {
                return Err(malformed(format!(
                    "transition {state},{symbol} is not a natural"
                )));
            }
            rows.push((SixKey::Transition { state, symbol }, target));
        }
    }
    for (state, row) in nested("readouts")?.into_iter().enumerate() {
        for (age, value) in row.into_iter().enumerate() {
            if !value.is_string() {
                return Err(malformed(format!("readout {state},{age} is not a string")));
            }
            rows.push((SixKey::Readout { state, age }, value));
        }
    }
    Ok(rows)
}

fn six_run(operation: &str, args: Value) -> Value {
    theory::run("six_state", operation, &args)
        .unwrap_or_else(|e| panic!("six_state {operation} {args} failed: {e:?}"))
}

fn check_six_state(text: &str) -> Result<SixCounts, Rejection<SixKey>> {
    let rows = six_rows(text)?;
    let keys: Vec<SixKey> = rows.iter().map(|(k, _)| k.clone()).collect();
    check_keyed(&six_expected_keys(), &keys)?;
    let mut counts = SixCounts::default();
    let mut transitions = [[0usize; 2]; 6];
    let mut start = 0;
    for (key, value) in &rows {
        match *key {
            SixKey::Start => {
                if six_run("start", json!({})) != json!({"state": value}) {
                    return Err(mismatch(format!("start differs: Lean {value}")));
                }
                start = value.as_u64().unwrap() as usize;
                counts.starts += 1;
            }
            SixKey::Transition { state, symbol } => {
                let actual = six_run("step", json!({"state": state, "symbol": symbol}));
                if actual != json!({"state": value}) {
                    return Err(mismatch(format!(
                        "transition differs at state {state}, symbol {symbol}: Lean {value}, Rust {actual}"
                    )));
                }
                let target = value.as_u64().unwrap() as usize;
                if target >= 6 {
                    return Err(mismatch(format!(
                        "transition target out of range: {target}"
                    )));
                }
                transitions[state][symbol] = target;
                counts.transitions += 1;
            }
            SixKey::Readout { state, age } => {
                let elapsed: BTreeSet<u64> = BTreeSet::from([age as u64, 2, 1_000_000_000_000]);
                for elapsed in elapsed {
                    let actual = six_run(
                        "read",
                        json!({"state": state, "age": age, "elapsed": elapsed}),
                    );
                    if actual != json!({"value": value}) {
                        return Err(mismatch(format!(
                            "readout differs at state {state}, age {age}, elapsed {elapsed}: \
                             Lean {value}, Rust {actual}"
                        )));
                    }
                }
                counts.readouts += 1;
            }
        }
    }
    // Reach every state from startup, then encode each path and each outgoing edge.
    let mut paths: BTreeMap<usize, Vec<usize>> = BTreeMap::from([(start, Vec::new())]);
    let mut pending = vec![start];
    while let Some(state) = pending.pop() {
        for (symbol, &target) in transitions[state].iter().enumerate() {
            if !paths.contains_key(&target) {
                let mut path = paths[&state].clone();
                path.push(symbol);
                paths.insert(target, path);
                pending.push(target);
            }
        }
    }
    if paths.len() != 6 {
        return Err(mismatch("not all six states are reachable from startup"));
    }
    for (&state, history) in &paths {
        let mut cases = vec![(history.clone(), state)];
        for (symbol, &target) in transitions[state].iter().enumerate() {
            let mut longer = history.clone();
            longer.push(symbol);
            cases.push((longer, target));
        }
        for (history, target) in cases {
            let actual = six_run("encode", json!({"history": history}));
            if actual != json!({"state": target}) {
                return Err(mismatch(format!(
                    "encode differs for history {history:?}: Lean {target}, Rust {actual}"
                )));
            }
        }
    }
    Ok(counts)
}

fn six_fixture() -> Value {
    serde_json::from_str(&fixture_text(TARGET, SIX_STATE)).expect("six-state fixture JSON")
}

fn six_text(table: &Value) -> String {
    format!("{table}\n")
}

#[test]
fn six_state_matches_lean_tables() {
    let counts =
        check_six_state(&fixture_text(TARGET, SIX_STATE)).expect("six-state correspondence");
    assert_eq!(
        counts,
        SixCounts {
            starts: 1,
            transitions: 12,
            readouts: 18
        }
    );
}

#[test]
fn six_state_rejects_extra_missing_and_altered_cases() {
    let base = six_fixture();
    let reject = |edit: &dyn Fn(&mut Value)| {
        let mut table = base.clone();
        edit(&mut table);
        check_six_state(&six_text(&table)).unwrap_err()
    };
    assert_eq!(
        reject(&|t| t["transitions"].as_array_mut().unwrap().push(json!([0, 1]))),
        Rejection::Keyed(KeyedError::Extra {
            key: SixKey::Transition {
                state: 6,
                symbol: 0
            },
            position: 13
        })
    );
    assert_eq!(
        reject(&|t| t["transitions"][0].as_array_mut().unwrap().push(json!(0))),
        Rejection::Keyed(KeyedError::Extra {
            key: SixKey::Transition {
                state: 0,
                symbol: 2
            },
            position: 3
        })
    );
    assert_eq!(
        reject(&|t| {
            t["readouts"].as_array_mut().unwrap().pop();
        }),
        Rejection::Keyed(KeyedError::Missing {
            key: SixKey::Readout { state: 5, age: 0 }
        })
    );
    assert_eq!(
        reject(&|t| {
            t["readouts"][2].as_array_mut().unwrap().pop();
        }),
        Rejection::Keyed(KeyedError::Missing {
            key: SixKey::Readout { state: 2, age: 2 }
        })
    );
    // Positional keys make a swapped row a value mismatch rather than a reordering.
    assert!(matches!(
        reject(&|t| t["transitions"].as_array_mut().unwrap().swap(0, 2)),
        Rejection::Mismatch(_)
    ));
    assert!(matches!(
        reject(&|t| t["readouts"][1][0] = json!("31/41")),
        Rejection::Mismatch(_)
    ));
    assert!(matches!(
        reject(&|t| t["start"] = json!(1)),
        Rejection::Mismatch(_)
    ));
    assert!(matches!(
        reject(&|t| t["symbols"] = json!([1, 0])),
        Rejection::Malformed(_)
    ));
    assert!(matches!(
        reject(&|t| t["extra"] = json!(0)),
        Rejection::Malformed(_)
    ));
    assert!(matches!(
        reject(&|t| t["readouts"][0][0] = json!(0.1)),
        Rejection::Malformed(_)
    ));
    assert!(matches!(
        reject(&|t| t["transitions"][0][0] = json!(true)),
        Rejection::Malformed(_)
    ));
}

// ---------------------------------------------------------------------------------------
// Composition ranks, roots and logarithms
// ---------------------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum ArithKey {
    Composition { total: u64, parts: u64, rank: u64 },
    // Every root and log input in ArithmeticChecks.lean is below 2^81.
    Root(u128, u128),
    Log(u128, u128),
}

#[derive(Debug)]
enum ArithRow {
    Composition {
        count: BigInt,
        lean_rank: BigInt,
        digits: Vec<BigInt>,
    },
    Rational(BigInt, BigInt),
}

#[derive(Debug, Default, PartialEq, Eq)]
struct ArithCounts {
    compositions: usize,
    classes: usize,
    large: usize,
    roots: usize,
    logs: usize,
}

const LARGE: (u64, u64, u64) = (1000, 6, 123_456_789);

fn small_key(value: &BigInt) -> u128 {
    u128::try_from(value).expect("case below 2^128")
}

fn pow2(bits: u32) -> BigInt {
    BigInt::one() << bits
}

fn root_cases() -> Vec<(BigInt, BigInt)> {
    let big = pow2(80);
    let below = (pow2(40) - 1u32) * (pow2(40) - 1u32);
    let above = (pow2(40) + 1u32) * (pow2(40) + 1u32);
    let small = [
        (0u64, 1u64),
        (0, 17),
        (1, 1),
        (1, 4),
        (4, 9),
        (2, 3),
        (2, 1),
        (999_999, 1_000_000),
        (1_000_001, 1_000_000),
    ];
    let mut cases: Vec<(BigInt, BigInt)> =
        small.iter().map(|&(n, d)| (n.into(), d.into())).collect();
    for n in 1u32..=4 {
        cases.push((n.into(), big.clone()));
    }
    cases.push((below.clone(), big.clone()));
    cases.push((below + 1u32, big.clone()));
    cases.push((above.clone() - 1u32, big.clone()));
    cases.push((above, big));
    cases.push((123_456_789.into(), 987_654_321.into()));
    cases
}

fn log_cases() -> Vec<(BigInt, BigInt)> {
    [
        (1u64, 1u64),
        (2, 2),
        (3, 2),
        (4, 3),
        (2, 1),
        (3, 1),
        (4, 1),
        (7, 2),
        (8, 1),
        (15, 2),
        (16, 1),
        (31, 2),
        (1023, 256),
        (1024, 256),
        (1025, 256),
        ((1 << 40) - 1, 1),
        (1 << 40, 1),
        ((1 << 40) + 1, 1),
        (1_000_000_001, 999_999_937),
    ]
    .iter()
    .map(|&(n, d)| (n.into(), d.into()))
    .collect()
}

fn binomial(n: u64, k: u64) -> BigUint {
    (0..k).fold(BigUint::one(), |acc, i| acc * (n - i) / (i + 1))
}

/// Every composition of `total` into `parts` natural parts, lexicographically.
fn compositions(total: u64, parts: u64) -> Vec<Vec<u64>> {
    if parts == 1 {
        return vec![vec![total]];
    }
    (0..=total)
        .flat_map(|first| {
            compositions(total - first, parts - 1)
                .into_iter()
                .map(move |mut tail| {
                    tail.insert(0, first);
                    tail
                })
        })
        .collect()
}

fn arith_expected_keys() -> Vec<ArithKey> {
    let mut keys = Vec::new();
    for total in 0..9 {
        for parts in 1..=5 {
            let count: u64 = binomial(total + parts - 1, parts - 1).try_into().unwrap();
            keys.extend((0..count).map(|rank| ArithKey::Composition { total, parts, rank }));
        }
    }
    keys.push(ArithKey::Composition {
        total: LARGE.0,
        parts: LARGE.1,
        rank: LARGE.2,
    });
    keys.extend(
        root_cases()
            .into_iter()
            .map(|(n, d)| ArithKey::Root(small_key(&n), small_key(&d))),
    );
    keys.extend(
        log_cases()
            .into_iter()
            .map(|(n, d)| ArithKey::Log(small_key(&n), small_key(&d))),
    );
    keys
}

fn int_field(row: &[Value], index: usize, line: usize) -> Result<BigInt, Rejection<ArithKey>> {
    json_int(&row[index])
        .ok_or_else(|| malformed(format!("line {line}: field {index} is not an integer")))
}

fn nat_u64(value: &BigInt, line: usize) -> Result<u64, Rejection<ArithKey>> {
    u64::try_from(value)
        .map_err(|_| malformed(format!("line {line}: {value} is not a small natural")))
}

fn arith_rows(text: &str) -> Result<Vec<(ArithKey, ArithRow)>, Rejection<ArithKey>> {
    let mut rows = Vec::new();
    for (index, line) in text.lines().enumerate() {
        let line_number = index + 1;
        let value: Value = serde_json::from_str(line)
            .map_err(|e| malformed(format!("line {line_number}: invalid JSON: {e}")))?;
        let row = value
            .as_array()
            .filter(|row| !row.is_empty())
            .ok_or_else(|| malformed(format!("line {line_number}: not a non-empty list")))?;
        match row[0].as_str() {
            Some("composition") => {
                if row.len() != 7 {
                    return Err(malformed(format!(
                        "line {line_number}: composition needs 7 fields"
                    )));
                }
                let fields: Vec<BigInt> = (1..6)
                    .map(|i| int_field(row, i, line_number))
                    .collect::<Result<_, _>>()?;
                let digits = row[6]
                    .as_array()
                    .ok_or_else(|| malformed(format!("line {line_number}: digits must be a list")))?
                    .iter()
                    .map(|v| {
                        json_int(v)
                            .ok_or_else(|| malformed(format!("line {line_number}: bad digit")))
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let key = ArithKey::Composition {
                    total: nat_u64(&fields[0], line_number)?,
                    parts: nat_u64(&fields[1], line_number)?,
                    rank: nat_u64(&fields[2], line_number)?,
                };
                rows.push((
                    key,
                    ArithRow::Composition {
                        count: fields[3].clone(),
                        lean_rank: fields[4].clone(),
                        digits,
                    },
                ));
            }
            Some(kind @ ("root" | "log")) => {
                let pair = row.get(3).and_then(Value::as_array);
                let (Some(pair), 4) = (pair, row.len()) else {
                    return Err(malformed(format!(
                        "line {line_number}: invalid rational row"
                    )));
                };
                let n = int_field(row, 1, line_number)?;
                let d = int_field(row, 2, line_number)?;
                let (Some(num), Some(den)) = (
                    pair.first().and_then(json_int),
                    pair.get(1).and_then(json_int),
                ) else {
                    return Err(malformed(format!(
                        "line {line_number}: rational pair must be two integers"
                    )));
                };
                if pair.len() != 2 || den <= BigInt::zero() {
                    return Err(malformed(format!(
                        "line {line_number}: invalid rational pair"
                    )));
                }
                let (Ok(n), Ok(d)) = (u128::try_from(&n), u128::try_from(&d)) else {
                    return Err(malformed(format!(
                        "line {line_number}: input is outside the fixed case range"
                    )));
                };
                let key = if kind == "root" {
                    ArithKey::Root(n, d)
                } else {
                    ArithKey::Log(n, d)
                };
                rows.push((key, ArithRow::Rational(num, den)));
            }
            _ => {
                return Err(malformed(format!(
                    "line {line_number}: unknown row tag {}",
                    row[0]
                )));
            }
        }
    }
    Ok(rows)
}

fn check_composition(
    (total, parts, rank): (u64, u64, u64),
    count: &BigInt,
    lean_rank: &BigInt,
    digits: &[BigInt],
    small: Option<&[u64]>,
) -> Result<(), String> {
    let key = format!("(total {total}, parts {parts}, rank {rank})");
    if *count != BigInt::from(binomial(total + parts - 1, parts - 1)) {
        return Err(format!("class cardinality differs at {key}: Lean {count}"));
    }
    let sum: BigInt = digits.iter().sum();
    if digits.len() as u64 != parts
        || digits.iter().any(|d| d < &BigInt::zero())
        || sum != total.into()
    {
        return Err(format!("invalid digits at {key}: {digits:?}"));
    }
    if let Some(independent) = small {
        let independent: Vec<BigInt> = independent.iter().map(|&d| d.into()).collect();
        if independent != digits {
            return Err(format!(
                "lexicographic digits differ at {key}: Lean {digits:?}, enumeration {independent:?}"
            ));
        }
    }
    let digits_json = Value::Array(digits.iter().map(int_json).collect());
    let unranked = theory::run(
        "simplex",
        "unrank",
        &json!({"total": total, "parts": parts, "rank": rank}),
    )
    .map_err(|e| format!("Rust unrank failed at {key}: {e:?}"))?;
    if unranked != json!({"counts": digits_json}) {
        return Err(format!(
            "Rust unrank differs at {key}: Lean {digits_json}, Rust {unranked}"
        ));
    }
    if *lean_rank != BigInt::from(rank) {
        return Err(format!(
            "Lean rank differs from its index at {key}: {lean_rank}"
        ));
    }
    let ranked = kernels::rank_composition(&digits_json)
        .map_err(|e| format!("Rust rank failed at {key}: {e:?}"))?;
    if ranked != BigUint::from(rank) {
        return Err(format!("Rust rank differs at {key}: Rust {ranked}"));
    }
    Ok(())
}

fn check_arithmetic(text: &str) -> Result<ArithCounts, Rejection<ArithKey>> {
    let rows = arith_rows(text)?;
    let keys: Vec<ArithKey> = rows.iter().map(|(k, _)| k.clone()).collect();
    check_keyed(&arith_expected_keys(), &keys)?;
    let mut counts = ArithCounts::default();
    let mut classes = BTreeSet::new();
    let mut enumerated: BTreeMap<(u64, u64), Vec<Vec<u64>>> = BTreeMap::new();
    for (key, row) in &rows {
        match (key, row) {
            (
                &ArithKey::Composition { total, parts, rank },
                ArithRow::Composition {
                    count,
                    lean_rank,
                    digits,
                },
            ) => {
                let small = if (total, parts, rank) == LARGE {
                    counts.large += 1;
                    None
                } else {
                    counts.compositions += 1;
                    classes.insert((total, parts));
                    Some(
                        enumerated
                            .entry((total, parts))
                            .or_insert_with(|| compositions(total, parts))
                            [rank as usize]
                            .clone(),
                    )
                };
                check_composition(
                    (total, parts, rank),
                    count,
                    lean_rank,
                    digits,
                    small.as_deref(),
                )
                .map_err(Rejection::Mismatch)?;
            }
            (ArithKey::Root(n, d) | ArithKey::Log(n, d), ArithRow::Rational(num, den)) => {
                let is_root = matches!(key, ArithKey::Root(..));
                let floor = if is_root { 0 } else { *d };
                if *d == 0 || *n < floor {
                    return Err(mismatch(format!("invalid input {key:?}")));
                }
                let input = BigRational::new(BigInt::from(*n), BigInt::from(*d));
                let actual = if is_root {
                    kernels::root_upper(&input)
                } else {
                    kernels::log_upper(&input)
                }
                .map_err(|e| mismatch(format!("Rust rejected {key:?}: {e:?}")))?;
                let lean = BigRational::new(num.clone(), den.clone());
                if actual != lean {
                    return Err(mismatch(format!(
                        "{key:?} differs: Lean {lean}, Rust {actual}"
                    )));
                }
                if is_root {
                    counts.roots += 1;
                } else {
                    counts.logs += 1;
                }
            }
            _ => return Err(malformed(format!("row shape does not match key {key:?}"))),
        }
    }
    counts.classes = classes.len();
    Ok(counts)
}

#[test]
fn arithmetic_matches_lean_exports() {
    let counts =
        check_arithmetic(&fixture_text(TARGET, ARITHMETIC)).expect("arithmetic correspondence");
    assert_eq!(
        counts,
        ArithCounts {
            compositions: 2001,
            classes: 45,
            large: 1,
            roots: 18,
            logs: 19
        }
    );
}

fn arith_lines() -> Vec<String> {
    fixture_text(TARGET, ARITHMETIC)
        .lines()
        .map(str::to_owned)
        .collect()
}

fn check_lines(lines: &[String]) -> Result<ArithCounts, Rejection<ArithKey>> {
    check_arithmetic(&(lines.join("\n") + "\n"))
}

fn key_of(line: &str) -> ArithKey {
    arith_rows(line).expect("one fixture row").remove(0).0
}

#[test]
fn arithmetic_rejects_missing_extra_duplicate_misordered_and_altered_cases() {
    let base = arith_lines();
    let root_at = base
        .iter()
        .position(|l| l.starts_with("[\"root\""))
        .unwrap();
    let log_at = base.iter().position(|l| l.starts_with("[\"log\"")).unwrap();

    let mut dropped = base.clone();
    dropped.remove(5);
    assert_eq!(
        check_lines(&dropped).unwrap_err(),
        Rejection::Keyed(KeyedError::Missing {
            key: key_of(&base[5])
        })
    );
    let mut dropped = base.clone();
    dropped.remove(log_at + 3);
    assert_eq!(
        check_lines(&dropped).unwrap_err(),
        Rejection::Keyed(KeyedError::Missing {
            key: key_of(&base[log_at + 3])
        })
    );

    let mut duplicated = base.clone();
    duplicated.insert(9, base[5].clone());
    assert_eq!(
        check_lines(&duplicated).unwrap_err(),
        Rejection::Keyed(KeyedError::Duplicate {
            key: key_of(&base[5]),
            first: 5,
            second: 9
        })
    );
    let mut duplicated = base.clone();
    duplicated.push(base[root_at].clone());
    assert!(matches!(
        check_lines(&duplicated).unwrap_err(),
        Rejection::Keyed(KeyedError::Duplicate { .. })
    ));

    let mut extra = base.clone();
    extra.insert(0, "[\"composition\",9,1,0,1,0,[9]]".into());
    assert_eq!(
        check_lines(&extra).unwrap_err(),
        Rejection::Keyed(KeyedError::Extra {
            key: ArithKey::Composition {
                total: 9,
                parts: 1,
                rank: 0
            },
            position: 0
        })
    );
    let mut extra = base.clone();
    extra.push("[\"log\",5,1,[1,1]]".into());
    assert!(matches!(
        check_lines(&extra).unwrap_err(),
        Rejection::Keyed(KeyedError::Extra { position, .. }) if position == base.len()
    ));

    let mut swapped = base.clone();
    swapped.swap(5, 6);
    assert_eq!(
        check_lines(&swapped).unwrap_err(),
        Rejection::Keyed(KeyedError::Misordered {
            position: 5,
            expected: key_of(&base[5]),
            found: key_of(&base[6])
        })
    );
    let mut swapped = base.clone();
    swapped.swap(root_at, log_at);
    assert!(matches!(
        check_lines(&swapped).unwrap_err(),
        Rejection::Keyed(KeyedError::Misordered { position, .. }) if position == root_at
    ));

    let altered = |index: usize, from: &str, to: &str| {
        let mut lines = base.clone();
        assert!(lines[index].contains(from), "{} lacks {from}", lines[index]);
        lines[index] = lines[index].replacen(from, to, 1);
        check_lines(&lines).unwrap_err()
    };
    // Lean digits for (total 2, parts 2, rank 1) are [1,1]; [0,2] is another valid digit row.
    let row = base
        .iter()
        .position(|l| l.starts_with("[\"composition\",2,2,1,"))
        .unwrap();
    assert!(matches!(
        altered(row, "[1,1]", "[0,2]"),
        Rejection::Mismatch(_)
    ));
    assert!(matches!(
        altered(row, ",3,1,[", ",4,1,["),
        Rejection::Mismatch(_)
    ));
    assert!(matches!(
        altered(row, ",3,1,[", ",3,0,["),
        Rejection::Mismatch(_)
    ));
    let last_root = log_at - 1;
    let pair_start = base[last_root].rfind(",[").unwrap();
    let mut lines = base.clone();
    let pair: Value =
        serde_json::from_str(&lines[last_root][pair_start + 1..lines[last_root].len() - 1])
            .unwrap();
    let num = json_int(&pair[0]).unwrap() + 1u32;
    lines[last_root] = format!("{},[{num},{}]]", &base[last_root][..pair_start], pair[1]);
    assert!(matches!(
        check_lines(&lines).unwrap_err(),
        Rejection::Mismatch(_)
    ));

    let mut malformed_lines = base.clone();
    malformed_lines[3] = "[\"composition\",0,4,0,1,0,[0,0,0,true]]".into();
    assert!(matches!(
        check_lines(&malformed_lines).unwrap_err(),
        Rejection::Malformed(_)
    ));
    malformed_lines[3] = "[\"cube\",1,1,[1,1]]".into();
    assert!(matches!(
        check_lines(&malformed_lines).unwrap_err(),
        Rejection::Malformed(_)
    ));
    malformed_lines[3] = "not json".into();
    assert!(matches!(
        check_lines(&malformed_lines).unwrap_err(),
        Rejection::Malformed(_)
    ));
    assert!(matches!(
        check_lines(&base[..1]).unwrap_err(),
        Rejection::Keyed(KeyedError::Missing { .. })
    ));
}

#[test]
fn arithmetic_rejects_the_sixteen_invalid_arguments() {
    let valid = json!({"total": 3, "parts": 2, "rank": 0});
    assert_eq!(
        theory::run("simplex", "unrank", &valid).unwrap(),
        json!({"counts": [0, 3]})
    );
    let huge = int_json(BigInt::from(2u32).pow(64) + 1u32);
    let unrank_overrides = [
        ("total", json!(-1)),
        ("total", json!(true)),
        ("total", huge.clone()),
        ("parts", json!(0)),
        ("parts", json!(129)),
        ("parts", json!(true)),
        ("rank", json!(-1)),
        ("rank", json!(4)),
        ("rank", json!(true)),
        ("rank", json!(0.0)),
    ];
    for (field, value) in &unrank_overrides {
        let mut args = valid.clone();
        args[field] = value.clone();
        assert!(
            theory::run("simplex", "unrank", &args).is_err(),
            "unrank accepted {field} = {value}"
        );
    }
    let two64 = int_json(BigInt::from(2u32).pow(64));
    let invalid_counts = [
        json!([]),
        json!([-1, 1]),
        json!([true]),
        json!([huge]),
        json!([two64.clone(), 1]),
        json!(vec![0; 129]),
    ];
    for counts in &invalid_counts {
        assert!(
            kernels::rank_composition(counts).is_err(),
            "rank accepted invalid counts {counts}"
        );
    }
    assert_eq!(unrank_overrides.len() + invalid_counts.len(), 16);

    // The boundaries just inside each limit stay accepted.
    assert_eq!(
        kernels::rank_composition(&json!([two64])).unwrap(),
        BigUint::zero()
    );
    assert_eq!(
        kernels::rank_composition(&json!(vec![0; 128])).unwrap(),
        BigUint::zero()
    );
    assert_eq!(
        kernels::rank_composition(&json!([0, 3])).unwrap(),
        BigUint::zero()
    );
    assert_eq!(
        kernels::rank_composition(&json!([3, 0])).unwrap(),
        BigUint::from(3u32)
    );
    let mut args = valid.clone();
    args["rank"] = json!(3);
    assert_eq!(
        theory::run("simplex", "unrank", &args).unwrap(),
        json!({"counts": [3, 0]})
    );
    args["parts"] = json!(128);
    args["rank"] = json!(0);
    assert!(theory::run("simplex", "unrank", &args).is_ok());
}

#[test]
fn keyed_check_reports_each_failure_kind() {
    let expected = ["a", "b", "c"];
    assert_eq!(check_keyed(&expected, &["a", "b", "c"]), Ok(()));
    assert_eq!(
        check_keyed(&expected, &["a", "b", "b", "c"]),
        Err(KeyedError::Duplicate {
            key: "b",
            first: 1,
            second: 2
        })
    );
    assert_eq!(
        check_keyed(&expected, &["a", "x", "b", "c"]),
        Err(KeyedError::Extra {
            key: "x",
            position: 1
        })
    );
    assert_eq!(
        check_keyed(&expected, &["a", "c"]),
        Err(KeyedError::Missing { key: "b" })
    );
    assert_eq!(
        check_keyed(&expected, &["a", "c", "b"]),
        Err(KeyedError::Misordered {
            position: 1,
            expected: "b",
            found: "c"
        })
    );
}

#[test]
fn fixtures_are_at_most_64_kib() {
    assert_eq!(assert_fixture_sizes(TARGET), 3);
}

/// Regenerate both exports from a built Lean project and compare them with the fixtures
/// and with Rust. Set `TASKMEM_LEAN_PROJECT` to the manuscript directory; add
/// `TASKMEM_WRITE_FIXTURES=1` to rewrite the checked-in chunks instead of comparing.
#[test]
#[ignore = "needs a built Lean project in TASKMEM_LEAN_PROJECT"]
fn live_lean_exports_match_fixtures() {
    let project = lean_project();
    let six = lean_run(&project, "examples/SixStateTables.lean");
    check_six_state(&six).expect("live six-state correspondence");
    let arithmetic = lean_run(&project, "examples/ArithmeticChecks.lean");
    check_arithmetic(&arithmetic).expect("live arithmetic correspondence");
    sync_fixture(TARGET, SIX_STATE, &six);
    sync_fixture(TARGET, ARITHMETIC, &arithmetic);
}
