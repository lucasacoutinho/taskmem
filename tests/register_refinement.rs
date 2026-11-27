//! Refinement of the packed register kernels and the public register bridge against the
//! Lean `bounded` executable (`manuscript/Bounded.lean`, audited by
//! `scripts/AuditRefinement.lean`).
//!
//! Every Lean call is a fixture row `{"in": [command, args...], "out": [tokens] | null}`;
//! `null` means the executable rejected the arguments (exit status 1). Arguments may be
//! small recipes (`2^4096-1`, `rep:4097:0`) so large inputs stay out of the fixtures.
//!
//! * The kernel group compares each `bounded` command with `taskmem::math::register::kernel`.
//! * The bridge group replays register scenarios through `theory::run("register", ...)` and
//!   the model runtime, and checks them against the Lean kernel calls the Python 0.3
//!   bridge (`taskmem/registers.py`) makes for the same states, plus the arena byte layout.
//!
//! The ignored test `live_lean_kernel_matches_fixtures` runs the built executable named by
//! `TASKMEM_LEAN_PROJECT` and compares (or, with `TASKMEM_WRITE_FIXTURES=1`, rewrites) them.

mod common;

use std::collections::HashMap;
use std::path::PathBuf;
use std::process::Command;

use common::{
    KeyedError, Rejection, assert_fixture_sizes, check_keyed, fixture_text, json_int, json_nat,
    lean_project, sync_fixture,
};
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;
use num_traits::{One, ToPrimitive, Zero};
use serde_json::{Value, json};
use taskmem::math::register::kernel;
use taskmem::math::theory::{
    self, Payload, advance_model_state, create_model_state, read_model_state,
};
use taskmem::storage::arena::{self, Slot};

const TARGET: &str = "register_refinement";
const KERNEL: &str = "kernel";
const BRIDGE: &str = "bridge";

type Key = Vec<String>;
type Failure = Rejection<Key>;
type Out = Option<Vec<String>>;

fn mismatch(message: impl Into<String>) -> Failure {
    Rejection::Mismatch(message.into())
}

fn malformed(message: impl Into<String>) -> Failure {
    Rejection::Malformed(message.into())
}

// ---------------------------------------------------------------------------------------
// Recipes and the two Lean sources
// ---------------------------------------------------------------------------------------

/// `B^E`, `B^E+C`, `B^E-C`, `rep:N:V` (N copies of V) or a literal.
fn expand(token: &str) -> Vec<String> {
    if let Some(rest) = token.strip_prefix("rep:") {
        let (count, value) = rest.split_once(':').expect("rep:N:V");
        return vec![value.to_owned(); count.parse().expect("repeat count")];
    }
    let Some((base, rest)) = token.split_once('^') else {
        return vec![token.to_owned()];
    };
    let split = rest.find(['+', '-']).unwrap_or(rest.len());
    let (exponent, delta) = rest.split_at(split);
    let mut value = num_traits::pow(
        BigInt::from(base.parse::<u32>().expect("base")),
        exponent.parse().expect("exponent"),
    );
    if let Some(c) = delta.strip_prefix('+') {
        value += c.parse::<u32>().expect("delta");
    } else if let Some(c) = delta.strip_prefix('-') {
        value -= c.parse::<u32>().expect("delta");
    }
    vec![value.to_string()]
}

fn expand_all(tokens: &[String]) -> Vec<String> {
    tokens.iter().flat_map(|t| expand(t)).collect()
}

fn call_of<T: ToString>(parts: &[T]) -> Key {
    parts.iter().map(ToString::to_string).collect()
}

enum Source<'a> {
    Fixture(&'a HashMap<Key, Out>),
    Live(PathBuf),
}

/// Every distinct Lean call in first-use order, answered by a fixture or the executable.
struct Recorder<'a> {
    source: Source<'a>,
    rows: Vec<(Key, Out)>,
    index: HashMap<Key, usize>,
}

impl<'a> Recorder<'a> {
    fn new(source: Source<'a>) -> Self {
        Self {
            source,
            rows: Vec::new(),
            index: HashMap::new(),
        }
    }

    fn call(&mut self, key: Key) -> Result<Out, Failure> {
        if let Some(&at) = self.index.get(&key) {
            return Ok(self.rows[at].1.clone());
        }
        let out = match &self.source {
            Source::Fixture(rows) => rows
                .get(&key)
                .cloned()
                .ok_or_else(|| Rejection::Keyed(KeyedError::Missing { key: key.clone() }))?,
            Source::Live(binary) => run_bounded(binary, &expand_all(&key)),
        };
        self.index.insert(key.clone(), self.rows.len());
        self.rows.push((key, out.clone()));
        Ok(out)
    }

    fn keys(&self) -> Vec<Key> {
        self.rows.iter().map(|(k, _)| k.clone()).collect()
    }

    fn text(&self) -> String {
        self.rows
            .iter()
            .map(|(key, out)| format!("{}\n", json!({"in": key, "out": out})))
            .collect()
    }
}

fn run_bounded(binary: &PathBuf, args: &[String]) -> Out {
    let output = Command::new(binary)
        .args(args)
        .output()
        .expect("run bounded");
    match output.status.code() {
        Some(0) => Some(
            String::from_utf8(output.stdout)
                .expect("UTF-8 output")
                .split_whitespace()
                .map(str::to_owned)
                .collect(),
        ),
        Some(1) => None,
        status => panic!("bounded {:?} exited with {status:?}", &args[..1]),
    }
}

fn parse_rows(text: &str) -> Result<Vec<(Key, Out)>, Failure> {
    let strings = |value: &Value| -> Option<Vec<String>> {
        value
            .as_array()?
            .iter()
            .map(|v| v.as_str().map(str::to_owned))
            .collect()
    };
    text.lines()
        .enumerate()
        .map(|(index, line)| {
            let row: Value = serde_json::from_str(line)
                .map_err(|e| malformed(format!("line {}: invalid JSON: {e}", index + 1)))?;
            let object = row
                .as_object()
                .filter(|o| o.len() == 2)
                .ok_or_else(|| malformed(format!("line {}: expected in and out", index + 1)))?;
            let key = object
                .get("in")
                .and_then(strings)
                .filter(|k| !k.is_empty())
                .ok_or_else(|| malformed(format!("line {}: in must list strings", index + 1)))?;
            let out = match object.get("out") {
                Some(Value::Null) => None,
                Some(value) => Some(
                    strings(value)
                        .ok_or_else(|| malformed(format!("line {}: bad out", index + 1)))?,
                ),
                None => return Err(malformed(format!("line {}: missing out", index + 1))),
            };
            Ok((key, out))
        })
        .collect()
}

/// Replay `check` against fixture text and require the fixture to hold exactly its calls.
fn check_fixture<T>(
    text: &str,
    check: impl FnOnce(&mut Recorder) -> Result<T, Failure>,
) -> Result<T, Failure> {
    let rows = parse_rows(text)?;
    let mut answers = HashMap::new();
    for (key, out) in &rows {
        answers.entry(key.clone()).or_insert_with(|| out.clone());
    }
    let mut recorder = Recorder::new(Source::Fixture(&answers));
    let result = check(&mut recorder)?;
    let keys: Vec<Key> = rows.into_iter().map(|(k, _)| k).collect();
    check_keyed(&recorder.keys(), &keys)?;
    Ok(result)
}

// ---------------------------------------------------------------------------------------
// Kernel commands
// ---------------------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum Outcome {
    Rejected,
    Naturals(Vec<BigInt>),
    Ratio(BigRational),
}

fn nat(text: &str) -> BigUint {
    text.parse().expect("natural argument")
}

fn ratio_of(num: impl Into<BigInt>, den: impl Into<BigInt>) -> BigRational {
    BigRational::new(num.into(), den.into())
}

fn rust_kernel(args: &[String]) -> Outcome {
    let nats: Vec<BigUint> = args[1..].iter().map(|a| nat(a)).collect();
    let small = |i: usize| nats.get(i).and_then(ToPrimitive::to_u32);
    let naturals =
        |values: Vec<BigUint>| Outcome::Naturals(values.into_iter().map(BigInt::from).collect());
    let result = match (args[0].as_str(), nats.len()) {
        ("push", 3) => small(1)
            .zip(small(2).and_then(|b| u8::try_from(b).ok()))
            .map(|(w, b)| kernel::push(&nats[0], w, b).map(|v| naturals(vec![v]))),
        ("midpoint", 2) => small(1).map(|c| kernel::midpoint(&nats[0], c).map(Outcome::Ratio)),
        ("midpoint-rational", 5) => small(1).zip(small(4)).map(|(count, offset)| {
            kernel::midpoint_rational(&nats[0], count, &nats[2], &nats[3], offset)
                .map(Outcome::Ratio)
        }),
        ("read", _) => nats[1..]
            .iter()
            .map(ToPrimitive::to_u32)
            .collect::<Option<Vec<u32>>>()
            .map(|positions| {
                kernel::read_bits(&nats[0], &positions)
                    .map(|bits| naturals(bits.into_iter().map(BigUint::from).collect()))
            }),
        ("word-push", 4) => small(1).map(|length| {
            kernel::word_push(&nats[0], length, &nats[2], &nats[3]).map(|v| naturals(vec![v]))
        }),
        ("word-read", 5) => small(1)
            .zip(small(3))
            .zip(small(4))
            .map(|((length, age), count)| {
                kernel::word_read(&nats[0], length, &nats[2], age, count).map(Outcome::Naturals)
            }),
        (command, _) => panic!("no Rust kernel for {command}"),
    };
    match result {
        Some(Ok(outcome)) => outcome,
        Some(Err(_)) | None => Outcome::Rejected,
    }
}

/// Lean output as an outcome, checking the denominators the Python bridge relies on.
fn lean_outcome(args: &[String], out: &Out) -> Result<Outcome, String> {
    let Some(tokens) = out else {
        return Ok(Outcome::Rejected);
    };
    let ints = tokens
        .iter()
        .map(|t| {
            t.parse::<BigInt>()
                .map_err(|_| format!("non-integer token {t}"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let pair = |den: BigInt| -> Result<Outcome, String> {
        match ints.as_slice() {
            [num, d] if *d == den => Ok(Outcome::Ratio(ratio_of(num.clone(), d.clone()))),
            _ => Err(format!(
                "expected numerator and denominator {den}, got {tokens:?}"
            )),
        }
    };
    match args[0].as_str() {
        "midpoint" => pair(BigInt::one() << (nat(&args[2]).to_u32().unwrap() + 1)),
        "midpoint-rational" => {
            let count = nat(&args[2]).to_usize().unwrap();
            pair(2 * num_traits::pow(BigInt::from(nat(&args[4])), count))
        }
        "push" | "word-push" if ints.len() != 1 => {
            Err(format!("expected one natural, got {tokens:?}"))
        }
        _ => Ok(Outcome::Naturals(ints)),
    }
}

fn kernel_calls() -> Vec<Key> {
    let mut calls: Vec<Key> = Vec::new();
    let mut add =
        |parts: &[&dyn ToString]| calls.push(parts.iter().map(|p| p.to_string()).collect());
    // Packed push: exhaustive small widths, limb boundaries and the 4096-bit limit.
    for width in 0u32..=6 {
        for payload in 0u32..1 << width {
            for bit in 0..=1 {
                add(&[&"push", &payload, &width, &bit]);
            }
        }
    }
    for width in [63u32, 64, 65, 128, 129, 4096] {
        for payload in [format!("2^{width}-1"), format!("2^{}", width - 1)] {
            for bit in 0..=1 {
                add(&[&"push", &payload, &width, &bit]);
            }
        }
    }
    for rejected in [
        ["8", "3", "0"],
        ["0", "4097", "0"],
        ["0", "3", "2"],
        ["2^4096", "4096", "0"],
    ] {
        add(&[&"push", &rejected[0], &rejected[1], &rejected[2]]);
    }
    // Dyadic midpoint.
    for payload in 0u32..64 {
        for count in 0..=6 {
            add(&[&"midpoint", &payload, &count]);
        }
    }
    for [payload, count] in [
        ["2^4096-1", "4096"],
        ["2^4095", "4096"],
        ["0", "4096"],
        ["0", "4097"],
        ["2^4096", "0"],
    ] {
        add(&[&"midpoint", &payload, &count]);
    }
    // Rational midpoint, including unreduced p/q.
    for (p, q) in [(1u32, 2u32), (1, 3), (2, 3), (3, 5), (4, 5)] {
        for payload in 0u32..16 {
            for count in 0..=4 {
                for offset in 0..=2 {
                    add(&[&"midpoint-rational", &payload, &count, &p, &q, &offset]);
                }
            }
        }
    }
    for (p, q) in [(2u32, 4u32), (3, 9)] {
        for payload in 0u32..16 {
            for count in 0..=2 {
                add(&[&"midpoint-rational", &payload, &count, &p, &q, &0]);
            }
        }
    }
    for args in [
        ["0", "4096", "1", "2", "0"],
        ["2^4096-1", "5", "1", "2^2048-1", "0"],
        ["2^4096-1", "6", "1", "2^2048-1", "0"],
        ["7", "0", "1", "3", "4096"],
        ["2^4096-1", "4", "3", "7", "4092"],
        ["5", "3000", "1", "8", "0"],
        ["5", "3001", "1", "8", "0"],
        ["1", "1", "0", "2", "0"],
        ["1", "1", "2", "2", "0"],
        ["1", "1", "3", "2", "0"],
        ["1", "1", "1", "2^2048", "0"],
        ["1", "1", "1", "2", "4097"],
        ["1", "4097", "1", "2", "0"],
        ["2^4096", "1", "1", "2", "0"],
    ] {
        add(&[
            &"midpoint-rational",
            &args[0],
            &args[1],
            &args[2],
            &args[3],
            &args[4],
        ]);
    }
    // Bit reads: duplicates, order, empty lists and the position limits.
    for payload in 0u32..16 {
        add(&[&"read", &payload, &4, &0, &2, &2, &4095]);
    }
    add(&[&"read", &5]);
    add(&[&"read", &"2^4096-1", &4095, &0, &64]);
    add(&[&"read", &"2^4095+1", &4095, &4094, &0, &1]);
    add(&[&"read", &"2^4095", &"rep:4096:4095"]);
    add(&[&"read", &"2^4096", &0]);
    add(&[&"read", &1, &4096]);
    add(&[&"read", &1, &"rep:4097:0"]);
    // Word registers: every rank, symbol and query window for small alphabets, including
    // queries whose age exceeds the symbols retained so far.
    for (m, lengths) in [(2u32, 0u32..=3), (3, 0..=2), (4, 2..=2)] {
        for length in lengths {
            let capacity = (m.pow(length + 1) - 1) / (m - 1);
            for rank in 0..capacity {
                for symbol in 0..m {
                    add(&[&"word-push", &m, &length, &rank, &symbol]);
                }
                for age in 0..=length {
                    for count in 0..=length - age {
                        add(&[&"word-read", &m, &length, &rank, &age, &count]);
                    }
                }
            }
        }
    }
    for args in [
        ["2", "4096", "2^4097-2", "1"],
        ["3", "100", "0", "2"],
        ["8", "2999", "0", "7"],
        ["8", "3000", "0", "0"],
        ["1", "2", "0", "0"],
        ["0", "2", "0", "0"],
        ["2", "4097", "0", "0"],
        ["2", "2", "7", "0"],
        ["3", "1", "0", "3"],
    ] {
        add(&[&"word-push", &args[0], &args[1], &args[2], &args[3]]);
    }
    for args in [
        ["2", "4096", "2^4097-2", "0", "4096"],
        ["2", "4096", "2^4096-1", "4000", "96"],
        ["2", "2", "0", "0", "3"],
        ["2", "2", "0", "2", "1"],
        ["2", "2", "7", "0", "0"],
    ] {
        add(&[
            &"word-read",
            &args[0],
            &args[1],
            &args[2],
            &args[3],
            &args[4],
        ]);
    }
    calls
}

#[derive(Debug, Default, PartialEq, Eq)]
struct KernelCounts {
    by_command: Vec<(String, usize, usize)>,
}

/// A difference between Lean and Rust on one kernel call.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Divergence {
    call: Key,
    lean: Outcome,
    rust: Outcome,
}

fn kernel_divergences(recorder: &mut Recorder) -> Result<(KernelCounts, Vec<Divergence>), Failure> {
    let mut counts: Vec<(String, usize, usize)> = Vec::new();
    let mut divergences = Vec::new();
    for call in kernel_calls() {
        let out = recorder.call(call.clone())?;
        let args = expand_all(&call);
        let lean = lean_outcome(&args, &out).map_err(|e| mismatch(format!("{call:?}: {e}")))?;
        let rust = rust_kernel(&args);
        if lean != rust {
            divergences.push(Divergence {
                call: call.clone(),
                lean: lean.clone(),
                rust,
            });
        }
        match counts.iter_mut().find(|(c, _, _)| *c == call[0]) {
            Some(entry) => {
                entry.1 += 1;
                entry.2 += usize::from(lean == Outcome::Rejected);
            }
            None => counts.push((call[0].clone(), 1, usize::from(lean == Outcome::Rejected))),
        }
    }
    Ok((KernelCounts { by_command: counts }, divergences))
}

/// Word reads whose age exceeds the symbols the rank retains. The production bridge
/// rejects these before calling the kernel ("age exceeds retained startup history").
fn beyond_retained(call: &Key) -> bool {
    if call[0] != "word-read" {
        return false;
    }
    let args = expand_all(call);
    let (m, payload, age) = (
        nat(&args[1]),
        nat(&args[3]),
        nat(&args[4]).to_u32().unwrap(),
    );
    let shorter = (num_traits::pow(m.clone(), age as usize) - 1u32) / (m - 1u32);
    payload < shorter
}

/// Lean and Rust agree on every kernel call the production bridge can make.
fn check_kernel(recorder: &mut Recorder) -> Result<(KernelCounts, Vec<Divergence>), Failure> {
    let (counts, divergences) = kernel_divergences(recorder)?;
    if let Some(bad) = divergences.iter().find(|d| !beyond_retained(&d.call)) {
        return Err(mismatch(format!(
            "{:?}: Lean {:?}, Rust {:?}",
            bad.call, bad.lean, bad.rust
        )));
    }
    Ok((counts, divergences))
}

// ---------------------------------------------------------------------------------------
// Register bridge scenarios
// ---------------------------------------------------------------------------------------

struct Scenario {
    spec: Value,
    rho: (u32, u32),
    seed: u64,
}

fn scenarios() -> Vec<Scenario> {
    vec![
        Scenario {
            spec: json!({"family": "full", "rho": "1/3", "epsilon": "1/100", "horizon": 4}),
            rho: (1, 3),
            seed: 1,
        },
        Scenario {
            spec: json!({"family": "full", "rho": "3/4", "epsilon": "1/4", "horizon": 2}),
            rho: (3, 4),
            seed: 2,
        },
        Scenario {
            spec: json!({"family": "stride", "rho": "1/4", "epsilon": "31/64", "horizon": 6, "stride": 3}),
            rho: (1, 4),
            seed: 3,
        },
        Scenario {
            spec: json!({"family": "phase", "rho": "1/4", "epsilon": "31/64", "horizon": 6, "stride": 3}),
            rho: (1, 4),
            seed: 4,
        },
        Scenario {
            spec: json!({"family": "phase", "rho": "1/4", "epsilon": "13/32", "horizon": 4, "stride": 2}),
            rho: (1, 4),
            seed: 5,
        },
        Scenario {
            spec: json!({"family": "similarities", "symbols": 3, "horizon": 3, "rho": "1/2",
                         "epsilon": "1/10", "diameter": "1", "separation": "1/2"}),
            rho: (1, 2),
            seed: 6,
        },
    ]
}

const EVENTS: usize = 20;

fn events(seed: u64, alphabet: u64) -> Vec<u64> {
    let mut state = seed;
    (0..EVENTS)
        .map(|_| {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (state >> 33) % alphabet
        })
        .collect()
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Answer {
    Value(BigRational),
    Symbols(Vec<BigInt>),
}

#[derive(Debug, Default, PartialEq, Eq)]
struct BridgeCounts {
    scenarios: usize,
    steps: usize,
    lean_updates: usize,
    queries: usize,
    guarded_queries: usize,
    model_reads: usize,
}

fn register(operation: &str, args: &Value) -> Result<Value, Failure> {
    theory::run("register", operation, args)
        .map_err(|e| mismatch(format!("Rust register {operation} rejected {args}: {e:?}")))
}

fn rational_json(value: &Value) -> Option<BigRational> {
    Some(ratio_of(
        json_int(&value["numerator"])?,
        json_int(&value["denominator"])?,
    ))
}

fn rust_answer(result: &Value) -> Option<Answer> {
    if let Some(symbols) = result.get("symbols_chronological") {
        let symbols = symbols
            .as_array()?
            .iter()
            .map(json_int)
            .collect::<Option<Vec<_>>>()?;
        return Some(Answer::Symbols(symbols));
    }
    rational_json(&result["value"]).map(Answer::Value)
}

fn lean_nat(call: &Key, out: Out) -> Result<BigUint, Failure> {
    match out.as_deref() {
        Some([token]) => token
            .parse()
            .map_err(|_| mismatch(format!("{call:?}: bad output"))),
        _ => Err(mismatch(format!("{call:?}: Lean returned {out:?}"))),
    }
}

fn int_value(value: &Value, name: &str) -> u32 {
    value[name]
        .as_u64()
        .and_then(|v| u32::try_from(v).ok())
        .unwrap_or_else(|| panic!("{name} in {value}"))
}

/// The Lean answer the Python bridge produces for one query of the current register.
struct LeanRegister {
    family: String,
    width: u32,
    stride: u64,
    phase_bits: u32,
    tail_bits: u32,
    rho: (u32, u32),
    // Similarity registers.
    symbols: u32,
    length: u32,
    upper_k: u32,
    payload: BigUint,
    samples: BigUint,
    phase: u64,
}

impl LeanRegister {
    fn step(&mut self, recorder: &mut Recorder, time: u64, event: u64) -> Result<usize, Failure> {
        if self.family == "similarities" {
            let call = call_of(&[
                "word-push".to_string(),
                self.symbols.to_string(),
                self.length.to_string(),
                self.payload.to_string(),
                event.to_string(),
            ]);
            self.payload = lean_nat(&call, recorder.call(call.clone())?)?;
            return Ok(1);
        }
        let push = match self.family.as_str() {
            "phase" => {
                self.phase = (self.phase + 1) % self.stride;
                self.phase == 0
            }
            "stride" => time.is_multiple_of(self.stride),
            _ => true,
        };
        if push {
            let call = call_of(&[
                "push".to_string(),
                self.samples.to_string(),
                (self.width - self.phase_bits).to_string(),
                event.to_string(),
            ]);
            self.samples = lean_nat(&call, recorder.call(call.clone())?)?;
        }
        self.payload = (self.samples.clone() << self.phase_bits) | BigUint::from(self.phase);
        Ok(usize::from(push))
    }

    fn query(&self, recorder: &mut Recorder, time: u64, age: u32) -> Result<Answer, Failure> {
        let (p, q) = self.rho;
        match self.family.as_str() {
            "similarities" => {
                let call = call_of(&[
                    "word-read".to_string(),
                    self.symbols.to_string(),
                    self.length.to_string(),
                    self.payload.to_string(),
                    age.to_string(),
                    self.upper_k.to_string(),
                ]);
                let out = recorder.call(call.clone())?;
                let symbols = out
                    .ok_or_else(|| mismatch(format!("{call:?}: Lean rejected")))?
                    .iter()
                    .map(|t| {
                        t.parse()
                            .map_err(|_| mismatch(format!("{call:?}: bad symbol")))
                    })
                    .collect::<Result<_, _>>()?;
                Ok(Answer::Symbols(symbols))
            }
            "full" => {
                let call = call_of(&[
                    "midpoint-rational".to_string(),
                    self.payload.to_string(),
                    self.tail_bits.to_string(),
                    p.to_string(),
                    q.to_string(),
                    age.to_string(),
                ]);
                let out = recorder.call(call.clone())?;
                match lean_outcome(&call, &out).map_err(mismatch)? {
                    Outcome::Ratio(value) => Ok(Answer::Value(value)),
                    other => Err(mismatch(format!("{call:?}: Lean returned {other:?}"))),
                }
            }
            _ => {
                let phase = if self.family == "stride" {
                    time % self.stride
                } else {
                    self.phase
                };
                let index = (u64::from(age) + self.stride - 1 - phase) / self.stride;
                let call = call_of(&[
                    "read".to_string(),
                    self.samples.to_string(),
                    index.to_string(),
                ]);
                let out = recorder.call(call.clone())?;
                let bit = match out.as_deref() {
                    Some([bit]) if bit == "0" || bit == "1" => bit == "1",
                    _ => return Err(mismatch(format!("{call:?}: Lean returned {out:?}"))),
                };
                let rho = ratio_of(p, q);
                let weight =
                    (BigRational::one() - &rho) * num_traits::pow(rho, self.stride as usize - 1);
                let sign = if bit { weight } else { -weight };
                Ok(Answer::Value((BigRational::one() + sign) / BigInt::from(2)))
            }
        }
    }
}

fn shorter_word_count(m: u32, length: u32) -> BigUint {
    (num_traits::pow(BigUint::from(m), length as usize) - 1u32) / (m - 1)
}

fn check_scenario(
    recorder: &mut Recorder,
    scenario: &Scenario,
    counts: &mut BridgeCounts,
) -> Result<(), Failure> {
    let spec = &scenario.spec;
    let started = register("start", spec)?;
    let (plan, mut state) = (&started["plan"], started["state"].clone());
    let family = spec["family"].as_str().unwrap().to_owned();
    let similarities = family == "similarities";
    let width = int_value(&state, "width");
    let stride = spec.get("stride").and_then(Value::as_u64).unwrap_or(1);
    let phase_bits = if family == "phase" && width > 0 {
        64 - (stride - 1).leading_zeros()
    } else {
        0
    };
    let horizon = int_value(spec, "horizon");
    let mut lean = LeanRegister {
        family: family.clone(),
        width,
        stride,
        phase_bits,
        tail_bits: if family == "full" {
            int_value(plan, "tail_bits")
        } else {
            0
        },
        rho: scenario.rho,
        symbols: if similarities {
            int_value(spec, "symbols")
        } else {
            2
        },
        length: if similarities {
            horizon + int_value(plan, "upper_k")
        } else {
            0
        },
        upper_k: if similarities {
            int_value(plan, "upper_k")
        } else {
            0
        },
        payload: BigUint::zero(),
        samples: BigUint::zero(),
        phase: 0,
    };
    if !similarities && plan["resources"]["phase_bits"] != json!(phase_bits) {
        return Err(mismatch(format!(
            "{family}: plan phase_bits {}",
            plan["resources"]["phase_bits"]
        )));
    }
    let history = events(scenario.seed, u64::from(lean.symbols));
    let mut last = Vec::new();
    for time in 0..=EVENTS as u64 {
        if time > 0 {
            let event = history[time as usize - 1];
            let next = register(
                "step",
                &json!({"state": state, "event": event, "time": time}),
            )?;
            counts.lean_updates += lean.step(recorder, time, event)?;
            counts.steps += 1;
            state = next["state"].clone();
            if json_nat(&state["payload"]) != Some(lean.payload.clone()) {
                return Err(mismatch(format!(
                    "{family} step {time}: Rust payload {}, Lean {}",
                    state["payload"], lean.payload
                )));
            }
        }
        last.clear();
        for age in 0..=u64::from(horizon).min(time) as u32 {
            let result = register("query", &json!({"state": state, "age": age, "time": time}))?;
            let want = lean.query(recorder, time, age)?;
            if rust_answer(&result) != Some(want.clone()) {
                return Err(mismatch(format!(
                    "{family} query at time {time}, age {age}: Rust {result}, Lean {want:?}"
                )));
            }
            counts.queries += 1;
            last.push(want);
        }
        // Without a clock, the bridge must refuse ages older than the retained word.
        if similarities {
            for age in 0..=horizon {
                if lean.payload < shorter_word_count(lean.symbols, age) {
                    if register("query", &json!({"state": state, "age": age})).is_ok() {
                        return Err(mismatch(format!(
                            "similarity query beyond retained history accepted at time {time}, age {age}"
                        )));
                    }
                    counts.guarded_queries += 1;
                }
            }
        }
    }
    // The persistent model runtime and the arena store the same Lean payload.
    let mut model = create_model_state("register", spec).map_err(|e| mismatch(format!("{e:?}")))?;
    let events: Vec<Value> = history.iter().map(|&e| json!(e)).collect();
    advance_model_state(&mut model, &events).map_err(|e| mismatch(format!("{e:?}")))?;
    if model.payload.value() != lean.payload || model.bits != width {
        return Err(mismatch(format!(
            "{family}: model payload {} differs from Lean",
            model.payload.value()
        )));
    }
    let packed = Payload::pack(&lean.payload, width).map_err(|e| mismatch(format!("{e:?}")))?;
    if packed.as_bytes() != model.payload.as_bytes() {
        return Err(mismatch(format!(
            "{family}: packed Lean payload differs from the model bytes"
        )));
    }
    let slot = Slot {
        generation: EVENTS as u64,
        payload: packed.as_bytes().to_vec(),
        receipt: [0; 12],
    };
    let raw = arena::encode(width, &slot).map_err(|e| mismatch(format!("{e:?}")))?;
    let decoded =
        arena::decode(width, &raw).ok_or_else(|| mismatch("arena slot did not decode"))?;
    if BigUint::from_bytes_be(&decoded.payload) != lean.payload {
        return Err(mismatch(format!(
            "{family}: arena payload differs from Lean"
        )));
    }
    for (age, want) in last.iter().enumerate() {
        let read =
            read_model_state(&model, Some(&json!(age))).map_err(|e| mismatch(format!("{e:?}")))?;
        if rust_answer(&read["answer"]).as_ref() != Some(want) {
            return Err(mismatch(format!(
                "{family}: model read at age {age} gave {}",
                read["answer"]
            )));
        }
        counts.model_reads += 1;
    }
    counts.scenarios += 1;
    Ok(())
}

fn check_bridge(recorder: &mut Recorder) -> Result<BridgeCounts, Failure> {
    let mut counts = BridgeCounts::default();
    for scenario in scenarios() {
        check_scenario(recorder, &scenario, &mut counts)?;
    }
    Ok(counts)
}

// ---------------------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------------------

fn kernel_text() -> String {
    fixture_text(TARGET, KERNEL)
}

fn bridge_text() -> String {
    fixture_text(TARGET, BRIDGE)
}

/// Divergences reported in the acceptance notes: Lean's `wordRead` decodes nothing past the
/// retained word, while Rust (like the Python fallback) keeps dividing below rank zero.
fn expected_divergences(divergences: &[Divergence]) {
    assert!(divergences.iter().all(|d| beyond_retained(&d.call)));
    let example = call_of(&["word-read", "3", "2", "0", "1", "1"]);
    let found = divergences.iter().find(|d| d.call == example);
    assert_eq!(
        found.map(|d| (&d.lean, &d.rust)),
        Some((
            &Outcome::Naturals(vec![]),
            &Outcome::Naturals(vec![BigInt::from(1)])
        )),
        "word-read 3 2 0 1 1"
    );
}

#[test]
fn kernel_commands_refine_lean() {
    let (counts, divergences) =
        check_fixture(&kernel_text(), check_kernel).expect("kernel refinement");
    let summary: Vec<(&str, usize, usize)> = counts
        .by_command
        .iter()
        .map(|(c, n, r)| (c.as_str(), *n, *r))
        .collect();
    for divergence in &divergences {
        println!("beyond retained history: {divergence:?}");
    }
    assert_eq!(divergences.len(), 8);
    expected_divergences(&divergences);
    assert_eq!(
        summary,
        [
            ("push", 282, 4),
            ("midpoint", 453, 2),
            ("midpoint-rational", 1310, 9),
            ("read", 23, 3),
            ("word-push", 199, 6),
            ("word-read", 424, 3),
        ]
    );
}

#[test]
fn register_bridge_refines_lean() {
    let counts = check_fixture(&bridge_text(), check_bridge).expect("bridge refinement");
    assert_eq!(
        counts,
        BridgeCounts {
            scenarios: 6,
            steps: 120,
            lean_updates: 82,
            queries: 580,
            guarded_queries: 6,
            model_reads: 31
        }
    );
}

fn lines(text: &str) -> Vec<String> {
    text.lines().map(str::to_owned).collect()
}

fn joined(lines: &[String]) -> String {
    lines.join("\n") + "\n"
}

fn key_at(line: &str) -> Key {
    parse_rows(line).unwrap().remove(0).0
}

#[test]
fn kernel_fixture_rejects_missing_extra_duplicate_misordered_and_altered_rows() {
    let base = lines(&kernel_text());
    let check = |lines: &[String]| {
        check_fixture(&joined(lines), check_kernel)
            .map(|_| ())
            .unwrap_err()
    };

    let mut dropped = base.clone();
    dropped.remove(10);
    assert_eq!(
        check(&dropped),
        Rejection::Keyed(KeyedError::Missing {
            key: key_at(&base[10])
        })
    );
    let mut duplicated = base.clone();
    duplicated.insert(12, base[10].clone());
    assert_eq!(
        check(&duplicated),
        Rejection::Keyed(KeyedError::Duplicate {
            key: key_at(&base[10]),
            first: 10,
            second: 12
        })
    );
    let mut extra = base.clone();
    extra.insert(
        3,
        json!({"in": ["push", "0", "7", "0"], "out": ["0"]}).to_string(),
    );
    assert_eq!(
        check(&extra),
        Rejection::Keyed(KeyedError::Extra {
            key: call_of(&["push", "0", "7", "0"]),
            position: 3
        })
    );
    let mut swapped = base.clone();
    swapped.swap(10, 11);
    assert_eq!(
        check(&swapped),
        Rejection::Keyed(KeyedError::Misordered {
            position: 10,
            expected: key_at(&base[10]),
            found: key_at(&base[11])
        })
    );
    let alter = |needle: &Key, out: Value| {
        let mut lines = base.clone();
        let at = lines.iter().position(|l| key_at(l) == *needle).unwrap();
        lines[at] = json!({"in": needle, "out": out}).to_string();
        check(&lines)
    };
    // push 5 3 1 = 3 (mod 8), midpoint 1 0 = 1/2, word-push 3 2 1 0 = 4.
    assert!(matches!(
        alter(&call_of(&["push", "5", "3", "1"]), json!(["11"])),
        Rejection::Mismatch(_)
    ));
    assert!(matches!(
        alter(&call_of(&["push", "5", "3", "1"]), Value::Null),
        Rejection::Mismatch(_)
    ));
    assert!(matches!(
        alter(&call_of(&["midpoint", "1", "0"]), json!(["1", "4"])),
        Rejection::Mismatch(_)
    ));
    assert!(matches!(
        alter(&call_of(&["midpoint", "2", "0"]), json!(["3", "2"])),
        Rejection::Mismatch(_)
    ));
    assert!(matches!(
        alter(&call_of(&["word-push", "3", "2", "1", "0"]), json!(["5"])),
        Rejection::Mismatch(_)
    ));
    assert!(matches!(
        alter(&call_of(&["read", "1", "4096"]), json!(["0"])),
        Rejection::Mismatch(_)
    ));
    let mut bad = base.clone();
    bad[0] = "{\"in\":[\"push\",\"0\",\"0\",\"0\"]}".into();
    assert!(matches!(check(&bad), Rejection::Malformed(_)));
    bad[0] = "{\"in\":[\"push\",0,\"0\",\"0\"],\"out\":[\"0\"]}".into();
    assert!(matches!(check(&bad), Rejection::Malformed(_)));
}

#[test]
fn bridge_fixture_rejects_missing_extra_duplicate_misordered_and_altered_rows() {
    let base = lines(&bridge_text());
    let check = |lines: &[String]| {
        check_fixture(&joined(lines), check_bridge)
            .map(|_| ())
            .unwrap_err()
    };
    let last = base.len() - 1;

    let mut dropped = base.clone();
    dropped.remove(last);
    assert_eq!(
        check(&dropped),
        Rejection::Keyed(KeyedError::Missing {
            key: key_at(&base[last])
        })
    );
    let mut duplicated = base.clone();
    duplicated.push(base[0].clone());
    assert_eq!(
        check(&duplicated),
        Rejection::Keyed(KeyedError::Duplicate {
            key: key_at(&base[0]),
            first: 0,
            second: base.len()
        })
    );
    let mut extra = base.clone();
    extra.push(json!({"in": ["read", "0", "9"], "out": ["0"]}).to_string());
    assert!(matches!(
        check(&extra),
        Rejection::Keyed(KeyedError::Extra { position, .. }) if position == base.len()
    ));
    let mut swapped = base.clone();
    swapped.swap(0, 1);
    assert_eq!(
        check(&swapped),
        Rejection::Keyed(KeyedError::Misordered {
            position: 0,
            expected: key_at(&base[0]),
            found: key_at(&base[1])
        })
    );
    // Flip the first Lean push result and the first word-push result.
    for command in ["push", "word-push"] {
        let mut altered = base.clone();
        let at = altered
            .iter()
            .position(|l| key_at(l)[0] == command)
            .unwrap();
        let (key, out) = parse_rows(&altered[at]).unwrap().remove(0);
        let value: BigUint = out.unwrap()[0].parse().unwrap();
        altered[at] = json!({"in": key, "out": [(value ^ BigUint::one()).to_string()]}).to_string();
        assert!(
            matches!(check(&altered), Rejection::Mismatch(_)),
            "{command}"
        );
    }
    let mut altered = base.clone();
    let at = altered.iter().position(|l| key_at(l)[0] == "read").unwrap();
    let (key, out) = parse_rows(&altered[at]).unwrap().remove(0);
    let flipped = if out.unwrap()[0] == "0" { "1" } else { "0" };
    altered[at] = json!({"in": key, "out": [flipped]}).to_string();
    assert!(matches!(check(&altered), Rejection::Mismatch(_)));
}

#[test]
fn recipes_expand_to_exact_arguments() {
    assert_eq!(expand("17"), ["17"]);
    assert_eq!(expand("2^64-1"), ["18446744073709551615"]);
    assert_eq!(expand("2^64+1"), ["18446744073709551617"]);
    assert_eq!(expand("3^2"), ["9"]);
    assert_eq!(expand("rep:3:7"), ["7", "7", "7"]);
    assert_eq!(expand("2^4096")[0].len(), 1234);
}

#[test]
fn fixtures_are_at_most_64_kib() {
    assert!(assert_fixture_sizes(TARGET) >= 2);
}

/// Run the built `bounded` executable for every call and compare with the fixtures and Rust.
/// Set `TASKMEM_LEAN_PROJECT` to the manuscript directory after `lake build`; add
/// `TASKMEM_WRITE_FIXTURES=1` to rewrite the checked-in chunks instead of comparing.
#[test]
#[ignore = "needs a built Lean project in TASKMEM_LEAN_PROJECT"]
fn live_lean_kernel_matches_fixtures() {
    let binary = lean_project().join(".lake/build/bin/bounded");
    assert!(
        binary.is_file(),
        "{} is missing; run lake build",
        binary.display()
    );
    let mut recorder = Recorder::new(Source::Live(binary.clone()));
    let (_, divergences) = check_kernel(&mut recorder).expect("live kernel refinement");
    expected_divergences(&divergences);
    sync_fixture(TARGET, KERNEL, &recorder.text());
    let mut recorder = Recorder::new(Source::Live(binary));
    check_bridge(&mut recorder).expect("live bridge refinement");
    sync_fixture(TARGET, BRIDGE, &recorder.text());
}
