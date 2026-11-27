//! Finite deterministic memory constructions for explicit, total machines.
//!
//! Port of `taskmem/machines.py` (`run`) and of the `machine` family hooks in
//! `taskmem/model_store.py` (`model_create`, `model_advance`, `model_read`).
//! States and transition entries are zero-based integers; transition columns
//! follow `alphabet`. Outputs are arbitrary finite JSON values, compared and
//! hashed through Python's canonical `json.dumps` text.

use std::collections::{BTreeMap, HashMap, HashSet};

use num_bigint::BigUint;
use num_traits::ToPrimitive;
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};

use crate::domain::StoreResult;
use crate::math::theory::num::{fj, ij, invalid, py_float, py_float_repr, py_int};

const MAX_STATES: usize = 128;
const MAX_ALPHABET: usize = 32;
const MAX_CANDIDATES: usize = 8;
const MAX_PRODUCT: u64 = 1_000_000;
const MAX_REACHABLE: usize = 4096;
/// `machines.MAX_EVENTS`: the batch-advance limit for machine models.
pub(crate) const MAX_EVENTS: usize = 100_000;
const MAX_OUTPUT_BYTES: usize = 4096;
const MAX_DEPTH: usize = 16;
const MAX_COVER_SEARCH_STATES: usize = 4;
const MAX_COVER_SEARCH_CELLS: usize = 4;
const MAX_MONOID_STATES: usize = 8;
const MAX_MONOID_EFFECTS: usize = 256;
const MAX_SAMPLES: usize = 4096;
/// Python's `int` to `str` digit limit; `json.dumps` raises beyond it.
const MAX_INT_DIGITS: usize = 4300;
/// Python `check` frames `_json` can use before `RecursionError` (calibrated
/// against `present` called from module level). A value nested `d` lists deep
/// needs `d + 1` frames; a dict needs one more for its key-check generator.
const MAX_CHECK_FRAMES: usize = 995;
/// Packed joint states use seven bits per machine state (states are below 128).
const STATE_BITS: u32 = 7;
const STATE_MASK: u64 = (1 << STATE_BITS) - 1;
const OLD_SHIFT: u32 = 56;

// ---------------------------------------------------------------------------
// Canonical JSON (Python `json.dumps(sort_keys=True, separators=(',', ':'),
// ensure_ascii=True, allow_nan=False)`), written without recursion.

/// Canonical text and the deepest Python `check` frame the value needs, or
/// `None` when Python's encoder raises (non-finite float, int over 4300 digits).
fn dumps(value: &Value) -> Option<(String, usize)> {
    enum Item<'a> {
        Value(&'a Value, usize),
        Text(&'static str),
        Key(&'a str),
    }
    let mut out = String::new();
    let mut frames = 0;
    let mut stack = vec![Item::Value(value, 1)];
    while let Some(item) = stack.pop() {
        match item {
            Item::Text(text) => out.push_str(text),
            Item::Key(key) => {
                write_json_str(&mut out, key);
                out.push(':');
            }
            Item::Value(value, depth) => {
                frames = frames.max(depth);
                match value {
                    Value::Null => out.push_str("null"),
                    Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
                    Value::Number(_) => out.push_str(&number_text(value)?),
                    Value::String(s) => write_json_str(&mut out, s),
                    Value::Array(items) => {
                        out.push('[');
                        stack.push(Item::Text("]"));
                        for (i, item) in items.iter().enumerate().rev() {
                            stack.push(Item::Value(item, depth + 1));
                            if i > 0 {
                                stack.push(Item::Text(","));
                            }
                        }
                    }
                    Value::Object(map) => {
                        frames = frames.max(depth + 1);
                        out.push('{');
                        stack.push(Item::Text("}"));
                        let mut entries: Vec<(&String, &Value)> = map.iter().collect();
                        entries.sort_unstable_by(|a, b| a.0.cmp(b.0));
                        for (i, (key, item)) in entries.into_iter().enumerate().rev() {
                            stack.push(Item::Value(item, depth + 1));
                            stack.push(Item::Key(key));
                            if i > 0 {
                                stack.push(Item::Text(","));
                            }
                        }
                    }
                }
            }
        }
    }
    Some((out, frames))
}

/// Python `repr` of a JSON number as `json.loads` would type it.
fn number_text(value: &Value) -> Option<String> {
    if let Some(int) = py_int(value) {
        let text = int.to_string();
        return (text.trim_start_matches('-').len() <= MAX_INT_DIGITS).then_some(text);
    }
    py_float(value).filter(|x| x.is_finite()).map(py_float_repr)
}

/// A JSON string literal with `ensure_ascii=True` escapes.
pub(crate) fn write_json_str(out: &mut String, text: &str) {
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
            ' '..='~' => out.push(c),
            c => {
                let code = c as u32;
                if code >= 0x10000 {
                    let v = code - 0x10000;
                    out.push_str(&format!(
                        "\\u{:04x}\\u{:04x}",
                        0xd800 | (v >> 10),
                        0xdc00 | (v & 0x3ff)
                    ));
                } else {
                    out.push_str(&format!("\\u{code:04x}"));
                }
            }
        }
    }
    out.push('"');
}

/// `json.loads(json.dumps(value))` for a value `dumps` accepted: ints and
/// floats take their Python text. Depth is bounded by `MAX_CHECK_FRAMES`.
fn normalize(value: &Value) -> StoreResult<Value> {
    Ok(match value {
        Value::Number(_) => match py_int(value) {
            Some(int) => ij(&int),
            None => fj(py_float(value).ok_or_else(|| invalid("invalid JSON output"))?)?,
        },
        Value::Array(items) => {
            Value::Array(items.iter().map(normalize).collect::<StoreResult<_>>()?)
        }
        Value::Object(map) => Value::Object(
            map.iter()
                .map(|(k, v)| Ok((k.clone(), normalize(v)?)))
                .collect::<StoreResult<Map<_, _>>>()?,
        ),
        other => other.clone(),
    })
}

/// `_json`: the canonical text of an output value, within the size limit.
fn output_json(value: &Value) -> StoreResult<String> {
    match dumps(value) {
        Some((text, frames)) if frames <= MAX_CHECK_FRAMES => {
            if text.len() > MAX_OUTPUT_BYTES {
                Err(invalid("output exceeds size limit"))
            } else {
                Ok(text)
            }
        }
        _ => Err(invalid("invalid JSON output")),
    }
}

/// `_canonical`: canonical text of an arbitrary value.
fn canonical(value: &Value) -> StoreResult<String> {
    dumps(value)
        .map(|(text, _)| text)
        .ok_or_else(|| invalid("value is not JSON"))
}

fn sha256_hex(text: &str) -> String {
    Sha256::digest(text.as_bytes())
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

// ---------------------------------------------------------------------------
// Argument validation.

fn bit_length(value: usize) -> u32 {
    usize::BITS - value.leading_zeros()
}

/// `_object`: a JSON object with exactly `keys`.
fn exact<'a>(value: &'a Value, keys: &[&str], name: &str) -> StoreResult<&'a Map<String, Value>> {
    match value {
        Value::Object(map)
            if map.len() == keys.len() && keys.iter().all(|k| map.contains_key(*k)) =>
        {
            Ok(map)
        }
        _ => Err(invalid(format!(
            "{name} must have exactly {}",
            keys.join(", ")
        ))),
    }
}

/// `_int`: a non-bool integer in `[0, upper)`.
fn int_below(value: &Value, name: &str, upper: usize) -> StoreResult<usize> {
    py_int(value)
        .and_then(|v| v.to_usize())
        .filter(|v| *v < upper)
        .ok_or_else(|| invalid(format!("{name} must be an integer in [0, {upper})")))
}

fn alphabet(value: &Value) -> StoreResult<Vec<String>> {
    let error =
        || invalid("alphabet must be a nonempty list of unique nonempty strings, at most 32");
    let items = value
        .as_array()
        .filter(|a| (1..=MAX_ALPHABET).contains(&a.len()))
        .ok_or_else(error)?;
    let mut seen = HashSet::new();
    let mut result = Vec::with_capacity(items.len());
    for item in items {
        match item {
            Value::String(s) if !s.is_empty() && seen.insert(s.as_str()) => result.push(s.clone()),
            _ => return Err(error()),
        }
    }
    Ok(result)
}

fn event_indices(alphabet: &[String]) -> HashMap<&str, usize> {
    alphabet
        .iter()
        .enumerate()
        .map(|(i, e)| (e.as_str(), i))
        .collect()
}

/// `_events`
fn events(value: &Value, alphabet: &[String]) -> StoreResult<Vec<usize>> {
    let items = value
        .as_array()
        .filter(|a| a.len() <= MAX_EVENTS)
        .ok_or_else(|| invalid("events must be a list within the event limit"))?;
    let indices = event_indices(alphabet);
    items
        .iter()
        .map(|event| {
            event
                .as_str()
                .and_then(|s| indices.get(s).copied())
                .ok_or_else(|| invalid("event is not in alphabet"))
        })
        .collect()
}

/// A validated machine with normalized outputs and their canonical keys.
struct Machine {
    initial: usize,
    transitions: Vec<Vec<usize>>,
    outputs: Vec<Value>,
    keys: Vec<String>,
}

impl Machine {
    /// `_machine`
    fn parse(value: &Value, width: usize) -> StoreResult<Self> {
        let map = exact(value, &["initial", "transitions", "outputs"], "machine")?;
        let rows = map["transitions"]
            .as_array()
            .filter(|r| (1..=MAX_STATES).contains(&r.len()))
            .ok_or_else(|| invalid("machine must have 1 to 128 states"))?;
        let n = rows.len();
        let initial = int_below(&map["initial"], "initial", n)?;
        let outputs = map["outputs"]
            .as_array()
            .filter(|o| o.len() == n)
            .ok_or_else(|| invalid("outputs must have one value per state"))?;
        let keys = outputs
            .iter()
            .map(output_json)
            .collect::<StoreResult<Vec<_>>>()?;
        let mut transitions = Vec::with_capacity(n);
        for row in rows {
            let row = row
                .as_array()
                .filter(|r| r.len() == width)
                .ok_or_else(|| invalid("each transition row must match the alphabet"))?;
            transitions.push(
                row.iter()
                    .map(|x| int_below(x, "transition", n))
                    .collect::<StoreResult<Vec<_>>>()?,
            );
        }
        let outputs = outputs
            .iter()
            .map(normalize)
            .collect::<StoreResult<Vec<_>>>()?;
        Ok(Machine {
            initial,
            transitions,
            outputs,
            keys,
        })
    }

    fn to_value(&self) -> Value {
        json!({"initial": self.initial, "transitions": self.transitions, "outputs": self.outputs})
    }

    /// `_reachable`: breadth-first from the initial state.
    fn reachable(&self) -> Vec<usize> {
        let mut seen = vec![false; self.transitions.len()];
        seen[self.initial] = true;
        let mut found = vec![self.initial];
        let mut i = 0;
        while i < found.len() {
            for &dest in &self.transitions[found[i]] {
                if !seen[dest] {
                    seen[dest] = true;
                    found.push(dest);
                }
            }
            i += 1;
        }
        found
    }
}

// ---------------------------------------------------------------------------
// present, quotient, monoid, effect, compose.

fn present(machine: &Machine) -> Value {
    let mut index: HashMap<&str, usize> = HashMap::new();
    let mut classes: Vec<Vec<usize>> = Vec::new();
    for state in machine.reachable() {
        let next = classes.len();
        let i = *index.entry(machine.keys[state].as_str()).or_insert(next);
        if i == next {
            classes.push(Vec::new());
        }
        classes[i].push(state);
    }
    let outputs: Vec<&Value> = classes.iter().map(|c| &machine.outputs[c[0]]).collect();
    json!({"classes": classes, "outputs": outputs, "bits": bit_length(classes.len() - 1)})
}

struct Quotient {
    initial: usize,
    transitions: Vec<Vec<usize>>,
    outputs: Vec<Value>,
    classes: Vec<Vec<usize>>,
    reachable: Vec<usize>,
}

impl Quotient {
    /// `_quotient`: Moore refinement with ids assigned in breadth-first order.
    fn new(machine: &Machine) -> Self {
        let reachable = machine.reachable();
        let mut output_ids: HashMap<&str, usize> = HashMap::new();
        let mut output_id = vec![0; machine.transitions.len()];
        for &s in &reachable {
            let next = output_ids.len();
            output_id[s] = *output_ids.entry(machine.keys[s].as_str()).or_insert(next);
        }
        let mut classes = vec![0usize; machine.transitions.len()];
        let count = loop {
            let mut ids: HashMap<(usize, Vec<usize>), usize> = HashMap::new();
            let mut new = vec![0usize; machine.transitions.len()];
            for &s in &reachable {
                let key = (
                    output_id[s],
                    machine.transitions[s].iter().map(|&t| classes[t]).collect(),
                );
                let next = ids.len();
                new[s] = *ids.entry(key).or_insert(next);
            }
            if new == classes {
                break ids.len();
            }
            classes = new;
        };
        let mut members = vec![Vec::new(); count];
        for &s in &reachable {
            members[classes[s]].push(s);
        }
        let representatives: Vec<usize> = members.iter().map(|m| m[0]).collect();
        Quotient {
            initial: classes[machine.initial],
            transitions: representatives
                .iter()
                .map(|&s| machine.transitions[s].iter().map(|&t| classes[t]).collect())
                .collect(),
            outputs: representatives
                .iter()
                .map(|&s| machine.outputs[s].clone())
                .collect(),
            classes: members,
            reachable,
        }
    }

    fn to_value(&self) -> Value {
        json!({"initial": self.initial, "transitions": self.transitions, "outputs": self.outputs,
               "classes": self.classes, "reachable": self.reachable,
               "bits": bit_length(self.transitions.len() - 1)})
    }

    fn basis(&self, alphabet: &[String]) -> StoreResult<(String, Value)> {
        let value = self.to_value();
        let text = canonical(&json!({"alphabet": alphabet, "quotient": value}))?;
        Ok((sha256_hex(&text), value))
    }
}

fn monoid(alphabet: &[String], machine: &Machine) -> StoreResult<Value> {
    let q = Quotient::new(machine);
    let n = q.transitions.len();
    if n > MAX_MONOID_STATES || alphabet.len() > 8 {
        return Err(invalid(
            "unsupported: monoid enumeration is limited to 8 quotient states and 8 events",
        ));
    }
    let mut effects: Vec<Vec<usize>> = vec![(0..n).collect()];
    let mut witnesses: Vec<Vec<&str>> = vec![Vec::new()];
    let mut indexes: HashMap<Vec<usize>, usize> = HashMap::from([(effects[0].clone(), 0)]);
    let mut i = 0;
    while i < effects.len() {
        for (event, symbol) in alphabet.iter().enumerate() {
            let dest: Vec<usize> = effects[i]
                .iter()
                .map(|&s| q.transitions[s][event])
                .collect();
            if !indexes.contains_key(&dest) {
                if effects.len() >= MAX_MONOID_EFFECTS {
                    return Err(invalid(
                        "unsupported: transition monoid exceeds 256 effects",
                    ));
                }
                indexes.insert(dest.clone(), effects.len());
                effects.push(dest);
                let mut witness = witnesses[i].clone();
                witness.push(symbol);
                witnesses.push(witness);
            }
        }
        i += 1;
    }
    let mut product = Vec::with_capacity(effects.len());
    for left in &effects {
        let mut row = Vec::with_capacity(effects.len());
        for right in &effects {
            let composed: Vec<usize> = left.iter().map(|&s| right[s]).collect();
            row.push(
                *indexes
                    .get(&composed)
                    .ok_or_else(|| invalid("transition monoid is not closed"))?,
            );
        }
        product.push(row);
    }
    let outputs: Vec<&Value> = effects.iter().map(|e| &q.outputs[e[q.initial]]).collect();
    let (basis, quotient) = q.basis(alphabet)?;
    Ok(
        json!({"basis": basis, "quotient": quotient, "effects": effects, "witnesses": witnesses,
              "product": product, "identity": 0, "outputs": outputs,
              "bits": bit_length(effects.len() - 1)}),
    )
}

fn compose(args: &Map<String, Value>) -> StoreResult<Value> {
    let (left, right) = (&args["left"], &args["right"]);
    let mut mappings = Vec::with_capacity(2);
    for effect in [left, right] {
        let map = exact(effect, &["basis", "mapping"], "effect")?;
        let basis_ok = map["basis"].as_str().is_some_and(|b| {
            b.len() == 64 && b.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'))
        });
        if !basis_ok {
            return Err(invalid("invalid effect basis"));
        }
        let mapping = map["mapping"]
            .as_array()
            .filter(|m| (1..=MAX_STATES).contains(&m.len()))
            .ok_or_else(|| invalid("invalid effect mapping"))?;
        let states = mapping
            .iter()
            .map(|s| int_below(s, "effect state", mapping.len()))
            .collect::<StoreResult<Vec<_>>>()?;
        mappings.push((map["basis"].as_str().unwrap_or_default(), states));
    }
    let (left_basis, left_map) = &mappings[0];
    let (right_basis, right_map) = &mappings[1];
    if left_basis != right_basis || left_map.len() != right_map.len() {
        return Err(invalid("effect bases differ"));
    }
    let mapping: Vec<usize> = left_map.iter().map(|&s| right_map[s]).collect();
    Ok(json!({"basis": left_basis, "mapping": mapping}))
}

// ---------------------------------------------------------------------------
// window

fn window(
    alphabet: &[String],
    initial: &Value,
    edges: &Value,
    depth: &Value,
) -> StoreResult<Value> {
    let width = alphabet.len();
    let initial = int_below(initial, "initial", width)?;
    let depth = py_int(depth)
        .and_then(|d| d.to_usize())
        .filter(|d| *d <= MAX_DEPTH)
        .ok_or_else(|| invalid("depth must be an integer from 0 to 16"))?;
    let edge_error = || invalid("edges must be a square boolean matrix");
    let rows = edges
        .as_array()
        .filter(|r| r.len() == width)
        .ok_or_else(edge_error)?;
    let mut matrix = Vec::with_capacity(width);
    for row in rows {
        let row = row
            .as_array()
            .filter(|r| r.len() == width)
            .ok_or_else(edge_error)?;
        matrix.push(
            row.iter()
                .map(Value::as_bool)
                .collect::<Option<Vec<bool>>>()
                .ok_or_else(edge_error)?,
        );
    }
    if !matrix[initial][initial] {
        return Err(invalid("initial observation must have a self-loop"));
    }
    let first = vec![initial; depth + 1];
    let mut blocks = vec![first.clone()];
    let mut indexes: HashMap<Vec<usize>, usize> = HashMap::from([(first, 0)]);
    let mut transitions = Vec::new();
    let mut i = 0;
    while i < blocks.len() {
        let block = blocks[i].clone();
        let mut row = Vec::with_capacity(width);
        for (symbol, &edge) in matrix[block[0]].iter().enumerate() {
            let dest = if edge {
                let mut dest = Vec::with_capacity(block.len());
                dest.push(symbol);
                dest.extend_from_slice(&block[..block.len() - 1]);
                dest
            } else {
                block.clone()
            };
            let index = match indexes.get(&dest) {
                Some(&index) => index,
                None => {
                    if blocks.len() >= MAX_STATES {
                        return Err(invalid("window states exceed machine limit"));
                    }
                    indexes.insert(dest.clone(), blocks.len());
                    blocks.push(dest);
                    blocks.len() - 1
                }
            };
            row.push(index);
        }
        transitions.push(row);
        i += 1;
    }
    let outputs: Vec<Vec<&str>> = blocks
        .iter()
        .map(|b| b.iter().map(|&s| alphabet[s].as_str()).collect())
        .collect();
    Ok(json!({"initial": 0, "transitions": transitions, "outputs": outputs}))
}

// ---------------------------------------------------------------------------
// cover_verify, cover_synthesize

struct CoverData {
    world: Machine,
    /// Domain size per query.
    domains: Vec<usize>,
    /// `allowed[state][query]` as a bit set of answer indices.
    allowed: Vec<Vec<u64>>,
}

impl CoverData {
    /// `_cover_data`
    fn parse(
        alphabet: &[String],
        world: &Value,
        answers: &Value,
        acceptable: &Value,
    ) -> StoreResult<Self> {
        let world = Machine::parse(world, alphabet.len())?;
        let domains = answers
            .as_array()
            .filter(|a| (1..=16).contains(&a.len()))
            .and_then(|a| {
                a.iter()
                    .map(|row| row.as_array().filter(|r| (1..=32).contains(&r.len())))
                    .collect::<Option<Vec<_>>>()
            })
            .ok_or_else(|| {
                invalid("answers must contain 1 to 16 nonempty domains of at most 32 values")
            })?;
        for domain in &domains {
            let keys = domain
                .iter()
                .map(output_json)
                .collect::<StoreResult<Vec<_>>>()?;
            if keys.iter().collect::<HashSet<_>>().len() != keys.len() {
                return Err(invalid("answer values must be unique within each domain"));
            }
        }
        let states = acceptable
            .as_array()
            .filter(|a| a.len() == world.transitions.len())
            .ok_or_else(|| invalid("acceptable must have one entry per world state"))?;
        let mut allowed = Vec::with_capacity(states.len());
        for state in states {
            let state = state
                .as_array()
                .filter(|s| s.len() == domains.len())
                .ok_or_else(|| invalid("acceptable must have one entry per query"))?;
            let mut row = Vec::with_capacity(domains.len());
            for (choices, domain) in state.iter().zip(&domains) {
                let choices = choices
                    .as_array()
                    .ok_or_else(|| invalid("acceptable choices must be lists of answer indices"))?;
                let indices = choices
                    .iter()
                    .map(|c| int_below(c, "answer index", domain.len()))
                    .collect::<StoreResult<Vec<_>>>()?;
                let mut set = 0u64;
                for &i in &indices {
                    if set & (1 << i) != 0 {
                        return Err(invalid("duplicate answer index"));
                    }
                    set |= 1 << i;
                }
                row.push(set);
            }
            allowed.push(row);
        }
        Ok(CoverData {
            world,
            domains: domains.iter().map(|d| d.len()).collect(),
            allowed,
        })
    }

    /// `_centers`: the least commonly allowed answer per query, if any.
    fn centers(&self, cell: impl Iterator<Item = usize> + Clone) -> Option<Vec<usize>> {
        let mut result = Vec::with_capacity(self.domains.len());
        for (query, &size) in self.domains.iter().enumerate() {
            let mut common = if size >= 64 {
                u64::MAX
            } else {
                (1u64 << size) - 1
            };
            for state in cell.clone() {
                common &= self.allowed[state][query];
            }
            if common == 0 {
                return None;
            }
            result.push(common.trailing_zeros() as usize);
        }
        Some(result)
    }
}

fn cover_verify(alphabet: &[String], data: &CoverData, cover: &Value) -> StoreResult<Value> {
    let map = exact(cover, &["initial", "transitions", "cells"], "cover")?;
    let cells = map["cells"]
        .as_array()
        .filter(|c| (1..=MAX_STATES).contains(&c.len()))
        .ok_or_else(|| invalid("cover must have 1 to 128 cells"))?;
    let initial = int_below(&map["initial"], "cover initial", cells.len())?;
    let n = data.world.transitions.len();
    let mut normalized: Vec<Vec<bool>> = Vec::with_capacity(cells.len());
    for cell in cells {
        let cell = cell
            .as_array()
            .ok_or_else(|| invalid("each cell must be a list"))?;
        let members = cell
            .iter()
            .map(|x| int_below(x, "cell state", n))
            .collect::<StoreResult<Vec<_>>>()?;
        let mut set = vec![false; n];
        for &m in &members {
            if set[m] {
                return Err(invalid("duplicate cell state"));
            }
            set[m] = true;
        }
        normalized.push(set);
    }
    let rows = map["transitions"]
        .as_array()
        .filter(|r| r.len() == cells.len())
        .ok_or_else(|| invalid("cover transitions must have one row per cell"))?;
    let mut transitions = Vec::with_capacity(rows.len());
    for row in rows {
        let row = row
            .as_array()
            .filter(|r| r.len() == alphabet.len())
            .ok_or_else(|| invalid("cover transition rows must match alphabet"))?;
        transitions.push(
            row.iter()
                .map(|x| int_below(x, "cover transition", cells.len()))
                .collect::<StoreResult<Vec<_>>>()?,
        );
    }
    let mut failures = Vec::new();
    if !normalized[initial][data.world.initial] {
        failures.push(json!({"kind": "initial"}));
    }
    let mut centers = Vec::with_capacity(normalized.len());
    for (i, cell) in normalized.iter().enumerate() {
        let members = (0..n).filter(|&s| cell[s]);
        let center = data.centers(members.clone());
        if center.is_none() {
            failures.push(json!({"kind": "answer", "cell": i}));
        }
        centers.push(center);
        for (event, &dest) in transitions[i].iter().enumerate() {
            for state in members.clone() {
                if !normalized[dest][data.world.transitions[state][event]] {
                    failures.push(json!({"kind": "transition", "cell": i, "state": state, "event": alphabet[event]}));
                }
            }
        }
    }
    Ok(json!({"valid": failures.is_empty(), "centers": centers, "failures": failures}))
}

fn cover_synthesize(
    alphabet: &[String],
    data: &CoverData,
    max_cells: &Value,
) -> StoreResult<Value> {
    let n = data.world.transitions.len();
    let max_cells = py_int(max_cells)
        .and_then(|m| m.to_usize())
        .filter(|m| (1..=MAX_COVER_SEARCH_CELLS).contains(m));
    let max_cells = match max_cells {
        Some(m) if n <= MAX_COVER_SEARCH_STATES && alphabet.len() <= 8 => m,
        _ => {
            return Err(invalid(
                "unsupported: synthesis is limited to 4 world states, 4 cells, and 8 events",
            ));
        }
    };
    let members = |mask: u32| (0..n).filter(move |&i| mask & (1 << i) != 0);
    let cells: Vec<u32> = (1u32..(1 << n))
        .filter(|&mask| data.centers(members(mask)).is_some())
        .collect();
    let world = &data.world;
    for size in 1..=max_cells.min(cells.len()) {
        let mut chosen: Vec<usize> = (0..size).collect();
        loop {
            let selected: Vec<u32> = chosen.iter().map(|&i| cells[i]).collect();
            if let Some(initial) = selected.iter().position(|&c| c & (1 << world.initial) != 0) {
                let mut transitions = Vec::with_capacity(size);
                'cells: for &cell in &selected {
                    let mut row = Vec::with_capacity(alphabet.len());
                    for event in 0..alphabet.len() {
                        let image = members(cell)
                            .fold(0u32, |acc, s| acc | (1 << world.transitions[s][event]));
                        match selected.iter().position(|&c| image & !c == 0) {
                            Some(dest) => row.push(dest),
                            None => break 'cells,
                        }
                    }
                    transitions.push(row);
                }
                if transitions.len() == size {
                    let cell_lists: Vec<Vec<usize>> =
                        selected.iter().map(|&c| members(c).collect()).collect();
                    let centers: Vec<Option<Vec<usize>>> =
                        selected.iter().map(|&c| data.centers(members(c))).collect();
                    return Ok(json!({"feasible": true,
                        "cover": {"initial": initial, "transitions": transitions, "cells": cell_lists},
                        "centers": centers, "bits": bit_length(size - 1)}));
                }
            }
            // Next combination in lexicographic order.
            let Some(i) = (0..size)
                .rev()
                .find(|&i| chosen[i] < cells.len() - size + i)
            else {
                break;
            };
            chosen[i] += 1;
            for j in i + 1..size {
                chosen[j] = chosen[j - 1] + 1;
            }
        }
    }
    Ok(json!({"feasible": false, "cover": null, "centers": null, "bits": null}))
}

// ---------------------------------------------------------------------------
// static_migration

fn static_migration(samples: &Value) -> StoreResult<Value> {
    let samples = samples
        .as_array()
        .filter(|s| s.len() <= MAX_SAMPLES)
        .ok_or_else(|| invalid("samples must be a list of at most 4096 pairs"))?;
    struct Fiber<'a> {
        old: &'a Value,
        values: Vec<&'a Value>,
        indices: HashMap<String, usize>,
    }
    let mut order: Vec<Fiber> = Vec::new();
    let mut fibers: HashMap<String, usize> = HashMap::new();
    let mut codes = Vec::with_capacity(samples.len());
    for pair in samples {
        let pair = pair
            .as_array()
            .filter(|p| p.len() == 2)
            .ok_or_else(|| invalid("each sample must be an [old, new] pair"))?;
        let old_key = output_json(&pair[0])?;
        let new_key = output_json(&pair[1])?;
        let index = *fibers.entry(old_key).or_insert_with(|| {
            order.push(Fiber {
                old: &pair[0],
                values: Vec::new(),
                indices: HashMap::new(),
            });
            order.len() - 1
        });
        let fiber = &mut order[index];
        let next = fiber.values.len();
        let code = *fiber.indices.entry(new_key).or_insert(next);
        if code == next {
            fiber.values.push(&pair[1]);
        }
        codes.push(code);
    }
    let width = order.iter().map(|f| f.values.len()).max().unwrap_or(0);
    let result = order
        .iter()
        .map(|f| {
            let values = f
                .values
                .iter()
                .map(|v| normalize(v))
                .collect::<StoreResult<Vec<_>>>()?;
            Ok(json!({"old": normalize(f.old)?, "values": values}))
        })
        .collect::<StoreResult<Vec<_>>>()?;
    Ok(
        json!({"fibers": result, "codes": codes, "bits": bit_length(width.saturating_sub(1)),
              "sample_count": samples.len()}),
    )
}

// ---------------------------------------------------------------------------
// plan and its compiled portfolio (start, step, decode, model hooks).

fn pack(states: impl Iterator<Item = usize>) -> u64 {
    states.enumerate().fold(0, |acc, (i, s)| {
        acc | ((s as u64) << (STATE_BITS * i as u32))
    })
}

fn unpack(vector: u64, i: usize) -> usize {
    ((vector >> (STATE_BITS * i as u32)) & STATE_MASK) as usize
}

/// `_plan`: the joint reachable codebook over the old machine and candidates.
fn plan(alphabet: Vec<String>, old: &Value, candidates: &Value) -> StoreResult<Value> {
    let candidates = candidates
        .as_array()
        .filter(|c| (1..=MAX_CANDIDATES).contains(&c.len()))
        .ok_or_else(|| invalid("candidates must contain 1 to 8 machines"))?;
    let width = alphabet.len();
    let old = Machine::parse(old, width)?;
    let candidates = candidates
        .iter()
        .map(|m| Machine::parse(m, width))
        .collect::<StoreResult<Vec<_>>>()?;
    let machines: Vec<&Machine> = std::iter::once(&old).chain(&candidates).collect();
    let mut product = 1u64;
    for m in &machines {
        product *= m.transitions.len() as u64;
        if product > MAX_PRODUCT {
            return Err(invalid("declared product exceeds limit"));
        }
    }
    // Joint state: machine i's state at bits 7i (old machine first).
    let initial = pack(machines.iter().map(|m| m.initial));
    let mut reached = vec![initial];
    let mut seen = HashSet::from([initial]);
    let mut i = 0;
    while i < reached.len() {
        let state = reached[i];
        for event in 0..width {
            let dest = pack(
                machines
                    .iter()
                    .enumerate()
                    .map(|(j, m)| m.transitions[unpack(state, j)][event]),
            );
            if !seen.contains(&dest) {
                if reached.len() >= MAX_REACHABLE {
                    return Err(invalid("reachable product exceeds limit"));
                }
                seen.insert(dest);
                reached.push(dest);
            }
        }
        i += 1;
    }
    let mut fibers: BTreeMap<usize, Vec<Vec<usize>>> = BTreeMap::new();
    for &state in &reached {
        let vector = (1..machines.len()).map(|j| unpack(state, j)).collect();
        fibers.entry(unpack(state, 0)).or_default().push(vector);
    }
    let max_fiber = fibers.values().map(Vec::len).max().unwrap_or(1);
    let fiber_list: Vec<Value> = fibers
        .iter()
        .map(|(old, vectors)| json!({"old": old, "vectors": vectors}))
        .collect();
    let candidate_values: Vec<Value> = candidates.iter().map(Machine::to_value).collect();
    Ok(
        json!({"version": 1, "alphabet": alphabet, "old": old.to_value(), "candidates": candidate_values,
              "fibers": fiber_list, "bits": bit_length(max_fiber - 1), "reachable_count": reached.len()}),
    )
}

/// `run("plan", args)`
fn run_plan(args: &Value) -> StoreResult<Value> {
    let map = exact(args, &["alphabet", "old", "candidates"], "args")?;
    plan(alphabet(&map["alphabet"])?, &map["old"], &map["candidates"])
}

/// `_validated_plan`: rebuild the plan and require a type-sensitive match.
fn validated_plan(value: &Value) -> StoreResult<Value> {
    let keys = [
        "version",
        "alphabet",
        "old",
        "candidates",
        "fibers",
        "bits",
        "reachable_count",
    ];
    let map = exact(value, &keys, "plan")?;
    let rebuilt = plan(alphabet(&map["alphabet"])?, &map["old"], &map["candidates"])?;
    if canonical(value)? != canonical(&rebuilt)? {
        return Err(invalid("plan does not match its machine specifications"));
    }
    Ok(rebuilt)
}

/// One machine's transition table, flattened row-major.
struct Table<'a> {
    n: usize,
    initial: usize,
    transitions: Vec<u8>,
    outputs: &'a [Value],
}

impl<'a> Table<'a> {
    fn parse(value: &'a Value, width: usize) -> Option<Self> {
        let rows = value
            .get("transitions")?
            .as_array()
            .filter(|r| (1..=MAX_STATES).contains(&r.len()))?;
        let n = rows.len();
        let initial = small(value.get("initial")?).filter(|i| *i < n)?;
        let outputs = value.get("outputs")?.as_array().filter(|o| o.len() == n)?;
        let mut transitions = Vec::with_capacity(n * width);
        for row in rows {
            let row = row.as_array().filter(|r| r.len() == width)?;
            for x in row {
                transitions.push(small(x).filter(|x| *x < n)? as u8);
            }
        }
        Some(Table {
            n,
            initial,
            transitions,
            outputs,
        })
    }
}

fn small(value: &Value) -> Option<usize> {
    py_int(value)?.to_usize()
}

/// A plan compiled once for repeated start, step and decode operations.
/// Everything is bounds-checked here so later lookups cannot panic.
struct Portfolio<'a> {
    events: HashMap<&'a str, usize>,
    width: usize,
    old: Table<'a>,
    candidates: Vec<Table<'a>>,
    /// Vectors of the first fiber listed for each old state.
    fibers: Vec<Option<Vec<u64>>>,
    /// (old state << 56 | packed vector) to its first index in that fiber.
    codes: HashMap<u64, usize>,
    aux_bits: u32,
}

impl<'a> Portfolio<'a> {
    fn compile(config: &'a Value) -> StoreResult<Self> {
        Self::try_compile(config).ok_or_else(|| invalid("machine plan configuration is malformed"))
    }

    fn try_compile(config: &'a Value) -> Option<Self> {
        let alphabet = config
            .get("alphabet")?
            .as_array()
            .filter(|a| (1..=MAX_ALPHABET).contains(&a.len()))?;
        let mut events = HashMap::new();
        for (i, event) in alphabet.iter().enumerate() {
            events.insert(event.as_str()?, i);
        }
        let width = alphabet.len();
        let old = Table::parse(config.get("old")?, width)?;
        let candidates = config
            .get("candidates")?
            .as_array()
            .filter(|c| (1..=MAX_CANDIDATES).contains(&c.len()))?
            .iter()
            .map(|m| Table::parse(m, width))
            .collect::<Option<Vec<_>>>()?;
        let aux_bits = small(config.get("bits")?).filter(|b| *b <= 64)? as u32;
        let mut fibers: Vec<Option<Vec<u64>>> = (0..old.n).map(|_| None).collect();
        let mut codes = HashMap::new();
        for fiber in config.get("fibers")?.as_array()? {
            let state = small(fiber.get("old")?).filter(|o| *o < old.n)?;
            let mut vectors = Vec::new();
            for vector in fiber.get("vectors")?.as_array()? {
                let vector = vector.as_array().filter(|v| v.len() == candidates.len())?;
                let states = vector
                    .iter()
                    .zip(&candidates)
                    .map(|(s, m)| small(s).filter(|s| *s < m.n))
                    .collect::<Option<Vec<_>>>()?;
                vectors.push(pack(states.into_iter()));
            }
            if fibers[state].is_none() {
                for (aux, &vector) in vectors.iter().enumerate() {
                    codes
                        .entry(((state as u64) << OLD_SHIFT) | vector)
                        .or_insert(aux);
                }
                fibers[state] = Some(vectors);
            }
        }
        Some(Portfolio {
            events,
            width,
            old,
            candidates,
            fibers,
            codes,
            aux_bits,
        })
    }

    /// `_encode`
    fn encode(&self, old: usize, vector: u64) -> StoreResult<usize> {
        self.codes
            .get(&(((old as u64) << OLD_SHIFT) | vector))
            .copied()
            .ok_or_else(|| invalid("reached state has no code in the machine plan"))
    }

    fn start(&self) -> StoreResult<(usize, usize)> {
        let old = self.old.initial;
        Ok((
            old,
            self.encode(old, pack(self.candidates.iter().map(|m| m.initial)))?,
        ))
    }

    /// `_state` after `old` and `aux` have been typed: returns the vector.
    fn vector(
        &self,
        old: Option<usize>,
        aux: impl FnOnce(usize) -> StoreResult<usize>,
    ) -> StoreResult<(usize, u64)> {
        let n = self.old.n;
        let old = old
            .filter(|o| *o < n)
            .ok_or_else(|| invalid(format!("old state must be an integer in [0, {n})")))?;
        let fiber = self.fibers[old]
            .as_ref()
            .ok_or_else(|| invalid("old state is unreachable"))?;
        let aux = aux(fiber.len())?;
        Ok((old, fiber[aux]))
    }

    /// `_state` for a JSON `{"old", "aux"}` object.
    fn state(&self, value: &Value) -> StoreResult<(usize, u64)> {
        let map = exact(value, &["old", "aux"], "state")?;
        let old = int_below(&map["old"], "old state", self.old.n)?;
        self.vector(Some(old), |len| int_below(&map["aux"], "aux", len))
    }

    /// `_state` for a packed model payload (`_machine_state`).
    fn unpacked(&self, value: &BigUint) -> StoreResult<(usize, u64)> {
        let old = (value >> self.aux_bits).to_usize();
        let aux = value - ((value >> self.aux_bits) << self.aux_bits);
        self.vector(old, |len| {
            aux.to_usize()
                .filter(|a| *a < len)
                .ok_or_else(|| invalid(format!("aux must be an integer in [0, {len})")))
        })
    }

    fn event(&self, event: &Value) -> StoreResult<usize> {
        event
            .as_str()
            .and_then(|s| self.events.get(s).copied())
            .ok_or_else(|| invalid("event is not in alphabet"))
    }

    /// One transition of the old machine and every candidate.
    fn step(&self, old: usize, vector: u64, event: usize) -> (usize, u64) {
        let new_old = self.old.transitions[old * self.width + event] as usize;
        let new_vector = pack(
            self.candidates
                .iter()
                .enumerate()
                .map(|(i, m)| m.transitions[unpack(vector, i) * self.width + event] as usize),
        );
        (new_old, new_vector)
    }

    /// `operate(plan, "decode", ...)` once the state is known.
    fn decode(&self, vector: u64, candidate: &Value) -> StoreResult<Value> {
        let candidate = int_below(candidate, "candidate", self.candidates.len())?;
        let state = unpack(vector, candidate);
        Ok(json!({"state": state, "output": self.candidates[candidate].outputs[state]}))
    }

    fn pack_state(&self, old: usize, aux: usize) -> BigUint {
        (BigUint::from(old) << self.aux_bits) | BigUint::from(aux)
    }
}

/// `operate` for `run`'s start, step and decode on a validated plan.
fn operate(portfolio: &Portfolio, op: &str, args: &Map<String, Value>) -> StoreResult<Value> {
    if op == "start" {
        let (old, aux) = portfolio.start()?;
        return Ok(json!({"old": old, "aux": aux}));
    }
    let (old, vector) = portfolio.state(&args["state"])?;
    if op == "decode" {
        return portfolio.decode(vector, &args["candidate"]);
    }
    let event = portfolio.event(&args["event"])?;
    let (old, vector) = portfolio.step(old, vector, event);
    Ok(json!({"old": old, "aux": portfolio.encode(old, vector)?}))
}

fn check_width(value: &BigUint, bits: u32) -> StoreResult<()> {
    if value.bits() > u64::from(bits) {
        return Err(invalid(
            "model state is outside its configured payload width",
        ));
    }
    Ok(())
}

/// `model_store.create` for family `machine`: the plan catalogue, payload
/// width (old state bits plus auxiliary code bits) and initial payload.
pub(crate) fn model_create(spec: &Value) -> StoreResult<(Value, u32, BigUint)> {
    let config = run_plan(spec)?;
    let (bits, initial) = {
        let portfolio = Portfolio::compile(&config)?;
        let (old, aux) = portfolio.start()?;
        let bits = bit_length(portfolio.old.n - 1) + portfolio.aux_bits;
        (bits, portfolio.pack_state(old, aux))
    };
    check_width(&initial, bits)?;
    Ok((config, bits, initial))
}

/// `model_store._apply` for family `machine`: advance through `events` in
/// order. On any error `value` is left unchanged.
pub(crate) fn model_advance(
    config: &Value,
    bits: u32,
    value: &mut BigUint,
    events: &[Value],
    _version: u64,
) -> StoreResult<()> {
    if events.is_empty() {
        return check_width(value, bits);
    }
    let portfolio = Portfolio::compile(config)?;
    let (mut old, mut vector) = portfolio.unpacked(value)?;
    let mut aux = 0;
    for event in events {
        let event = portfolio.event(event)?;
        (old, vector) = portfolio.step(old, vector, event);
        aux = portfolio.encode(old, vector)?;
    }
    let updated = portfolio.pack_state(old, aux);
    check_width(&updated, bits)?;
    *value = updated;
    Ok(())
}

/// `model_store.read` for family `machine`: decode candidate `query`.
pub(crate) fn model_read(
    config: &Value,
    _bits: u32,
    value: &BigUint,
    _version: u64,
    query: &Value,
) -> StoreResult<Value> {
    let portfolio = Portfolio::compile(config)?;
    let (_, vector) = portfolio.unpacked(value)?;
    portfolio.decode(vector, query)
}

// ---------------------------------------------------------------------------

pub(crate) fn run(operation: &str, args: &Value) -> StoreResult<Value> {
    match operation {
        "present" | "monoid" => {
            let map = exact(args, &["alphabet", "machine"], "args")?;
            let alphabet = alphabet(&map["alphabet"])?;
            let machine = Machine::parse(&map["machine"], alphabet.len())?;
            if operation == "present" {
                Ok(present(&machine))
            } else {
                monoid(&alphabet, &machine)
            }
        }
        "static_migration" => {
            let map = exact(args, &["samples"], "args")?;
            static_migration(&map["samples"])
        }
        "cover_verify" | "cover_synthesize" => {
            let last = if operation == "cover_verify" {
                "cover"
            } else {
                "max_cells"
            };
            let map = exact(
                args,
                &["alphabet", "world", "answers", "acceptable", last],
                "args",
            )?;
            let alphabet = alphabet(&map["alphabet"])?;
            let data = CoverData::parse(
                &alphabet,
                &map["world"],
                &map["answers"],
                &map["acceptable"],
            )?;
            if operation == "cover_verify" {
                cover_verify(&alphabet, &data, &map["cover"])
            } else {
                cover_synthesize(&alphabet, &data, &map["max_cells"])
            }
        }
        "plan" => run_plan(args),
        "start" | "step" | "decode" => {
            let keys: &[&str] = match operation {
                "start" => &["plan"],
                "step" => &["plan", "state", "event"],
                _ => &["plan", "state", "candidate"],
            };
            let map = exact(args, keys, "args")?;
            let plan = validated_plan(&map["plan"])?;
            operate(&Portfolio::compile(&plan)?, operation, map)
        }
        "quotient" | "effect" => {
            let keys: &[&str] = if operation == "quotient" {
                &["alphabet", "machine"]
            } else {
                &["alphabet", "machine", "events"]
            };
            let map = exact(args, keys, "args")?;
            let alphabet = alphabet(&map["alphabet"])?;
            let quotient = Quotient::new(&Machine::parse(&map["machine"], alphabet.len())?);
            if operation == "quotient" {
                return Ok(quotient.to_value());
            }
            let (basis, _) = quotient.basis(&alphabet)?;
            let mut mapping: Vec<usize> = (0..quotient.transitions.len()).collect();
            for event in events(&map["events"], &alphabet)? {
                for s in mapping.iter_mut() {
                    *s = quotient.transitions[*s][event];
                }
            }
            Ok(json!({"basis": basis, "mapping": mapping}))
        }
        "compose" => compose(exact(args, &["left", "right"], "args")?),
        "window" => {
            let map = exact(args, &["alphabet", "initial", "edges", "depth"], "args")?;
            let alphabet = alphabet(&map["alphabet"])?;
            window(&alphabet, &map["initial"], &map["edges"], &map["depth"])
        }
        _ => Err(invalid("unknown operation")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `P_OUT` from the golden inputs; expected values come from
    /// `machines.run("plan", ...)` and `machines.operate` in Python 0.3.
    fn spec() -> Value {
        json!({
            "alphabet": ["a", "b"],
            "old": {"initial": 0, "transitions": [[1, 0], [1, 1], [2, 2]], "outputs": [0, 1, 2]},
            "candidates": [
                {"initial": 0, "transitions": [[1, 0], [0, 1]], "outputs": [{"z": 1, "a": [1.5]}, "é"]},
                {"initial": 1, "transitions": [[0, 1], [1, 0]], "outputs": [true, null]}
            ]
        })
    }

    fn events(names: &[&str]) -> Vec<Value> {
        names.iter().map(|name| json!(name)).collect()
    }

    fn message<T: std::fmt::Debug>(result: StoreResult<T>) -> String {
        result.expect_err("expected an error").message
    }

    #[test]
    fn create_matches_python_plan_and_start() {
        let (config, bits, initial) = model_create(&spec()).unwrap();
        let expected: Value = serde_json::from_str(
            r#"{"alphabet": ["a", "b"], "bits": 2, "candidates": [{"initial": 0, "outputs": [{"a": [1.5], "z": 1}, "é"], "transitions": [[1, 0], [0, 1]]}, {"initial": 1, "outputs": [true, null], "transitions": [[0, 1], [1, 0]]}], "fibers": [{"old": 0, "vectors": [[0, 1], [0, 0]]}, {"old": 1, "vectors": [[1, 1], [0, 1], [1, 0], [0, 0]]}], "old": {"initial": 0, "outputs": [0, 1, 2], "transitions": [[1, 0], [1, 1], [2, 2]]}, "reachable_count": 6, "version": 1}"#,
        )
        .unwrap();
        assert_eq!(config, expected);
        assert_eq!(bits, 4);
        assert_eq!(initial, BigUint::from(0u32));
        assert_eq!(
            message(model_create(
                &json!({"alphabet": ["a"], "old": {}, "candidates": []})
            )),
            "candidates must contain 1 to 8 machines"
        );
    }

    #[test]
    fn advance_and_read_match_python_operate() {
        let (config, bits, mut value) = model_create(&spec()).unwrap();
        model_advance(&config, bits, &mut value, &events(&["b", "a", "b"]), 0).unwrap();
        assert_eq!(value, BigUint::from(4u32));
        assert_eq!(
            model_read(&config, bits, &value, 3, &json!(0)).unwrap(),
            json!({"state": 1, "output": "é"})
        );
        assert_eq!(
            model_read(&config, bits, &value, 3, &json!(1)).unwrap(),
            json!({"state": 1, "output": null})
        );
        assert_eq!(
            message(model_read(&config, bits, &value, 3, &json!(2))),
            "candidate must be an integer in [0, 2)"
        );
        assert_eq!(
            message(model_read(&config, bits, &value, 3, &json!(true))),
            "candidate must be an integer in [0, 2)"
        );
    }

    #[test]
    fn full_batch_runs_without_recursion() {
        let (config, bits, mut value) = model_create(&spec()).unwrap();
        let batch: Vec<Value> = events(&["a", "b", "b", "a"])
            .into_iter()
            .cycle()
            .take(MAX_EVENTS)
            .collect();
        model_advance(&config, bits, &mut value, &batch, 0).unwrap();
        assert_eq!(value, BigUint::from(5u32));
    }

    #[test]
    fn failed_batch_leaves_the_payload_unchanged() {
        let (config, bits, mut value) = model_create(&spec()).unwrap();
        model_advance(&config, bits, &mut value, &events(&["a"]), 0).unwrap();
        assert_eq!(value, BigUint::from(4u32));
        for bad in [json!("z"), json!(0), json!(["a"]), Value::Null] {
            let batch = vec![json!("b"), json!("a"), bad];
            assert_eq!(
                message(model_advance(&config, bits, &mut value, &batch, 1)),
                "event is not in alphabet"
            );
            assert_eq!(value, BigUint::from(4u32));
        }
    }

    #[test]
    fn stored_payloads_are_checked_like_machine_state() {
        let (config, bits, _) = model_create(&spec()).unwrap();
        let cases = [
            (8u32, "old state is unreachable"),
            (12, "old state must be an integer in [0, 3)"),
            (3, "aux must be an integer in [0, 2)"),
        ];
        for (payload, expected) in cases {
            let mut value = BigUint::from(payload);
            assert_eq!(
                message(model_advance(&config, bits, &mut value, &events(&["a"]), 0)),
                expected
            );
            assert_eq!(value, BigUint::from(payload));
            assert_eq!(
                message(model_read(&config, bits, &value, 0, &json!(0))),
                expected
            );
        }
        let mut huge = BigUint::from(1u32) << 200u32;
        assert_eq!(
            message(model_advance(&config, bits, &mut huge, &events(&["a"]), 0)),
            "old state must be an integer in [0, 3)"
        );
    }

    #[test]
    fn malformed_catalogue_is_rejected() {
        let (config, bits, mut value) = model_create(&spec()).unwrap();
        let mut broken = config.clone();
        broken["fibers"][0]["vectors"][0] = json!([0, 9]);
        assert_eq!(
            message(model_advance(&broken, bits, &mut value, &events(&["a"]), 0)),
            "machine plan configuration is malformed"
        );
        assert_eq!(
            message(model_read(&json!({}), bits, &value, 0, &json!(0))),
            "machine plan configuration is malformed"
        );
        assert_eq!(value, BigUint::from(0u32));
    }

    #[test]
    fn tampered_catalogues_fail_without_panicking() {
        let (config, bits, _) = model_create(&spec()).unwrap();
        let huge: Value = serde_json::from_str("123456789012345678901234567890").unwrap();
        let mutations = [
            ("/old/transitions/0/0", json!(3)),
            ("/candidates/1/transitions/1/1", json!(2)),
            ("/old/transitions/1", json!([1])),
            ("/candidates/0/transitions/0", json!([1, 0, 0])),
            ("/old/transitions", json!([])),
            ("/old/outputs", json!([0, 1])),
            ("/candidates/1/outputs", json!(null)),
            ("/old/initial", json!(3)),
            ("/candidates/0/initial", json!(true)),
            ("/old/transitions/0/1", json!(1.0)),
            ("/candidates/1/transitions/0/0", huge.clone()),
            ("/candidates/0/initial", json!(-1)),
            (
                "/candidates",
                Value::Array(vec![config["candidates"][0].clone(); 9]),
            ),
            ("/candidates", json!([])),
            ("/bits", json!(65)),
            ("/bits", json!(-1)),
            ("/bits", json!(true)),
            ("/bits", huge),
            ("/alphabet/1", json!(1)),
            ("/alphabet", json!([])),
            ("/fibers/1/old", json!(3)),
            ("/fibers/1/old", json!(1.0)),
            ("/fibers/0/vectors/0", json!([0, 1, 0])),
            ("/fibers/0/vectors/0/1", json!(2)),
            ("/fibers/0/vectors", json!({})),
            ("", json!(null)),
            ("", json!([])),
        ];
        for (path, replacement) in mutations {
            let mut broken = config.clone();
            *broken.pointer_mut(path).unwrap() = replacement;
            let mut value = BigUint::from(0u32);
            assert_eq!(
                message(model_advance(
                    &broken,
                    bits,
                    &mut value,
                    &events(&["a", "b"]),
                    0
                )),
                "machine plan configuration is malformed",
                "{path}"
            );
            assert_eq!(value, BigUint::from(0u32));
            assert_eq!(
                message(model_read(&broken, bits, &value, 0, &json!(0))),
                "machine plan configuration is malformed",
                "{path}"
            );
        }
        let mut missing = config.clone();
        missing["old"].as_object_mut().unwrap().remove("outputs");
        let mut value = BigUint::from(0u32);
        assert_eq!(
            message(model_advance(
                &missing,
                bits,
                &mut value,
                &events(&["a"]),
                0
            )),
            "machine plan configuration is malformed"
        );

        // Structurally valid, but "a" from the start reaches old 1 with vector
        // [1, 1], which the edited catalogue no longer encodes.
        let mut dropped_vector = config.clone();
        dropped_vector["fibers"][1]["vectors"]
            .as_array_mut()
            .unwrap()
            .remove(0);
        let mut dropped_fiber = config.clone();
        dropped_fiber["fibers"].as_array_mut().unwrap().remove(1);
        for broken in [dropped_vector, dropped_fiber] {
            let mut value = BigUint::from(0u32);
            assert_eq!(
                message(model_advance(&broken, bits, &mut value, &events(&["a"]), 0)),
                "reached state has no code in the machine plan"
            );
            assert_eq!(value, BigUint::from(0u32));
            assert_eq!(
                model_read(&broken, bits, &value, 0, &json!(1)).unwrap(),
                json!({"state": 1, "output": null})
            );
        }
    }
}
