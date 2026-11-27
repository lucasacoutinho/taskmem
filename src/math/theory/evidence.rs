//! Finite, explicitly supplied evidence models and restricted decision problems
//! (port of `taskmem/evidence_planning.py`).
//!
//! All probability and decision arithmetic is rational; logarithms use binary64.
//! Source IDs identify coordinates in each world's `sources` mapping. The model
//! is an input to the calculation, not a claim that observations are true.

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};

use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde_json::{Map, Value, json};

use super::num::{
    Q, bit_length, fj, ij, invalid, log2_int, py_float, py_float_repr, py_int, q_to_f64, qj,
};
use crate::domain::StoreResult;

/// Owned-byte budget of the request-local acquisition-planning memo.
pub(crate) const MEMO_BUDGET_BYTES: usize = 4 * 1024 * 1024;

pub(crate) fn run(operation: &str, args: &Value) -> StoreResult<Value> {
    run_with_memo_budget(operation, args, MEMO_BUDGET_BYTES)
}

/// `run` with an explicit acquisition-memo budget. Results never depend on it.
#[doc(hidden)]
pub(crate) fn run_with_memo_budget(
    operation: &str,
    args: &Value,
    budget_bytes: usize,
) -> StoreResult<Value> {
    match operation {
        "decision" => decision(args),
        "acquire" => acquire(args, budget_bytes).map(|(value, _)| value),
        "log_loss" => log_loss(args),
        "frontier" => frontier(args),
        "source_cover" => source_cover(args),
        "decision_bound" => decision_bound(args),
        "refine" => refine(args),
        "tolerance" => tolerance(args),
        "robust_reader" => robust_reader(args),
        _ => Err(invalid("unknown evidence operation")),
    }
}

static NULL: Value = Value::Null;

fn arg<'a>(args: &'a Value, key: &str) -> &'a Value {
    args.get(key).unwrap_or(&NULL)
}

fn has(args: &Value, key: &str) -> bool {
    args.get(key).is_some()
}

fn zero() -> Q {
    Q::zero()
}

// ---------------------------------------------------------------------------
// Numeric and scalar inputs.

/// First code point of each Unicode `Nd` run of ten digits (Python 3.12 `\d`).
const ND_ZEROS: [u32; 68] = [
    0x30, 0x660, 0x6f0, 0x7c0, 0x966, 0x9e6, 0xa66, 0xae6, 0xb66, 0xbe6, 0xc66, 0xce6, 0xd66,
    0xde6, 0xe50, 0xed0, 0xf20, 0x1040, 0x1090, 0x17e0, 0x1810, 0x1946, 0x19d0, 0x1a80, 0x1a90,
    0x1b50, 0x1bb0, 0x1c40, 0x1c50, 0xa620, 0xa8d0, 0xa900, 0xa9d0, 0xa9f0, 0xaa50, 0xabf0, 0xff10,
    0x104a0, 0x10d30, 0x11066, 0x110f0, 0x11136, 0x111d0, 0x112f0, 0x11450, 0x114d0, 0x11650,
    0x116c0, 0x11730, 0x118e0, 0x11950, 0x11c50, 0x11d50, 0x11da0, 0x11f50, 0x16a60, 0x16ac0,
    0x16b50, 0x1d7ce, 0x1d7d8, 0x1d7e2, 0x1d7ec, 0x1d7f6, 0x1e140, 0x1e2f0, 0x1e4f0, 0x1e950,
    0x1fbf0,
];

fn unicode_digit(c: char) -> Option<u32> {
    let code = c as u32;
    ND_ZEROS
        .iter()
        .find(|&&z| z <= code && code < z + 10)
        .map(|&z| code - z)
}

/// `re.search(r"[eE]([+-]?\d+)$", raw)`: the exponent digit count and, when it
/// has at most three digits, its absolute value.
fn exponent_suffix(raw: &str) -> Option<(usize, u32)> {
    let chars: Vec<char> = raw.chars().collect();
    let end = if chars.last() == Some(&'\n') {
        chars.len() - 1
    } else {
        chars.len()
    };
    let mut start = end;
    while start > 0 && unicode_digit(chars[start - 1]).is_some() {
        start -= 1;
    }
    if start == end {
        return None;
    }
    let marker = if start >= 2
        && matches!(chars[start - 1], '+' | '-')
        && matches!(chars[start - 2], 'e' | 'E')
    {
        true
    } else {
        start >= 1 && matches!(chars[start - 1], 'e' | 'E')
    };
    if !marker {
        return None;
    }
    let count = end - start;
    let value = if count <= 3 {
        chars[start..end]
            .iter()
            .fold(0, |acc, &c| acc * 10 + unicode_digit(c).unwrap_or(0))
    } else {
        0
    };
    Some((count, value))
}

/// `Fraction(raw)` for text matching the evidence number grammar, else `None`.
fn parse_number_text(raw: &str) -> Option<Q> {
    let b = raw.as_bytes();
    let mut i = 0;
    let negative = match b.first() {
        Some(b'-') => {
            i = 1;
            true
        }
        Some(b'+') => {
            i = 1;
            false
        }
        _ => false,
    };
    let digits = |i: &mut usize| {
        let start = *i;
        while *i < b.len() && b[*i].is_ascii_digit() {
            *i += 1;
        }
        start..*i
    };
    let whole = digits(&mut i);
    let value = if !whole.is_empty() && i < b.len() && b[i] == b'/' {
        i += 1;
        let denominator = digits(&mut i);
        if denominator.is_empty() || i != b.len() {
            return None;
        }
        let d: BigInt = raw[denominator].parse().ok()?;
        if d.is_zero() {
            return None;
        }
        Q::new(raw[whole].parse().ok()?, d)
    } else {
        let mut fraction = i..i;
        let dot = i < b.len() && b[i] == b'.';
        if dot {
            i += 1;
            fraction = digits(&mut i);
        }
        if whole.is_empty() && fraction.is_empty() {
            return None;
        }
        let mut exponent: i64 = 0;
        if i < b.len() && (b[i] == b'e' || b[i] == b'E') {
            i += 1;
            let sign = match b.get(i) {
                Some(b'-') => {
                    i += 1;
                    -1
                }
                Some(b'+') => {
                    i += 1;
                    1
                }
                _ => 1,
            };
            let e = digits(&mut i);
            if e.is_empty() || e.len() > 6 {
                return None;
            }
            exponent = sign * raw[e].parse::<i64>().ok()?;
        }
        if i != b.len() {
            return None;
        }
        let mantissa: BigInt = format!("0{}{}", &raw[whole], &raw[fraction.clone()])
            .parse()
            .ok()?;
        let scale = exponent - fraction.len() as i64;
        let power = num_traits::pow(BigInt::from(10), scale.unsigned_abs() as usize);
        if scale >= 0 {
            Q::from_integer(mantissa * power)
        } else {
            Q::new(mantissa, power)
        }
    };
    Some(if negative { -value } else { value })
}

/// `_number(value, name)`
fn number(value: &Value, name: &str) -> StoreResult<Q> {
    let not_rational = || invalid(format!("{name} must be a finite rational number"));
    let limits = || invalid(format!("{name} exceeds numeric limits"));
    let raw = match value {
        Value::Number(_) => {
            if let Some(integer) = py_int(value) {
                if bit_length(&integer) > 2048 {
                    return Err(limits());
                }
                integer.to_string()
            } else {
                match py_float(value) {
                    Some(f) if f.is_finite() => py_float_repr(f),
                    _ => return Err(not_rational()),
                }
            }
        }
        Value::String(text) => text.clone(),
        _ => return Err(not_rational()),
    };
    if raw.chars().count() > 256 {
        return Err(limits());
    }
    if let Some((count, exponent)) = exponent_suffix(&raw)
        && (count > 3 || exponent > 300)
    {
        return Err(limits());
    }
    parse_number_text(&raw).ok_or_else(not_rational)
}

/// `_nonnegative(value, name)`
fn nonnegative(value: &Value, name: &str) -> StoreResult<Q> {
    let x = number(value, name)?;
    if x.is_negative() {
        return Err(invalid(format!("{name} must be nonnegative")));
    }
    Ok(x)
}

/// `_integer(value, name, maximum, minimum)`
fn integer(value: &Value, name: &str, maximum: i64, minimum: i64) -> StoreResult<i64> {
    match py_int(value).and_then(|v| v.to_i64()) {
        Some(v) if minimum <= v && v <= maximum => Ok(v),
        _ => Err(invalid(format!(
            "{name} must be an integer between {minimum} and {maximum}"
        ))),
    }
}

/// A JSON scalar compared by its canonical `json.dumps` text.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Atom {
    Null,
    Bool(bool),
    Int(BigInt),
    Str(String),
}

impl Atom {
    fn json(&self) -> Value {
        match self {
            Atom::Null => Value::Null,
            Atom::Bool(b) => Value::Bool(*b),
            Atom::Int(i) => ij(i),
            Atom::Str(s) => Value::String(s.clone()),
        }
    }
}

/// `_atom(value)`
fn atom(value: &Value) -> StoreResult<Atom> {
    let scalar = || {
        invalid(
            "targets, queries and observations must be JSON scalars (null, boolean, integer or string)",
        )
    };
    match value {
        Value::Null => Ok(Atom::Null),
        Value::Bool(b) => Ok(Atom::Bool(*b)),
        Value::String(s) if s.chars().count() > 4096 => Err(invalid(
            "JSON scalar strings must have at most 4096 characters",
        )),
        Value::String(s) => Ok(Atom::Str(s.clone())),
        Value::Number(_) => match py_int(value) {
            Some(i) if bit_length(&i) > 2048 => {
                Err(invalid("JSON scalar integers exceed numeric limits"))
            }
            Some(i) => Ok(Atom::Int(i)),
            None => Err(scalar()),
        },
        _ => Err(scalar()),
    }
}

/// A caller-supplied label echoed as Python `json.dumps` would write it.
fn echo(value: &Value) -> StoreResult<Value> {
    Ok(match value {
        Value::Number(_) => match py_int(value) {
            Some(i) => ij(&i),
            None => fj(py_float(value).unwrap_or(f64::NAN))?,
        },
        Value::Array(items) => Value::Array(items.iter().map(echo).collect::<StoreResult<_>>()?),
        Value::Object(map) => Value::Object(
            map.iter()
                .map(|(k, v)| Ok((k.clone(), echo(v)?)))
                .collect::<StoreResult<Map<_, _>>>()?,
        ),
        other => other.clone(),
    })
}

fn echo_or(args: &Value, key: &str, default: &str) -> StoreResult<Value> {
    match args.get(key) {
        Some(value) => echo(value),
        None => Ok(Value::String(default.into())),
    }
}

/// `_ids(ids, available, name)`: source indices in the given order.
fn source_ids(
    value: &Value,
    available: &HashMap<String, usize>,
    name: &str,
) -> StoreResult<Vec<usize>> {
    let items = match value {
        Value::Array(items)
            if items.len() <= available.len() && items.iter().all(Value::is_string) =>
        {
            items
        }
        _ => return Err(invalid(format!("{name} must be a list of source IDs"))),
    };
    let mut seen = HashSet::new();
    let mut result = Vec::with_capacity(items.len());
    for item in items {
        let id = item.as_str().unwrap_or_default();
        match available.get(id) {
            Some(&index) if seen.insert(id) => result.push(index),
            _ => {
                return Err(invalid(format!(
                    "{name} contains duplicate or unknown source IDs"
                )));
            }
        }
    }
    Ok(result)
}

// ---------------------------------------------------------------------------
// The finite world model.

struct World {
    weight: Q,
    target: usize,
    query: usize,
    /// Interned observation per source index.
    values: Vec<u32>,
}

struct Action {
    id: Atom,
    /// Loss per target index.
    losses: Vec<Q>,
}

struct Model {
    worlds: Vec<World>,
    targets: Vec<Atom>,
    target_index: HashMap<Atom, usize>,
    queries: Vec<Atom>,
    query_index: HashMap<Atom, usize>,
    source_names: Vec<String>,
    source_index: HashMap<String, usize>,
    /// Interned observation values per source index.
    source_values: Vec<Vec<Atom>>,
    value_index: Vec<HashMap<Atom, u32>>,
    actions: Vec<Action>,
    unit: String,
}

/// Grouped world indices keyed by interned (query?, observations...) in first-occurrence order.
type Groups = Vec<(Vec<u32>, Vec<usize>)>;

struct Selection {
    indices: Vec<usize>,
    observed: HashSet<usize>,
}

fn intern(table: &mut Vec<Atom>, index: &mut HashMap<Atom, usize>, value: Atom) -> usize {
    if let Some(&i) = index.get(&value) {
        return i;
    }
    table.push(value.clone());
    index.insert(value, table.len() - 1);
    table.len() - 1
}

impl Model {
    fn new(args: &Value) -> StoreResult<Model> {
        let raw_worlds = match args.get("worlds") {
            Some(Value::Array(items)) if (1..=128).contains(&items.len()) => items,
            _ => return Err(invalid("worlds must contain 1 to 128 worlds")),
        };
        let mut targets = Vec::new();
        let mut target_index = HashMap::new();
        let mut queries = Vec::new();
        let mut query_index = HashMap::new();
        let mut source_keys: Option<Vec<String>> = None;
        let mut parsed: Vec<(Q, usize, usize, Vec<Atom>)> = Vec::with_capacity(raw_worlds.len());
        for w in raw_worlds {
            let sources = match w {
                Value::Object(map) if map.contains_key("weight") && map.contains_key("target") => {
                    match map.get("sources") {
                        Some(Value::Object(sources)) => sources,
                        _ => return Err(invalid("each world needs weight, target and sources")),
                    }
                }
                _ => return Err(invalid("each world needs weight, target and sources")),
            };
            let weight = nonnegative(&w["weight"], "weight")?;
            let t = atom(&w["target"])?;
            let q = atom(arg(w, "query"))?;
            if sources
                .keys()
                .any(|k| k.is_empty() || k.chars().count() > 128)
            {
                return Err(invalid("source IDs must be nonempty strings"));
            }
            let keys: Vec<String> = sources.keys().cloned().collect();
            let expected = source_keys.get_or_insert_with(|| keys.clone());
            if &keys != expected || keys.len() > 12 {
                return Err(invalid("worlds must have the same at most 12 source IDs"));
            }
            let target = intern(&mut targets, &mut target_index, t);
            let query = intern(&mut queries, &mut query_index, q);
            let values = sources
                .values()
                .map(atom)
                .collect::<StoreResult<Vec<_>>>()?;
            parsed.push((weight, target, query, values));
        }
        let total: Q = parsed.iter().map(|w| &w.0).sum();
        if !total.is_one() {
            return Err(invalid("world weights must sum exactly to one"));
        }
        let source_names = source_keys.unwrap_or_default();
        let source_index: HashMap<String, usize> = source_names
            .iter()
            .enumerate()
            .map(|(i, name)| (name.clone(), i))
            .collect();
        let mut source_values = vec![Vec::new(); source_names.len()];
        let mut value_index: Vec<HashMap<Atom, u32>> = vec![HashMap::new(); source_names.len()];
        let mut worlds = Vec::with_capacity(parsed.len());
        for (weight, target, query, atoms) in parsed {
            let mut values = Vec::with_capacity(atoms.len());
            for (s, value) in atoms.into_iter().enumerate() {
                let id = match value_index[s].get(&value) {
                    Some(&id) => id,
                    None => {
                        let id = source_values[s].len() as u32;
                        source_values[s].push(value.clone());
                        value_index[s].insert(value, id);
                        id
                    }
                };
                values.push(id);
            }
            worlds.push(World {
                weight,
                target,
                query,
                values,
            });
        }
        let actions = match args.get("actions") {
            None | Some(Value::Null) => (0..targets.len())
                .map(|t| Action {
                    id: targets[t].clone(),
                    losses: (0..targets.len())
                        .map(|y| if t == y { zero() } else { Q::one() })
                        .collect(),
                })
                .collect(),
            Some(raw) => Self::parse_actions(raw, &target_index)?,
        };
        let unit = match args.get("loss_unit") {
            None => "loss".to_owned(),
            Some(Value::String(s)) if !s.is_empty() => s.clone(),
            Some(_) => return Err(invalid("loss_unit must be a nonempty string")),
        };
        Ok(Model {
            worlds,
            targets,
            target_index,
            queries,
            query_index,
            source_names,
            source_index,
            source_values,
            value_index,
            actions,
            unit,
        })
    }

    fn parse_actions(raw: &Value, target_index: &HashMap<Atom, usize>) -> StoreResult<Vec<Action>> {
        let items = match raw {
            Value::Array(items) if (1..=64).contains(&items.len()) => items,
            _ => return Err(invalid("actions must contain 1 to 64 actions")),
        };
        let mut actions: Vec<Action> = Vec::with_capacity(items.len());
        let mut seen = HashSet::new();
        for action in items {
            let losses = match action {
                Value::Object(map) if map.contains_key("id") => match map.get("losses") {
                    Some(Value::Array(losses)) => losses,
                    _ => return Err(invalid("each action needs id and losses")),
                },
                _ => return Err(invalid("each action needs id and losses")),
            };
            let id = atom(&action["id"])?;
            if !seen.insert(id.clone()) {
                return Err(invalid("duplicate action ID"));
            }
            let mut parsed: Vec<Option<Q>> = vec![None; target_index.len()];
            for item in losses {
                let target = match item {
                    Value::Object(map)
                        if map.contains_key("target") && map.contains_key("loss") =>
                    {
                        atom(&map["target"])?
                    }
                    _ => return Err(invalid("losses need target and loss")),
                };
                let slot = match target_index.get(&target) {
                    Some(&t) if parsed[t].is_none() => t,
                    _ => return Err(invalid("duplicate or unknown target in losses")),
                };
                parsed[slot] = Some(nonnegative(&item["loss"], "loss")?);
            }
            let losses: Option<Vec<Q>> = parsed.into_iter().collect();
            match losses {
                Some(losses) => actions.push(Action { id, losses }),
                None => return Err(invalid("each action needs one loss for every target")),
            }
        }
        Ok(actions)
    }

    fn mass(&self, indices: &[usize]) -> Q {
        indices.iter().map(|&i| &self.worlds[i].weight).sum()
    }

    fn groups(&self, indices: &[usize], ids: &[usize], include_query: bool) -> Groups {
        let mut groups: Groups = Vec::new();
        let mut position: HashMap<Vec<u32>, usize> = HashMap::new();
        for &i in indices {
            let world = &self.worlds[i];
            let mut key = Vec::with_capacity(ids.len() + 1);
            if include_query {
                key.push(world.query as u32);
            }
            key.extend(ids.iter().map(|&s| world.values[s]));
            match position.get(&key) {
                Some(&g) => groups[g].1.push(i),
                None => {
                    position.insert(key.clone(), groups.len());
                    groups.push((key, vec![i]));
                }
            }
        }
        groups
    }

    fn posterior(&self, indices: &[usize]) -> StoreResult<Vec<Q>> {
        let mass = self.mass(indices);
        if mass.is_zero() {
            return Err(invalid("observations have zero probability"));
        }
        let mut posterior = vec![zero(); self.targets.len()];
        for &i in indices {
            posterior[self.worlds[i].target] += &self.worlds[i].weight;
        }
        Ok(posterior.into_iter().map(|p| p / &mass).collect())
    }

    /// `(risk, best action, posterior, action risks)`
    fn decision(&self, indices: &[usize]) -> StoreResult<(Q, usize, Vec<Q>, Vec<Q>)> {
        let posterior = self.posterior(indices)?;
        let risks: Vec<Q> = self
            .actions
            .iter()
            .map(|action| {
                posterior
                    .iter()
                    .zip(&action.losses)
                    .map(|(p, loss)| p * loss)
                    .sum()
            })
            .collect();
        let best = first_min(&risks);
        Ok((risks[best].clone(), best, posterior, risks))
    }

    fn active(&self, args: &Value, allow_empty: bool) -> StoreResult<Selection> {
        let bad_observed = || invalid("observed must map known source IDs to values");
        let observed = match args.get("observed") {
            None => None,
            Some(Value::Object(map)) => Some(map),
            Some(_) => return Err(bad_observed()),
        };
        let mut wanted: Vec<(usize, Option<u32>)> = Vec::new();
        let mut keys = HashSet::new();
        if let Some(map) = observed {
            for key in map.keys() {
                keys.insert(*self.source_index.get(key).ok_or_else(bad_observed)?);
            }
            for (key, value) in map {
                let s = self.source_index[key];
                wanted.push((s, self.value_index[s].get(&atom(value)?).copied()));
            }
        }
        let query = match args.get("query") {
            Some(value) => Some(self.query_index.get(&atom(value)?).copied()),
            None => None,
        };
        let indices: Vec<usize> = (0..self.worlds.len())
            .filter(|&i| {
                let world = &self.worlds[i];
                query.is_none_or(|q| q == Some(world.query))
                    && wanted.iter().all(|&(s, v)| v == Some(world.values[s]))
            })
            .collect();
        if !allow_empty && self.mass(&indices).is_zero() {
            return Err(invalid("observations have zero probability"));
        }
        Ok(Selection {
            indices,
            observed: keys,
        })
    }

    fn posterior_json(&self, posterior: &[Q]) -> Value {
        Value::Array(
            posterior
                .iter()
                .enumerate()
                .map(|(t, p)| json!({"target": self.targets[t].json(), "probability": qj(p)}))
                .collect(),
        )
    }
}

fn first_min<T: Ord>(values: &[T]) -> usize {
    let mut best = 0;
    for (i, value) in values.iter().enumerate() {
        if value < &values[best] {
            best = i;
        }
    }
    best
}

fn first_max<T: Ord>(values: &[T]) -> usize {
    let mut best = 0;
    for (i, value) in values.iter().enumerate() {
        if value > &values[best] {
            best = i;
        }
    }
    best
}

// ---------------------------------------------------------------------------
// decision and refine

fn decision(args: &Value) -> StoreResult<Value> {
    let model = Model::new(args)?;
    let active = model.active(args, false)?;
    let empty = Value::Array(Vec::new());
    let ids = source_ids(
        args.get("source_ids").unwrap_or(&empty),
        &model.source_index,
        "source_ids",
    )?;
    let groups = model.groups(&active.indices, &ids, true);
    let mass = model.mass(&active.indices);
    let mut output = Vec::new();
    let mut risk_total = zero();
    for (key, indices) in &groups {
        let group_mass = model.mass(indices);
        if group_mass.is_zero() {
            continue;
        }
        let (risk, action, posterior, risks) = model.decision(indices)?;
        let probability = &group_mass / &mass;
        risk_total += &probability * &risk;
        let observations: Map<String, Value> = ids
            .iter()
            .zip(&key[1..])
            .map(|(&s, &v)| {
                (
                    model.source_names[s].clone(),
                    model.source_values[s][v as usize].json(),
                )
            })
            .collect();
        output.push(json!({
            "query": model.queries[key[0] as usize].json(),
            "observations": observations,
            "probability": qj(&probability),
            "posterior": model.posterior_json(&posterior),
            "action": model.actions[action].id.json(),
            "risk": qj(&risk),
            "action_risks": risks.iter().zip(&model.actions)
                .map(|(v, a)| json!({"action": a.id.json(), "risk": qj(v)})).collect::<Vec<_>>(),
        }));
    }
    Ok(json!({"risk": qj(&risk_total), "loss_unit": model.unit, "groups": output}))
}

fn refine(args: &Value) -> StoreResult<Value> {
    let model = Model::new(args)?;
    let allow_inconsistent = match args.get("allow_inconsistent") {
        None => false,
        Some(Value::Bool(b)) => *b,
        Some(_) => return Err(invalid("allow_inconsistent must be a boolean")),
    };
    let active = model.active(args, allow_inconsistent)?;
    let present: HashSet<usize> = active
        .indices
        .iter()
        .map(|&i| model.worlds[i].target)
        .collect();
    let answers: Vec<Value> = (0..model.targets.len())
        .filter(|t| present.contains(t))
        .map(|t| model.targets[t].json())
        .collect();
    let status = match answers.len() {
        1 => "singleton",
        0 => "inconsistent",
        _ => "multiple",
    };
    let certificate = json!({
        "status": status,
        "certified": answers.len() == 1,
        "answer": if answers.len() == 1 { answers[0].clone() } else { Value::Null },
        "assumptions": "The supplied compatible worlds must include the actual history, and their targets must follow the declared task semantics.",
    });
    let mass = model.mass(&active.indices);
    if mass.is_zero() {
        return Ok(json!({
            "status": if active.indices.is_empty() { "inconsistent" } else { "zero_probability" },
            "compatible_worlds": active.indices.len(), "positive_weight_worlds": 0,
            "observation_probability": "0",
            "answers": answers, "answer_certificate": certificate,
            "posterior": null, "risk": null, "action": null, "loss_unit": model.unit,
            "soundness": "Compatibility depends on the supplied worlds and observations; posterior is undefined at zero probability.",
        }));
    }
    let mut prior_args = args.as_object().cloned().unwrap_or_default();
    prior_args.insert("observed".into(), Value::Object(Map::new()));
    let prior = model.active(&Value::Object(prior_args), false)?;
    let (prior_risk, _, prior_posterior, _) = model.decision(&prior.indices)?;
    let (risk, action, posterior, _) = model.decision(&active.indices)?;
    let positive = active
        .indices
        .iter()
        .filter(|&&i| model.worlds[i].weight.is_positive())
        .count();
    Ok(json!({
        "compatible_worlds": active.indices.len(), "positive_weight_worlds": positive,
        "observation_probability": qj(&(mass / model.mass(&prior.indices))),
        "answers": answers, "answer_certificate": certificate,
        "posterior": model.posterior_json(&posterior),
        "prior_posterior": model.posterior_json(&prior_posterior),
        "risk": qj(&risk), "prior_risk": qj(&prior_risk),
        "action": model.actions[action].id.json(), "loss_unit": model.unit,
        "soundness": "Answers are compatible with the supplied worlds; soundness depends on the model and observations.",
    }))
}

// ---------------------------------------------------------------------------
// acquire: adaptive acquisition planning with a request-local, byte-capped memo.
//
// The planner works on integers. With `M(S)` the world mass of a state scaled
// by the common weight denominator and `K` the common denominator of losses
// and costs, a state's value `v(S)` is stored as `W(S) = v(S) * M(S) * K`,
// which is a nonnegative integer:
//   stop:     W = min_a sum_t M_t(S) * K * loss(a, t)
//   acquire:  W = K * cost * M(S) + sum over positive-mass children c of W(c)
// For one state `M(S) * K` is fixed, so comparing `W` compares `v` exactly, and
// the first strictly smaller option wins as in the Python planner. Two exact
// prunings skip options that cannot be strictly better: the stop value equals
// the full-information bound `sum_t M_t * K * min_a loss(a, t)`, which is a
// lower bound on every child sum, and a running option total reaches the best
// value. Results never depend on the memo or on the prunings.

/// Memo decision code for stopping (other codes are option indices).
const STOP: u8 = u8::MAX;
/// Decision code marking an unused memo slot.
const FREE: u8 = u8::MAX - 1;

/// One open-addressing memo slot. Values above `u64::MAX` live in `Memo::big`.
#[derive(Clone, Copy)]
struct Slot {
    active: [u64; 2],
    /// The value, or its index in `Memo::big` when `big` is set.
    value: u64,
    remaining: u16,
    budget: u8,
    decision: u8,
    big: bool,
}

const FREE_SLOT: Slot = Slot {
    active: [0, 0],
    value: 0,
    remaining: 0,
    budget: 0,
    decision: FREE,
    big: false,
};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct MemoStats {
    admissions: u64,
    declines: u64,
    hits: u64,
    /// States evaluated, including recomputations of states that were not admitted.
    solves: u64,
    peak_bytes: usize,
    /// Charge of the first admission (zero when nothing was admitted).
    first_admission_bytes: usize,
    /// Owned bytes just before the memo is released at the end of the request.
    bytes_at_release: usize,
}

/// Memoization of `solve` keyed by the full (active worlds, remaining options,
/// budget) state. Owned bytes are charged from allocated capacities, including
/// the transient old+new peak of a resize; an admission that would exceed the
/// budget is declined and the state is recomputed when needed again.
struct Memo {
    slots: Vec<Slot>,
    len: usize,
    big: Vec<BigInt>,
    big_heap: usize,
    budget: usize,
    stats: MemoStats,
}

/// Conservative heap bytes of a `BigInt` whose digit vector has no spare capacity.
fn bigint_heap_bytes(value: &BigInt) -> usize {
    let limbs = value.magnitude().iter_u64_digits().len();
    if limbs == 0 { 0 } else { limbs * 8 + 32 }
}

impl Memo {
    fn new(budget: usize) -> Memo {
        Memo {
            slots: Vec::new(),
            len: 0,
            big: Vec::new(),
            big_heap: 0,
            budget,
            stats: MemoStats::default(),
        }
    }

    fn slot_bytes(capacity: usize) -> usize {
        capacity * std::mem::size_of::<Slot>()
    }

    fn big_bytes(capacity: usize) -> usize {
        capacity * std::mem::size_of::<BigInt>()
    }

    fn owned_bytes(&self) -> usize {
        Self::slot_bytes(self.slots.capacity())
            + Self::big_bytes(self.big.capacity())
            + self.big_heap
    }

    fn hash(active: [u64; 2], remaining: u16, budget: u8) -> u64 {
        let mut h = active[0]
            ^ active[1].rotate_left(29)
            ^ ((remaining as u64) << 8 | budget as u64).rotate_left(47);
        h ^= h >> 33;
        h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
        h ^= h >> 33;
        h = h.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
        h ^ (h >> 33)
    }

    fn get(&mut self, active: [u64; 2], remaining: u16, budget: u8) -> Option<(BigInt, u8)> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut i = Self::hash(active, remaining, budget) as usize & mask;
        loop {
            let slot = self.slots[i];
            if slot.decision == FREE {
                return None;
            }
            if slot.active == active && slot.remaining == remaining && slot.budget == budget {
                self.stats.hits += 1;
                let value = if slot.big {
                    self.big[slot.value as usize].clone()
                } else {
                    BigInt::from(slot.value)
                };
                return Some((value, slot.decision));
            }
            i = (i + 1) & mask;
        }
    }

    fn place(slots: &mut [Slot], slot: Slot) {
        let mask = slots.len() - 1;
        let mut i = Self::hash(slot.active, slot.remaining, slot.budget) as usize & mask;
        while slots[i].decision != FREE {
            i = (i + 1) & mask;
        }
        slots[i] = slot;
    }

    fn admit(
        &mut self,
        active: [u64; 2],
        remaining: u16,
        budget: u8,
        value: &BigInt,
        decision: u8,
    ) {
        let small = value.to_u64();
        let grow = (self.len + 1) * 8 > self.slots.len() * 7;
        let new_slots = if grow {
            (self.slots.len() * 2).max(8)
        } else {
            self.slots.len()
        };
        let mut peak = Self::slot_bytes(self.slots.capacity())
            + Self::big_bytes(self.big.capacity())
            + self.big_heap;
        if grow {
            peak += Self::slot_bytes(new_slots);
        }
        let mut big_capacity = self.big.capacity();
        if small.is_none() {
            if self.big.len() == big_capacity {
                big_capacity = (big_capacity * 2).max(4);
                peak += Self::big_bytes(big_capacity);
            }
            peak += bigint_heap_bytes(value);
        }
        if peak > self.budget {
            self.stats.declines += 1;
            return;
        }
        if grow {
            let mut slots = vec![FREE_SLOT; new_slots];
            for &slot in self.slots.iter().filter(|s| s.decision != FREE) {
                Self::place(&mut slots, slot);
            }
            self.slots = slots;
        }
        let (stored, big) = match small {
            Some(value) => (value, false),
            None => {
                if self.big.len() == self.big.capacity() {
                    self.big.reserve_exact(big_capacity - self.big.len());
                }
                let copy = value.clone();
                self.big_heap += bigint_heap_bytes(&copy);
                self.big.push(copy);
                ((self.big.len() - 1) as u64, true)
            }
        };
        Self::place(
            &mut self.slots,
            Slot {
                active,
                value: stored,
                remaining,
                budget,
                decision,
                big,
            },
        );
        self.len += 1;
        self.stats.admissions += 1;
        if self.stats.first_admission_bytes == 0 {
            self.stats.first_admission_bytes = peak;
        }
        self.stats.peak_bytes = self.stats.peak_bytes.max(peak).max(self.owned_bytes());
    }
}

struct AcquireOption {
    source: usize,
    cost: Q,
    consumption: u8,
}

/// Least common multiple of the denominators of `values`.
fn common_denominator<'a>(values: impl IntoIterator<Item = &'a Q>) -> BigInt {
    values.into_iter().fold(BigInt::one(), |acc, value| {
        let reduced = Q::new(acc.clone(), value.denom().clone());
        acc * reduced.denom()
    })
}

/// `value * scale` for a `scale` that is a multiple of the value's denominator.
fn scaled(value: &Q, scale: &BigInt) -> BigInt {
    value.numer() * (scale / value.denom())
}

struct Planner<'a> {
    model: &'a Model,
    options: Vec<AcquireOption>,
    /// World weights times their common denominator.
    weights: Vec<BigInt>,
    /// Worlds with positive weight.
    positive: u128,
    /// Common denominator `K` of losses and costs.
    scale: BigInt,
    /// `K * loss`, per action and target.
    losses: Vec<Vec<BigInt>>,
    /// `K * min_a loss(a, t)`, per target.
    min_loss: Vec<BigInt>,
    /// `K * cost`, per option.
    costs: Vec<BigInt>,
    memo: Memo,
}

fn bits(set: u128) -> impl Iterator<Item = usize> {
    let mut rest = set;
    std::iter::from_fn(move || {
        if rest == 0 {
            return None;
        }
        let i = rest.trailing_zeros() as usize;
        rest &= rest - 1;
        Some(i)
    })
}

fn split_key(set: u128) -> [u64; 2] {
    [set as u64, (set >> 64) as u64]
}

struct Stop {
    mass: BigInt,
    /// `W` of stopping with `action`.
    value: BigInt,
    action: usize,
    /// The full-information lower bound on every acquisition's child sum.
    bound: BigInt,
}

impl<'a> Planner<'a> {
    fn new(model: &'a Model, options: Vec<AcquireOption>, memo_budget: usize) -> Planner<'a> {
        let weight_scale = common_denominator(model.worlds.iter().map(|w| &w.weight));
        let weights = model
            .worlds
            .iter()
            .map(|w| scaled(&w.weight, &weight_scale))
            .collect();
        let positive = (0..model.worlds.len())
            .filter(|&i| model.worlds[i].weight.is_positive())
            .fold(0u128, |acc, i| acc | 1u128 << i);
        let scale = common_denominator(
            model
                .actions
                .iter()
                .flat_map(|a| &a.losses)
                .chain(options.iter().map(|o| &o.cost)),
        );
        let losses: Vec<Vec<BigInt>> = model
            .actions
            .iter()
            .map(|a| a.losses.iter().map(|loss| scaled(loss, &scale)).collect())
            .collect();
        let min_loss = (0..model.targets.len())
            .map(|t| {
                losses
                    .iter()
                    .map(|row| &row[t])
                    .min()
                    .cloned()
                    .unwrap_or_default()
            })
            .collect();
        let costs = options.iter().map(|o| scaled(&o.cost, &scale)).collect();
        Planner {
            model,
            options,
            weights,
            positive,
            scale,
            losses,
            min_loss,
            costs,
            memo: Memo::new(memo_budget),
        }
    }

    fn mass(&self, set: u128) -> BigInt {
        bits(set & self.positive).map(|i| &self.weights[i]).sum()
    }

    /// `model.decision(indices)` on scaled integer target masses.
    fn stop(&self, set: u128) -> Stop {
        let model = self.model;
        let mut target_mass = vec![BigInt::zero(); model.targets.len()];
        for i in bits(set & self.positive) {
            target_mass[model.worlds[i].target] += &self.weights[i];
        }
        let present: Vec<usize> = (0..target_mass.len())
            .filter(|&t| !target_mass[t].is_zero())
            .collect();
        let weigh =
            |row: &[BigInt]| -> BigInt { present.iter().map(|&t| &target_mass[t] * &row[t]).sum() };
        let scores: Vec<BigInt> = self.losses.iter().map(|row| weigh(row)).collect();
        let action = first_min(&scores);
        Stop {
            bound: weigh(&self.min_loss),
            mass: target_mass.into_iter().sum(),
            value: scores.into_iter().nth(action).unwrap_or_default(),
            action,
        }
    }

    /// Child world sets after observing `source`, in first-occurrence order.
    fn split(&self, set: u128, source: usize) -> Vec<(u32, u128)> {
        let mut position = vec![usize::MAX; self.model.source_values[source].len()];
        let mut children: Vec<(u32, u128)> = Vec::new();
        for i in bits(set) {
            let value = self.model.worlds[i].values[source];
            let slot = &mut position[value as usize];
            if *slot == usize::MAX {
                *slot = children.len();
                children.push((value, 0));
            }
            children[*slot].1 |= 1u128 << i;
        }
        children
    }

    /// `(W, decision)` of a state with positive mass.
    fn solve(&mut self, set: u128, remaining: u16, budget: u8) -> (BigInt, u8) {
        let key = split_key(set);
        if let Some(hit) = self.memo.get(key, remaining, budget) {
            return hit;
        }
        self.memo.stats.solves += 1;
        let stop = self.stop(set);
        let mut best = (stop.value, STOP);
        for j in 0..self.options.len() {
            let consumption = self.options[j].consumption;
            if remaining & (1 << j) == 0 || consumption > budget {
                continue;
            }
            let mut total = &self.costs[j] * &stop.mass;
            if &total + &stop.bound >= best.0 {
                continue;
            }
            let mut improves = true;
            for (_, child) in self.split(set, self.options[j].source) {
                if child & self.positive == 0 {
                    continue;
                }
                let (value, _) = self.solve(child, remaining & !(1 << j), budget - consumption);
                total += value;
                if total >= best.0 {
                    improves = false;
                    break;
                }
            }
            if improves {
                best = (total, j as u8);
            }
        }
        self.memo.admit(key, remaining, budget, &best.0, best.1);
        best
    }

    fn policy(&mut self, set: u128, remaining: u16, budget: u8) -> Value {
        let (_, decision) = self.solve(set, remaining, budget);
        if decision == STOP {
            let stop = self.stop(set);
            let risk = Q::new(stop.value, stop.mass * &self.scale);
            return json!({"stop": true, "action": self.model.actions[stop.action].id.json(), "risk": qj(&risk)});
        }
        let j = decision as usize;
        let (source, consumption) = (self.options[j].source, self.options[j].consumption);
        let mass = self.mass(set);
        let mut branches = Vec::new();
        for (value, child) in self.split(set, source) {
            if child & self.positive == 0 {
                continue;
            }
            let probability = Q::new(self.mass(child), mass.clone());
            let policy = self.policy(child, remaining & !(1 << j), budget - consumption);
            branches.push(json!({
                "observation": self.model.source_values[source][value as usize].json(),
                "probability": qj(&probability),
                "policy": policy,
            }));
        }
        json!({"stop": false, "source_id": self.model.source_names[source],
               "cost": qj(&self.options[j].cost), "budget_used": consumption, "branches": branches})
    }
}

fn acquire(args: &Value, memo_budget: usize) -> StoreResult<(Value, MemoStats)> {
    let model = Model::new(args)?;
    let active = model.active(args, false)?;
    if !has(args, "query") {
        let queries: HashSet<usize> = active
            .indices
            .iter()
            .filter(|&&i| !model.worlds[i].weight.is_zero())
            .map(|&i| model.worlds[i].query)
            .collect();
        if queries.len() > 1 {
            return Err(invalid(
                "acquire requires a fixed query when worlds have multiple queries",
            ));
        }
    }
    let raw_sources = match args.get("sources") {
        Some(Value::Array(items)) if items.len() <= 10 => items,
        _ => {
            return Err(invalid(
                "sources must be a list of at most 10 acquisition options",
            ));
        }
    };
    let mut options = Vec::with_capacity(raw_sources.len());
    for item in raw_sources {
        let source = match item.get("id") {
            Some(Value::String(id)) if item.is_object() => match model.source_index.get(id) {
                Some(&s) if !active.observed.contains(&s) => s,
                _ => return Err(invalid("each acquisition needs an unobserved source ID")),
            },
            _ => return Err(invalid("each acquisition needs an unobserved source ID")),
        };
        let cost = nonnegative(arg(item, "cost"), "cost")?;
        let consumption = integer(arg(item, "budget"), "source budget", 100, 1)? as u8;
        options.push(AcquireOption {
            source,
            cost,
            consumption,
        });
    }
    if options
        .iter()
        .map(|o| o.source)
        .collect::<HashSet<_>>()
        .len()
        != options.len()
    {
        return Err(invalid("duplicate acquisition source"));
    }
    let budget = integer(arg(args, "budget"), "budget", 100, 0)? as u8;
    let set = active
        .indices
        .iter()
        .fold(0u128, |acc, &i| acc | 1u128 << i);
    let remaining = ((1u32 << options.len()) - 1) as u16;
    let mut planner = Planner::new(&model, options, memo_budget);
    let (value, _) = planner.solve(set, remaining, budget);
    let expected = Q::new(value, planner.mass(set) * &planner.scale);
    let policy = planner.policy(set, remaining, budget);
    let mut stats = planner.memo.stats;
    stats.bytes_at_release = planner.memo.owned_bytes();
    drop(planner);
    let result = json!({"expected_total_loss": qj(&expected), "loss_unit": model.unit,
                        "budget_unit": echo_or(args, "budget_unit", "budget")?, "policy": policy});
    Ok((result, stats))
}

// ---------------------------------------------------------------------------
// log_loss

/// Python `math.log2(p.numerator) - math.log2(p.denominator)` for positive `p`.
fn log2_ratio(p: &Q) -> StoreResult<f64> {
    Ok(log2_int(p.numer())? - log2_int(p.denom())?)
}

fn entropy(model: &Model, ids: &[usize]) -> StoreResult<f64> {
    let mut total = 0.0f64;
    let all: Vec<usize> = (0..model.worlds.len()).collect();
    for (_, group) in model.groups(&all, ids, true) {
        let mass = model.mass(&group);
        if mass.is_zero() {
            continue;
        }
        for probability in model.posterior(&group)? {
            if !probability.is_zero() {
                total -= q_to_f64(&(&mass * &probability))? * log2_ratio(&probability)?;
            }
        }
    }
    Ok(total)
}

fn log_loss(args: &Value) -> StoreResult<Value> {
    let model = Model::new(args)?;
    const NAMES: [&str; 4] = ["history", "admitted", "evidence", "context"];
    let stages = match args.get("stages") {
        Some(Value::Object(map))
            if map.len() == 4 && NAMES.iter().all(|n| map.contains_key(*n)) =>
        {
            map
        }
        _ => {
            return Err(invalid(
                "stages must contain history, admitted, evidence and context",
            ));
        }
    };
    let views = NAMES
        .iter()
        .map(|name| source_ids(&stages[*name], &model.source_index, name))
        .collect::<StoreResult<Vec<_>>>()?;
    for i in 0..3 {
        if !views[i + 1].iter().all(|s| views[i].contains(s)) {
            return Err(invalid(
                "each later stage must be a subset of the previous stage",
            ));
        }
    }
    let entropies = views
        .iter()
        .map(|v| entropy(&model, v))
        .collect::<StoreResult<Vec<f64>>>()?;
    let context = &views[3];
    let mut reader_loss = entropies[3];
    let mut divergence = 0.0f64;
    match args.get("reader") {
        None | Some(Value::Null) => {}
        Some(reader) => {
            let rows = reader
                .as_array()
                .ok_or_else(|| invalid("reader must be a list of context distributions"))?;
            let mut table: HashMap<Vec<Atom>, Vec<Q>> = HashMap::new();
            for row in rows {
                let (row_context, probabilities) =
                    match (row.get("context"), row.get("probabilities")) {
                        (Some(Value::Object(c)), Some(Value::Array(p)))
                            if row.is_object()
                                && c.len() == context.len()
                                && context
                                    .iter()
                                    .all(|&s| c.contains_key(&model.source_names[s])) =>
                        {
                            (c, p)
                        }
                        _ => {
                            return Err(invalid(
                                "reader rows need context, query and probabilities",
                            ));
                        }
                    };
                let mut key = vec![atom(arg(row, "query"))?];
                for &s in context {
                    key.push(atom(&row_context[&model.source_names[s]])?);
                }
                if table.contains_key(&key) {
                    return Err(invalid("duplicate reader context"));
                }
                let mut dist: Vec<Option<Q>> = vec![None; model.targets.len()];
                for item in probabilities {
                    let target = match item {
                        Value::Object(map)
                            if map.contains_key("target") && map.contains_key("probability") =>
                        {
                            atom(&map["target"])?
                        }
                        _ => {
                            return Err(invalid(
                                "reader probabilities need target and probability",
                            ));
                        }
                    };
                    let t = match model.target_index.get(&target) {
                        Some(&t) if dist[t].is_none() => t,
                        _ => return Err(invalid("duplicate or unknown reader target")),
                    };
                    dist[t] = Some(nonnegative(&item["probability"], "reader probability")?);
                }
                let dist: Option<Vec<Q>> = dist.into_iter().collect();
                match dist {
                    Some(dist) if dist.iter().sum::<Q>().is_one() => {
                        table.insert(key, dist);
                    }
                    _ => {
                        return Err(invalid(
                            "reader distribution must cover targets and sum to one",
                        ));
                    }
                }
            }
            reader_loss = 0.0;
            let all: Vec<usize> = (0..model.worlds.len()).collect();
            for (key, indices) in model.groups(&all, context, true) {
                if model.mass(&indices).is_zero() {
                    continue;
                }
                let mut atoms = vec![model.queries[key[0] as usize].clone()];
                atoms.extend(
                    context
                        .iter()
                        .zip(&key[1..])
                        .map(|(&s, &v)| model.source_values[s][v as usize].clone()),
                );
                let dist = table.get(&atoms).ok_or_else(|| {
                    invalid("missing reader distribution for a supported context")
                })?;
                for i in indices {
                    let world = &model.worlds[i];
                    if world.weight.is_zero() {
                        continue;
                    }
                    let probability = &dist[world.target];
                    if probability.is_zero() {
                        return Err(invalid(
                            "reader assigns zero probability to a supported target; log loss is infinite",
                        ));
                    }
                    reader_loss -= q_to_f64(&world.weight)? * log2_ratio(probability)?;
                }
            }
            divergence = reader_loss - entropies[3];
        }
    }
    let mut conditional = Map::new();
    for (name, value) in NAMES.iter().zip(&entropies) {
        conditional.insert((*name).into(), fj(*value)?);
    }
    Ok(json!({
        "unit": "bits", "precision": "IEEE 754 binary64; logarithms and sums are approximate",
        "conditional_entropies": conditional, "reader_loss": fj(reader_loss)?,
        "admission_loss": fj(entropies[1] - entropies[0])?, "acquisition_loss": fj(entropies[2] - entropies[1])?,
        "context_loss": fj(entropies[3] - entropies[2])?,
        "reader_divergence": fj(divergence)?, "excess_loss": fj(reader_loss - entropies[0])?,
    }))
}

// ---------------------------------------------------------------------------
// frontier

/// Best (loss, node list) per total cost `0..=budget`.
type Choices = Vec<Option<(Q, Vec<u32>)>>;

struct Frontier<'a> {
    budget: usize,
    seen: HashSet<&'a str>,
    ids: Vec<&'a str>,
}

impl<'a> Frontier<'a> {
    fn nodes_cmp(&self, left: &[u32], right: &[u32], other: &[u32]) -> Ordering {
        left.iter()
            .chain(right)
            .map(|&i| self.ids[i as usize])
            .cmp(other.iter().map(|&i| self.ids[i as usize]))
    }

    /// Combine two choice tables: `(c1 + c2) -> (l1 + l2, n1 + n2)`, keeping the
    /// least (loss, nodes) per cost, into `into`.
    fn combine(&self, into: &mut Choices, first: &Choices, second: &Choices) {
        for (c1, a) in first.iter().enumerate() {
            let Some((l1, n1)) = a else { continue };
            for (c2, b) in second.iter().enumerate() {
                let Some((l2, n2)) = b else { continue };
                let c = c1 + c2;
                if c > self.budget {
                    break;
                }
                let loss = l1 + l2;
                let better = match &into[c] {
                    None => true,
                    Some((existing, nodes)) => match loss.cmp(existing) {
                        Ordering::Less => true,
                        Ordering::Greater => false,
                        Ordering::Equal => self.nodes_cmp(n1, n2, nodes) == Ordering::Less,
                    },
                };
                if better {
                    into[c] = Some((loss, n1.iter().chain(n2).copied().collect()));
                }
            }
        }
    }

    fn visit(&mut self, node: &'a Value) -> StoreResult<Choices> {
        let id = match node {
            Value::Object(map) => match map.get("id") {
                Some(Value::String(id)) if !id.is_empty() && !self.seen.contains(id.as_str()) => {
                    id.as_str()
                }
                _ => return Err(invalid("tree nodes need unique nonempty IDs")),
            },
            _ => return Err(invalid("tree nodes need unique nonempty IDs")),
        };
        self.seen.insert(id);
        if self.seen.len() > 128 {
            return Err(invalid("tree must contain at most 128 nodes"));
        }
        let index = self.ids.len() as u32;
        self.ids.push(id);
        let cost = integer(arg(node, "cost"), "node cost", 500, 0)? as usize;
        let loss = nonnegative(arg(node, "loss"), "node loss")?;
        let children = match node.get("children") {
            None => &[][..],
            Some(Value::Array(items)) if items.is_empty() || items.len() == 2 => &items[..],
            Some(_) => return Err(invalid("a node must have zero or two children")),
        };
        let mut choices: Choices = vec![None; self.budget + 1];
        if cost <= self.budget {
            choices[cost] = Some((loss, vec![index]));
        }
        if let [left, right] = children {
            let left = self.visit(left)?;
            let right = self.visit(right)?;
            self.combine(&mut choices, &left, &right);
        }
        Ok(choices)
    }
}

fn frontier(args: &Value) -> StoreResult<Value> {
    let budget = integer(arg(args, "budget"), "budget", 500, 0)? as usize;
    if has(args, "tree") == has(args, "trees") {
        return Err(invalid("supply exactly one of tree or trees"));
    }
    let single;
    let trees = match args.get("trees") {
        Some(Value::Array(items)) if (1..=128).contains(&items.len()) => &items[..],
        Some(_) => return Err(invalid("trees must contain 1 to 128 roots")),
        None => {
            single = [arg(args, "tree").clone()];
            &single[..]
        }
    };
    let mut state = Frontier {
        budget,
        seen: HashSet::new(),
        ids: Vec::new(),
    };
    let mut options: Choices = vec![None; budget + 1];
    options[0] = Some((zero(), Vec::new()));
    for tree in trees {
        let choices = state.visit(tree)?;
        let mut combined: Choices = vec![None; budget + 1];
        state.combine(&mut combined, &options, &choices);
        options = combined;
    }
    let mut best: Option<(usize, &Q, &Vec<u32>)> = None;
    for (cost, entry) in options.iter().enumerate() {
        let Some((loss, nodes)) = entry else { continue };
        let better = match best {
            None => true,
            Some((best_cost, best_loss, best_nodes)) => {
                (loss, cost)
                    .cmp(&(best_loss, best_cost))
                    .then_with(|| state.nodes_cmp(nodes, &[], best_nodes))
                    == Ordering::Less
            }
        };
        if better {
            best = Some((cost, loss, nodes));
        }
    }
    let (cost, loss, nodes) = best.ok_or_else(|| invalid("no feasible frontier for budget"))?;
    Ok(json!({
        "nodes": nodes.iter().map(|&i| state.ids[i as usize]).collect::<Vec<_>>(),
        "cost": cost, "loss": qj(loss),
        "budget_unit": echo_or(args, "budget_unit", "budget")?, "loss_unit": echo_or(args, "loss_unit", "loss")?,
    }))
}

// ---------------------------------------------------------------------------
// source_cover

struct Cover<'a> {
    names: Vec<&'a str>,
    rows: Vec<(u64, Q, Q)>,
    source_cost: Vec<Q>,
    excluded: Vec<u32>,
    target: u64,
    budget: Q,
    allow_overlap: bool,
    /// ((loss, cost, selected view mask), covered, overhead)
    best: Option<((Q, Q, u32), u64, Q)>,
}

impl Cover<'_> {
    fn chosen(&self, selected: u32) -> impl Iterator<Item = &str> {
        (0..self.names.len())
            .filter(move |j| selected & (1 << j) != 0)
            .map(|j| self.names[j])
    }

    fn search(&mut self, i: usize, covered: u64, selected: u32, cost: Q, loss: Q, overhead: Q) {
        if cost > self.budget || self.best.as_ref().is_some_and(|b| loss > b.0.0) {
            return;
        }
        if i == self.rows.len() {
            if covered & self.target == self.target {
                let better = match &self.best {
                    None => true,
                    Some(((best_loss, best_cost, best_selected), _, _)) => {
                        (&loss, &cost)
                            .cmp(&(best_loss, best_cost))
                            .then_with(|| self.chosen(selected).cmp(self.chosen(*best_selected)))
                            == Ordering::Less
                    }
                };
                if better {
                    self.best = Some(((loss, cost, selected), covered, overhead));
                }
            }
            return;
        }
        self.search(
            i + 1,
            covered,
            selected,
            cost.clone(),
            loss.clone(),
            overhead.clone(),
        );
        let (mask, view_cost, view_loss) = (
            self.rows[i].0,
            self.rows[i].1.clone(),
            self.rows[i].2.clone(),
        );
        if selected & self.excluded[i] != 0 || (!self.allow_overlap && mask & covered != 0) {
            return;
        }
        let new_sources = mask & !covered;
        let incremental: Q = (0..self.source_cost.len())
            .filter(|j| new_sources & (1 << j) != 0)
            .map(|j| &self.source_cost[j])
            .sum();
        self.search(
            i + 1,
            covered | mask,
            selected | (1 << i),
            cost + &view_cost + incremental,
            loss + view_loss,
            overhead + view_cost,
        );
    }
}

fn source_cover(args: &Value) -> StoreResult<Value> {
    let sources = match args.get("sources") {
        Some(Value::Array(items)) if (1..=32).contains(&items.len()) => items,
        _ => return Err(invalid("sources must contain 1 to 32 sources")),
    };
    let views = match args.get("views") {
        Some(Value::Array(items)) if (1..=16).contains(&items.len()) => items,
        _ => return Err(invalid("views must contain 1 to 16 views")),
    };
    let short_id = |item: &Value| match item.get("id") {
        Some(Value::String(id))
            if item.is_object() && !id.is_empty() && id.chars().count() <= 128 =>
        {
            Some(id.clone())
        }
        _ => None,
    };
    let mut source_index: HashMap<String, usize> = HashMap::new();
    let mut source_cost = Vec::new();
    let mut target = 0u64;
    for item in sources {
        let id = short_id(item)
            .ok_or_else(|| invalid("sources need nonempty IDs of at most 128 characters"))?;
        if source_index.contains_key(&id) {
            return Err(invalid("duplicate source ID"));
        }
        let required = match item.get("required") {
            None => true,
            Some(Value::Bool(b)) => *b,
            Some(_) => return Err(invalid("source required must be a boolean")),
        };
        source_index.insert(id, source_cost.len());
        if required {
            target |= 1 << source_cost.len();
        }
        source_cost.push(nonnegative(arg(item, "cost"), "source cost")?);
    }
    if target == 0 {
        return Err(invalid("at least one source must be required"));
    }
    let mut names: Vec<&str> = Vec::new();
    let mut rows = Vec::new();
    for view in views {
        let id = match view.get("id") {
            Some(Value::String(id))
                if view.is_object() && !id.is_empty() && id.chars().count() <= 128 =>
            {
                id.as_str()
            }
            _ => return Err(invalid("views need nonempty IDs of at most 128 characters")),
        };
        if names.contains(&id) {
            return Err(invalid("duplicate view ID"));
        }
        let ids = source_ids(arg(view, "sources"), &source_index, "view sources")?;
        if ids.is_empty() {
            return Err(invalid("each view must cover at least one source"));
        }
        names.push(id);
        let mask = ids.iter().fold(0u64, |acc, &s| acc | 1 << s);
        let view_cost = nonnegative(view.get("cost").unwrap_or(&json!(0)), "view cost")?;
        rows.push((
            mask,
            view_cost,
            nonnegative(arg(view, "loss"), "view loss")?,
        ));
    }
    let budget = nonnegative(arg(args, "budget"), "budget")?;
    let allow_overlap = match args.get("allow_overlap") {
        None => true,
        Some(Value::Bool(b)) => *b,
        Some(_) => return Err(invalid("allow_overlap must be a boolean")),
    };
    let conflicts = match args.get("conflicts") {
        None => &[][..],
        Some(Value::Array(items)) if items.len() <= 120 => &items[..],
        Some(_) => return Err(invalid("conflicts must be a list of view-ID pairs")),
    };
    let mut excluded = vec![0u32; rows.len()];
    for pair in conflicts {
        let indices: Option<Vec<usize>> = match pair {
            Value::Array(items) if items.len() == 2 => items
                .iter()
                .map(|x| x.as_str().and_then(|x| names.iter().position(|n| *n == x)))
                .collect(),
            _ => None,
        };
        match indices.as_deref() {
            Some(&[a, b]) if a != b => {
                excluded[a] |= 1 << b;
                excluded[b] |= 1 << a;
            }
            _ => {
                return Err(invalid(
                    "each conflict must contain two distinct known view IDs",
                ));
            }
        }
    }
    let mut cover = Cover {
        names,
        rows,
        source_cost,
        excluded,
        target,
        budget,
        allow_overlap,
        best: None,
    };
    cover.search(0, 0, 0, zero(), zero(), zero());
    let Some(((loss, cost, selected), covered, overhead)) = cover.best.take() else {
        return Ok(json!({"feasible": false}));
    };
    let chosen: Vec<&str> = cover.chosen(selected).collect();
    let covered_ids: Vec<Value> = sources
        .iter()
        .enumerate()
        .filter(|(i, _)| covered & (1 << i) != 0)
        .map(|(_, s)| s["id"].clone())
        .collect();
    Ok(json!({
        "feasible": true, "views": chosen, "sources": covered_ids,
        "cost": qj(&cost), "source_cost": qj(&(&cost - &overhead)),
        "view_cost": qj(&overhead), "loss": qj(&loss),
        "assumptions": "Each source is charged once; view overhead and loss are additive even for overlapping views. This is a finite supplied catalogue.",
    }))
}

// ---------------------------------------------------------------------------
// decision_bound

enum Horizon {
    Steps(i64),
    Discount(Q),
}

fn bound_json(reward: &Q, er: &Q, ep: &Q, horizon: Horizon, unit: Value) -> Value {
    let discrepancy = match horizon {
        Horizon::Steps(h) => {
            let h = Q::from_integer(h.into());
            &h * er + reward * ep * &h * (&h - Q::one()) / Q::from_integer(2.into())
        }
        Horizon::Discount(gamma) => {
            let rest = Q::one() - &gamma;
            er / &rest + &gamma * reward * ep / (&rest * &rest)
        }
    };
    json!({
        "value_discrepancy_bound": qj(&discrepancy),
        "policy_regret_bound": qj(&(Q::from_integer(2.into()) * &discrepancy)),
        "reward_unit": unit,
        "assumptions": "Uniform reward and transition errors, common actions and a causal recursive abstraction are required.",
    })
}

fn decision_bound(args: &Value) -> StoreResult<Value> {
    if ["process", "abstract", "state_map"]
        .iter()
        .any(|k| has(args, k))
    {
        return tabular_decision_bound(args);
    }
    let reward = nonnegative(arg(args, "reward_max"), "reward_max")?;
    let er = nonnegative(arg(args, "reward_error"), "reward_error")?;
    let ep = nonnegative(arg(args, "transition_tv"), "transition_tv")?;
    if ep > Q::one() {
        return Err(invalid("transition_tv must not exceed one"));
    }
    let horizon = if has(args, "horizon") {
        if has(args, "discount") {
            return Err(invalid("choose horizon or discount"));
        }
        Horizon::Steps(integer(&args["horizon"], "horizon", 1_000_000, 0)?)
    } else {
        let gamma = nonnegative(arg(args, "discount"), "discount")?;
        if gamma >= Q::one() {
            return Err(invalid("discount must be less than one"));
        }
        Horizon::Discount(gamma)
    };
    Ok(bound_json(
        &reward,
        &er,
        &ep,
        horizon,
        echo_or(args, "reward_unit", "reward")?,
    ))
}

struct Tabular {
    rewards: Vec<Vec<Q>>,
    /// transitions[state][action][next_state]
    transitions: Vec<Vec<Vec<Q>>>,
    states: usize,
    actions: usize,
}

struct TabularNumbers {
    common_denominator: BigInt,
}

impl TabularNumbers {
    fn number(&mut self, value: &Value, name: &str) -> StoreResult<Q> {
        let result = nonnegative(value, name)?;
        if bit_length(result.numer()) > 128 {
            return Err(invalid("tabular input numerator exceeds 128 bits"));
        }
        let reduced = Q::new(self.common_denominator.clone(), result.denom().clone());
        self.common_denominator = &self.common_denominator * reduced.denom();
        if bit_length(&self.common_denominator) > 96 {
            return Err(invalid("tabular input common denominator exceeds 96 bits"));
        }
        Ok(result)
    }

    fn model(&mut self, raw: &Value, name: &str) -> StoreResult<Tabular> {
        let map = match raw {
            Value::Object(map)
                if map.len() == 2
                    && map.contains_key("rewards")
                    && map.contains_key("transitions") =>
            {
                map
            }
            _ => {
                return Err(invalid(format!(
                    "{name} must contain rewards and transitions"
                )));
            }
        };
        let rewards = match &map["rewards"] {
            Value::Array(rows) if (1..=24).contains(&rows.len()) => rows,
            _ => return Err(invalid(format!("{name} must have 1 to 24 states"))),
        };
        let actions = match &rewards[0] {
            Value::Array(row) if (1..=12).contains(&row.len()) => row.len(),
            _ => return Err(invalid(format!("{name} must have 1 to 12 actions"))),
        };
        let states = rewards.len();
        let transitions = match &map["transitions"] {
            Value::Array(rows) if rows.len() == states => rows,
            _ => {
                return Err(invalid(format!(
                    "{name} transitions must match the state count"
                )));
            }
        };
        let mut parsed_rewards = Vec::with_capacity(states);
        let mut parsed_transitions = Vec::with_capacity(states);
        for (reward_row, transition_row) in rewards.iter().zip(transitions) {
            let reward_row = match reward_row {
                Value::Array(row) if row.len() == actions => row,
                _ => return Err(invalid(format!("{name} rewards must be rectangular"))),
            };
            let transition_row = match transition_row {
                Value::Array(row) if row.len() == actions => row,
                _ => {
                    return Err(invalid(format!(
                        "{name} transitions must match the action count"
                    )));
                }
            };
            parsed_rewards.push(
                reward_row
                    .iter()
                    .map(|x| self.number(x, "reward"))
                    .collect::<StoreResult<Vec<_>>>()?,
            );
            let mut rows = Vec::with_capacity(actions);
            for distribution in transition_row {
                let distribution = match distribution {
                    Value::Array(d) if d.len() == states => d,
                    _ => {
                        return Err(invalid(format!(
                            "{name} transition must match the state count"
                        )));
                    }
                };
                let row = distribution
                    .iter()
                    .map(|x| self.number(x, "transition probability"))
                    .collect::<StoreResult<Vec<_>>>()?;
                if !row.iter().sum::<Q>().is_one() {
                    return Err(invalid("transition probabilities must sum to one"));
                }
                rows.push(row);
            }
            parsed_transitions.push(rows);
        }
        Ok(Tabular {
            rewards: parsed_rewards,
            transitions: parsed_transitions,
            states,
            actions,
        })
    }
}

fn expectation(distribution: &[Q], value: &[Q]) -> Q {
    distribution.iter().zip(value).map(|(p, v)| p * v).sum()
}

/// One Bellman backup: values and first-maximizing actions per state.
fn optimize(model: &Tabular, value: &[Q]) -> (Vec<Q>, Vec<usize>) {
    let mut values = Vec::with_capacity(model.states);
    let mut policy = Vec::with_capacity(model.states);
    for (state, row) in model.rewards.iter().enumerate() {
        let choices: Vec<Q> = row
            .iter()
            .enumerate()
            .map(|(a, reward)| reward + expectation(&model.transitions[state][a], value))
            .collect();
        let best = first_max(&choices);
        values.push(choices[best].clone());
        policy.push(best);
    }
    (values, policy)
}

fn tabular_decision_bound(args: &Value) -> StoreResult<Value> {
    const ALLOWED: [&str; 5] = ["process", "abstract", "state_map", "horizon", "reward_unit"];
    let map = args
        .as_object()
        .ok_or_else(|| invalid("arguments must be an object"))?;
    if map.keys().any(|k| !ALLOWED.contains(&k.as_str())) {
        return Err(invalid(
            "tabular mode cannot be mixed with declared error constants or discount",
        ));
    }
    if !ALLOWED[..4].iter().all(|k| map.contains_key(*k)) {
        return Err(invalid(
            "tabular mode requires process, abstract, state_map and horizon",
        ));
    }
    let horizon = integer(&map["horizon"], "horizon", 32, 0)? as usize;
    let mut numbers = TabularNumbers {
        common_denominator: BigInt::one(),
    };
    let truth = numbers.model(&map["process"], "process")?;
    let abstraction = numbers.model(&map["abstract"], "abstract")?;
    if truth.actions != abstraction.actions {
        return Err(invalid("models must have the same action count"));
    }
    let (n, m) = (truth.states, abstraction.states);
    let mapping = match &map["state_map"] {
        Value::Array(items) if items.len() == n => items,
        _ => {
            return Err(invalid(
                "state_map must have one abstract state per process state",
            ));
        }
    };
    let mapping = mapping
        .iter()
        .map(|x| integer(x, "abstract state", m as i64 - 1, 0).map(|v| v as usize))
        .collect::<StoreResult<Vec<_>>>()?;

    let reward_max = truth
        .rewards
        .iter()
        .chain(&abstraction.rewards)
        .flatten()
        .max()
        .cloned()
        .unwrap_or_else(zero);
    let mut reward_error = zero();
    let mut transition_error = zero();
    for s in 0..n {
        for a in 0..truth.actions {
            let difference = (&truth.rewards[s][a] - &abstraction.rewards[mapping[s]][a]).abs();
            if difference > reward_error {
                reward_error = difference;
            }
            let mut mapped = vec![zero(); m];
            for (successor, probability) in truth.transitions[s][a].iter().enumerate() {
                mapped[mapping[successor]] += probability;
            }
            let tv: Q = mapped
                .iter()
                .zip(&abstraction.transitions[mapping[s]][a])
                .map(|(x, y)| (x - y).abs())
                .sum::<Q>()
                / Q::from_integer(2.into());
            if tv > transition_error {
                transition_error = tv;
            }
        }
    }

    let mut true_value = vec![zero(); n];
    let mut abstract_value = vec![zero(); m];
    let mut lifted_value = vec![zero(); n];
    let mut true_policy = Vec::with_capacity(horizon);
    let mut abstract_policy = Vec::with_capacity(horizon);
    for _ in 0..horizon {
        let (next_abstract, abstract_actions) = optimize(&abstraction, &abstract_value);
        let (next_true, true_actions) = optimize(&truth, &true_value);
        let next_lifted = (0..n)
            .map(|state| {
                let action = abstract_actions[mapping[state]];
                &truth.rewards[state][action]
                    + expectation(&truth.transitions[state][action], &lifted_value)
            })
            .collect();
        true_value = next_true;
        abstract_value = next_abstract;
        lifted_value = next_lifted;
        true_policy.push(true_actions);
        abstract_policy.push(abstract_actions);
    }
    true_policy.reverse();
    abstract_policy.reverse();
    let regrets: Vec<Q> = true_value
        .iter()
        .zip(&lifted_value)
        .map(|(x, y)| x - y)
        .collect();
    let witness = first_max(&regrets);
    let unit = echo_or(args, "reward_unit", "reward")?;
    let mut result = bound_json(
        &reward_max,
        &reward_error,
        &transition_error,
        Horizon::Steps(horizon as i64),
        unit,
    );
    let extra = json!({
        "reward_max": qj(&reward_max), "reward_error": qj(&reward_error),
        "transition_tv": qj(&transition_error), "horizon": horizon,
        "states": (0..n).map(|s| json!({
            "state": s, "abstract_state": mapping[s], "optimal_value": qj(&true_value[s]),
            "abstract_value": qj(&abstract_value[mapping[s]]),
            "lifted_value": qj(&lifted_value[s]), "regret": qj(&regrets[s]),
        })).collect::<Vec<_>>(),
        "worst_regret": qj(&regrets[witness]), "witness_state": witness,
        "true_policy": true_policy, "abstract_policy": abstract_policy,
        "policy_order": "chronological; each row gives the action at each state, ties choose the lowest action index",
        "assumptions": "The supplied tabular models, common action set, observable mapped successor, and zero terminal values define the comparison.",
    });
    if let (Some(target), Value::Object(extra)) = (result.as_object_mut(), extra) {
        target.extend(extra);
    }
    Ok(result)
}

// ---------------------------------------------------------------------------
// tolerance and robust_reader

fn tolerance(args: &Value) -> StoreResult<Value> {
    let groups = match args.get("groups") {
        Some(Value::Array(items)) if items.len() <= 16 => items,
        _ => return Err(invalid("groups must contain at most 16 source groups")),
    };
    let tolerance = nonnegative(arg(args, "tolerance"), "tolerance")?;
    let mut entries: Vec<(&str, Q, Q)> = Vec::with_capacity(groups.len());
    for item in groups {
        let id = match item.get("id") {
            Some(Value::String(id)) if item.is_object() && !id.is_empty() => id.as_str(),
            _ => return Err(invalid("groups need nonempty string IDs")),
        };
        entries.push((
            id,
            nonnegative(arg(item, "cost"), "cost")?,
            nonnegative(arg(item, "error_bound"), "error_bound")?,
        ));
    }
    if entries.iter().map(|e| e.0).collect::<HashSet<_>>().len() != entries.len() {
        return Err(invalid("duplicate group ID"));
    }
    let base_error: Q = entries.iter().map(|e| &e.2).sum();
    let mut best: Option<(Q, u32, Q)> = None;
    let chosen = |mask: u32| (0..entries.len()).filter(move |i| mask & (1 << i) != 0);
    for mask in 0..(1u32 << entries.len()) {
        let cost: Q = chosen(mask).map(|i| &entries[i].1).sum();
        let remaining = &base_error - chosen(mask).map(|i| &entries[i].2).sum::<Q>();
        if remaining <= tolerance {
            let better = match &best {
                None => true,
                Some((best_cost, best_mask, best_remaining)) => {
                    cost.cmp(best_cost)
                        .then_with(|| {
                            chosen(mask)
                                .map(|i| entries[i].0)
                                .cmp(chosen(*best_mask).map(|i| entries[i].0))
                        })
                        .then_with(|| remaining.cmp(best_remaining))
                        == Ordering::Less
                }
            };
            if better {
                best = Some((cost, mask, remaining));
            }
        }
    }
    let (cost, mask, remaining) = best.ok_or_else(|| invalid("no feasible read set"))?;
    Ok(json!({
        "read_groups": chosen(mask).map(|i| entries[i].0).collect::<Vec<_>>(),
        "cost": qj(&cost), "residual_bound": qj(&remaining),
        "tolerance": qj(&tolerance), "cost_unit": echo_or(args, "cost_unit", "cost")?,
        "error_unit": echo_or(args, "error_unit", "error")?,
        "assumptions": "Supplied nonnegative group bounds are additive; an exact read removes its group bound.",
    }))
}

fn robust_reader(args: &Value) -> StoreResult<Value> {
    let raw_vertices = match args.get("vertices") {
        Some(Value::Array(items)) if (1..=128).contains(&items.len()) => items,
        _ => return Err(invalid("vertices must contain 1 to 128 posterior vectors")),
    };
    let mut vertices: Vec<Vec<Q>> = Vec::with_capacity(raw_vertices.len());
    for row in raw_vertices {
        let row = match row {
            Value::Array(items) if (1..=128).contains(&items.len()) => items,
            _ => return Err(invalid("each posterior must have 1 to 128 coordinates")),
        };
        let posterior = row
            .iter()
            .map(|v| nonnegative(v, "posterior probability"))
            .collect::<StoreResult<Vec<Q>>>()?;
        if !posterior.iter().sum::<Q>().is_one() {
            return Err(invalid("each posterior must sum to one"));
        }
        if vertices
            .first()
            .is_some_and(|first| first.len() != posterior.len())
        {
            return Err(invalid("posterior dimensions must match"));
        }
        vertices.push(posterior);
    }
    let dimension = vertices[0].len();
    let raw_actions = match args.get("actions") {
        Some(Value::Array(items)) if (1..=64).contains(&items.len()) => items,
        _ => return Err(invalid("actions must contain 1 to 64 actions")),
    };
    let mut actions: Vec<(Atom, Vec<Q>)> = Vec::with_capacity(raw_actions.len());
    let mut seen = HashSet::new();
    for action in raw_actions {
        let id = match action {
            Value::Object(map) if map.contains_key("id") => atom(&map["id"])?,
            _ => return Err(invalid("each action needs an id and losses")),
        };
        if !seen.insert(id.clone()) {
            return Err(invalid("action IDs must be unique"));
        }
        let losses = match action.get("losses") {
            Some(Value::Array(items)) if items.len() == dimension => items,
            _ => return Err(invalid("action losses must match posterior dimensions")),
        };
        let losses = losses
            .iter()
            .map(|x| nonnegative(x, "action loss"))
            .collect::<StoreResult<Vec<Q>>>()?;
        actions.push((id, losses));
    }
    let tolerance = nonnegative(arg(args, "tolerance"), "tolerance")?;
    let requested = match args.get("action") {
        Some(value) => Some(atom(value)?),
        None => None,
    };
    if requested.as_ref().is_some_and(|r| !seen.contains(r)) {
        return Err(invalid("requested action is not in actions"));
    }
    let risks: Vec<Vec<Q>> = actions
        .iter()
        .map(|(_, losses)| vertices.iter().map(|v| expectation(v, losses)).collect())
        .collect();
    let bayes: Vec<Q> = (0..vertices.len())
        .map(|j| {
            risks
                .iter()
                .map(|r| &r[j])
                .min()
                .cloned()
                .unwrap_or_else(zero)
        })
        .collect();
    let regrets: Vec<Vec<Q>> = risks
        .iter()
        .map(|row| row.iter().zip(&bayes).map(|(r, b)| r - b).collect())
        .collect();
    let max_regret_index: Vec<usize> = regrets.iter().map(|row| first_max(row)).collect();
    let max_risk_index: Vec<usize> = risks.iter().map(|row| first_max(row)).collect();
    let max_regrets: Vec<&Q> = regrets
        .iter()
        .zip(&max_regret_index)
        .map(|(row, &j)| &row[j])
        .collect();
    let max_risks: Vec<&Q> = risks
        .iter()
        .zip(&max_risk_index)
        .map(|(row, &j)| &row[j])
        .collect();
    let minimax = first_min(&max_regrets);
    let risk_minimax = first_min(&max_risks);
    let selected = match &requested {
        None => minimax,
        Some(r) => actions
            .iter()
            .position(|(id, _)| id == r)
            .unwrap_or(minimax),
    };
    Ok(json!({
        "actions": actions.iter().enumerate().map(|(i, (id, _))| json!({
            "id": id.json(), "max_regret": qj(max_regrets[i]), "regret_vertex": max_regret_index[i],
            "max_risk": qj(max_risks[i]), "risk_vertex": max_risk_index[i],
        })).collect::<Vec<_>>(),
        "minimax_action": actions[minimax].0.json(), "minimax_regret": qj(max_regrets[minimax]),
        "minimax_risk_action": actions[risk_minimax].0.json(),
        "selected_action": actions[selected].0.json(), "selected_regret": qj(max_regrets[selected]),
        "tolerance": qj(&tolerance), "certified": max_regrets[selected] <= &tolerance,
        "assumptions": "Certificate requires the actual full-history posterior to lie in the convex hull of supplied vertices and the supplied losses to apply.",
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha2::{Digest, Sha256};

    /// SHA-256 of Python `json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n"`.
    fn digest(value: &Value) -> String {
        let mut text = serde_json::to_string(value).unwrap_or_default();
        text.push('\n');
        Sha256::digest(text.as_bytes())
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect()
    }

    /// The `acquisition_memo` bounded-memoization fixture.
    fn memo_fixture() -> Value {
        let worlds: Vec<Value> = (0u32..128)
            .map(|i| {
                let sources: Map<String, Value> = (0..7)
                    .map(|j| {
                        (
                            format!("s{j}"),
                            Value::String(format!("{}{}", (i >> j) & 1, "a".repeat(3071))),
                        )
                    })
                    .collect();
                json!({"weight": "1/128", "target": i.count_ones() % 2, "sources": sources})
            })
            .collect();
        let sources: Vec<Value> = (0..7)
            .map(|j| json!({"id": format!("s{j}"), "cost": 0, "budget": 1}))
            .collect();
        json!({"worlds": worlds, "sources": sources, "budget": 7})
    }

    /// Ten informative two- and three-valued sources over 128 worlds with small costs
    /// (mirrors a Python generator; the expected digests come from the Python oracle).
    fn heavy_request(sources: usize, budget: u32) -> Value {
        let worlds: Vec<Value> = (0u32..128)
            .map(|i| {
                let values: Map<String, Value> = (0..sources as u32)
                    .map(|j| {
                        (
                            format!("s{j}"),
                            Value::String(((i >> (j % 7)) % (2 + j % 2)).to_string()),
                        )
                    })
                    .collect();
                json!({"weight": "1/128", "target": i.count_ones() % 3, "sources": values})
            })
            .collect();
        let options: Vec<Value> = (0..sources)
            .map(|j| json!({"id": format!("s{j}"), "cost": format!("{}/1000", j + 1), "budget": 1 + j % 2}))
            .collect();
        json!({"worlds": worlds, "sources": options, "budget": budget})
    }

    /// Ten three-valued sources whose partitions rarely collapse (about 85,000 Python states).
    fn wide_request(multiplier: u32) -> Value {
        let worlds: Vec<Value> = (0u32..128)
            .map(|i| {
                let values: Map<String, Value> = (0..10u32)
                    .map(|j| {
                        (
                            format!("s{j}"),
                            Value::String(((i * (2 * j + multiplier)) / (j + 2) % 3).to_string()),
                        )
                    })
                    .collect();
                json!({"weight": "1/128", "target": (i * 5 + i / 9) % 4, "sources": values})
            })
            .collect();
        let options: Vec<Value> = (0..10)
            .map(|j| json!({"id": format!("s{j}"), "cost": format!("{}/2000", j + 1), "budget": 1}))
            .collect();
        json!({"worlds": worlds, "sources": options, "budget": 10})
    }

    fn assert_budget_parity(request: &Value, expected: &str) -> MemoStats {
        let (full, stats) = acquire(request, MEMO_BUDGET_BYTES).expect("acquire");
        assert_eq!(digest(&full), expected);
        assert!(stats.peak_bytes <= MEMO_BUDGET_BYTES);
        assert!(stats.admissions > 0 && stats.first_admission_bytes > 0);
        assert_eq!(run("acquire", request).expect("run"), full);
        for budget in [0, stats.first_admission_bytes - 1, stats.peak_bytes / 2] {
            let (value, capped) = acquire(request, budget).expect("capped acquire");
            assert_eq!(value, full, "memo budget {budget}");
            assert!(
                capped.declines > 0,
                "memo budget {budget} must decline admissions"
            );
            assert!(capped.peak_bytes <= budget);
            assert!(capped.solves >= stats.solves);
        }
        stats
    }

    #[test]
    fn acquisition_memo_fixture_is_identical_at_every_budget() {
        let request = memo_fixture();
        assert_eq!(
            digest(&request),
            "091d5f4d316619b6bee4a9c90471a95a5fe009c9f655220d210aca25ac23dd8d"
        );
        let stats = assert_budget_parity(
            &request,
            "f31a61ad879e9b3b833c3ff84198a49900ee12ca833167b9808501a48258b413",
        );
        assert_eq!(stats.declines, 0);
    }

    #[test]
    fn heavy_acquisition_is_identical_at_every_budget() {
        assert_budget_parity(
            &heavy_request(6, 6),
            "bfa4bceaf2ab294327df4fa35123fbca3ebcf41a34d13d91c4deedfce305cb52",
        );
    }

    /// Diagnostic: `cargo test --release --lib heavy_acquisition_stats -- --ignored --nocapture`.
    #[test]
    #[ignore]
    fn heavy_acquisition_stats() {
        let request = heavy_request(10, 12);
        for budget in [usize::MAX, MEMO_BUDGET_BYTES, 1 << 20, 1 << 18, 0] {
            let start = std::time::Instant::now();
            let (value, stats) = acquire(&request, budget).expect("acquire");
            eprintln!("budget {budget}: {stats:?} in {:?}", start.elapsed());
            assert_eq!(
                digest(&value),
                "8d744fdc0e8694e5d52eb0fbe09500eeba4e9566cbdc406e9766ec333584e0f0"
            );
        }
        for (multiplier, expected) in [
            (
                3,
                "b90c0b003bdc67d24dbd6f8e5352a20540a68d8497a086f86fce21424929f72b",
            ),
            (
                5,
                "1391ff41b27ab8646b00763ec13673c40697fe066c86d15ba54bfa5d89c63ddd",
            ),
        ] {
            let request = wide_request(multiplier);
            for budget in [usize::MAX, MEMO_BUDGET_BYTES] {
                let start = std::time::Instant::now();
                let (value, stats) = acquire(&request, budget).expect("acquire");
                eprintln!(
                    "wide {multiplier} budget {budget}: {stats:?} in {:?}",
                    start.elapsed()
                );
                assert_eq!(digest(&value), expected);
            }
        }
    }

    /// Python `json.loads` number text reaches `_number` as an int or a float repr.
    #[test]
    fn raw_number_text_matches_python() {
        let cases = [
            ("1.50", Ok("3/2")),
            ("1E5", Ok("100000")),
            ("-0", Ok("0")),
            ("-0.0", Ok("0")),
            ("1e-400", Ok("0")),
            ("1e22", Ok("10000000000000000000000")),
            ("12345678901234567890", Ok("12345678901234567890")),
            ("0.1", Ok("1/10")),
            ("2.5E-3", Ok("1/400")),
            ("123456789012345678.0", Ok("123456789012345680")),
            ("1e301", Err("tolerance exceeds numeric limits")),
            ("5e-324", Err("tolerance exceeds numeric limits")),
            ("1e400", Err("tolerance must be a finite rational number")),
        ];
        for (raw, expected) in cases {
            let args: Value =
                serde_json::from_str(&format!("{{\"groups\": [], \"tolerance\": {raw}}}"))
                    .expect("json");
            let got = tolerance(&args)
                .map(|v| v["tolerance"].clone())
                .map_err(|e| e.message);
            match expected {
                Ok(text) => assert_eq!(got, Ok(Value::String(text.into())), "{raw}"),
                Err(message) => assert_eq!(got, Err(message.to_owned()), "{raw}"),
            }
        }
        let big = "{\"groups\": [], \"tolerance\": 1.5e300}".to_string();
        let value = tolerance(&serde_json::from_str(&big).expect("json")).expect("tolerance");
        assert_eq!(
            value["tolerance"],
            Value::String(format!("15{}", "0".repeat(299)))
        );
    }
}
