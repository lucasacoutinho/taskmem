//! Finite integer-weighted relational operations over typed JSON records
//! (port of `taskmem/signed_views.py`).
//!
//! A bag maps each record's canonical JSON key to a nonzero weight. Scalars
//! keep their JSON types distinct, so `true` and `1` never compare equal.
//!
//! Python iterates records and object fields in insertion order and joins over
//! a `set` union; this port uses canonical key order throughout. The result is
//! the same whenever at most one kind of validation error is present.

use std::collections::{BTreeMap, HashMap};

use num_bigint::BigInt;
use num_traits::Zero;
use serde_json::{Map, Value, json};

use super::num::{bit_length, ij, invalid, need, py_int, py_repr_str};
use crate::domain::StoreResult;
use crate::math::machine::write_json_str;

const MAX_ENTRIES: usize = 256;
const MAX_FIELDS: usize = 64;
const MAX_TEXT: usize = 4096;
const MAX_WEIGHT_BITS: u64 = 1024;
const MAX_INTEGER_BITS: u64 = 2048;

#[derive(Clone, PartialEq, Eq, Hash)]
enum Scalar {
    Null,
    Bool(bool),
    Int(BigInt),
    Str(String),
}

impl Scalar {
    /// `_scalar`
    fn parse(value: &Value) -> StoreResult<Self> {
        let scalar = match value {
            Value::Null => Some(Scalar::Null),
            Value::Bool(b) => Some(Scalar::Bool(*b)),
            Value::String(s) => (s.chars().count() <= MAX_TEXT).then(|| Scalar::Str(s.clone())),
            _ => py_int(value)
                .filter(|i| bit_length(i) <= MAX_INTEGER_BITS)
                .map(Scalar::Int),
        };
        scalar.ok_or_else(|| {
            invalid("field values must be bounded JSON scalars: null, boolean, integer or string")
        })
    }

    fn write(&self, out: &mut String) {
        match self {
            Scalar::Null => out.push_str("null"),
            Scalar::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Scalar::Int(i) => out.push_str(&i.to_string()),
            Scalar::Str(s) => write_json_str(out, s),
        }
    }

    fn to_value(&self) -> Value {
        match self {
            Scalar::Null => Value::Null,
            Scalar::Bool(b) => Value::Bool(*b),
            Scalar::Int(i) => ij(i),
            Scalar::Str(s) => Value::String(s.clone()),
        }
    }
}

#[derive(Clone)]
struct Record {
    kind: String,
    fields: BTreeMap<String, Scalar>,
}

impl Record {
    /// `_record`
    fn parse(value: &Value) -> StoreResult<Self> {
        let map = match value {
            Value::Object(map)
                if map.len() == 2 && map.contains_key("type") && map.contains_key("fields") =>
            {
                map
            }
            _ => return Err(invalid("record must contain exactly type and fields")),
        };
        let kind = text(&map["type"], "record type")?.to_owned();
        let fields = map["fields"]
            .as_object()
            .filter(|f| f.len() <= MAX_FIELDS)
            .ok_or_else(|| {
                invalid(format!(
                    "fields must be an object with at most {MAX_FIELDS} entries"
                ))
            })?;
        let mut parsed = BTreeMap::new();
        for (name, value) in fields {
            check_text(name, "field name")?;
            parsed.insert(name.clone(), Scalar::parse(value)?);
        }
        Ok(Record {
            kind,
            fields: parsed,
        })
    }

    /// `_record` for a joined record built from already valid parts.
    fn checked(kind: &str, fields: BTreeMap<String, Scalar>) -> StoreResult<Self> {
        if fields.len() > MAX_FIELDS {
            return Err(invalid(format!(
                "fields must be an object with at most {MAX_FIELDS} entries"
            )));
        }
        for name in fields.keys() {
            check_text(name, "field name")?;
        }
        Ok(Record {
            kind: kind.to_owned(),
            fields,
        })
    }

    /// `_key`: `json.dumps(record, ensure_ascii=True, sort_keys=True, separators=(",", ":"))`.
    fn key(&self) -> String {
        let mut out = String::from("{\"fields\":{");
        for (i, (name, value)) in self.fields.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            write_json_str(&mut out, name);
            out.push(':');
            value.write(&mut out);
        }
        out.push_str("},\"type\":");
        write_json_str(&mut out, &self.kind);
        out.push('}');
        out
    }

    fn to_value(&self) -> Value {
        let fields: Map<String, Value> = self
            .fields
            .iter()
            .map(|(k, v)| (k.clone(), v.to_value()))
            .collect();
        json!({"type": self.kind, "fields": fields})
    }

    /// `_require_fields`
    fn require(&self, fields: &[&str]) -> StoreResult<()> {
        if fields.iter().any(|f| !self.fields.contains_key(*f)) {
            return Err(invalid("record is missing a requested field"));
        }
        Ok(())
    }
}

/// Records by canonical key, with their summed weights.
type Bag = BTreeMap<String, (Record, BigInt)>;

fn check_text(value: &str, name: &str) -> StoreResult<()> {
    if value.is_empty() || value.chars().count() > MAX_TEXT {
        return Err(invalid(format!(
            "{name} must be a nonempty string of at most {MAX_TEXT} characters"
        )));
    }
    Ok(())
}

/// `_text`
fn text<'a>(value: &'a Value, name: &str) -> StoreResult<&'a str> {
    match value {
        Value::String(s) => check_text(s, name).map(|()| s.as_str()),
        _ => Err(invalid(format!(
            "{name} must be a nonempty string of at most {MAX_TEXT} characters"
        ))),
    }
}

fn check_weight(value: &BigInt) -> StoreResult<()> {
    if bit_length(value) > MAX_WEIGHT_BITS {
        return Err(invalid(format!(
            "weight must be an integer of at most {MAX_WEIGHT_BITS} bits"
        )));
    }
    Ok(())
}

/// `_weight`
fn weight(value: &Value) -> StoreResult<BigInt> {
    let weight = py_int(value).ok_or_else(|| {
        invalid(format!(
            "weight must be an integer of at most {MAX_WEIGHT_BITS} bits"
        ))
    })?;
    check_weight(&weight)?;
    Ok(weight)
}

/// `_bag`
fn bag(value: &Value, name: &str) -> StoreResult<Bag> {
    let entries = value
        .as_array()
        .filter(|e| e.len() <= MAX_ENTRIES)
        .ok_or_else(|| {
            invalid(format!(
                "{name} must be an array with at most {MAX_ENTRIES} entries"
            ))
        })?;
    let mut result = Bag::new();
    for entry in entries {
        let map = match entry {
            Value::Object(map)
                if map.len() == 2 && map.contains_key("record") && map.contains_key("weight") =>
            {
                map
            }
            _ => {
                return Err(invalid(
                    "bag entries must contain exactly record and weight",
                ));
            }
        };
        let record = Record::parse(&map["record"])?;
        let key = record.key();
        let weight = weight(&map["weight"])?;
        match result.get_mut(&key) {
            Some((_, total)) => *total += weight,
            None => {
                result.insert(key, (record, weight));
            }
        }
    }
    compact(result)
}

/// `_compact`: drop zero weights, then bound the size and every weight.
fn compact(mut bag: Bag) -> StoreResult<Bag> {
    bag.retain(|_, (_, weight)| !weight.is_zero());
    if bag.len() > MAX_ENTRIES {
        return Err(invalid(format!(
            "result exceeds {MAX_ENTRIES} distinct records"
        )));
    }
    for (_, weight) in bag.values() {
        check_weight(weight)?;
    }
    Ok(bag)
}

/// `_output`: entries in canonical key order.
fn output(bag: Bag) -> StoreResult<Value> {
    let entries: Vec<Value> = compact(bag)?
        .values()
        .map(|(record, weight)| json!({"record": record.to_value(), "weight": ij(weight)}))
        .collect();
    Ok(json!({"bag": entries}))
}

fn accumulate(result: &mut Bag, record: Record, weight: &BigInt) {
    let key = record.key();
    match result.get_mut(&key) {
        Some((_, total)) => *total += weight,
        None => {
            result.insert(key, (record, weight.clone()));
        }
    }
}

/// `_fields`
fn field_list<'a>(value: &'a Value, name: &str) -> StoreResult<Vec<&'a str>> {
    let items = value
        .as_array()
        .filter(|f| f.len() <= MAX_FIELDS)
        .ok_or_else(|| {
            invalid(format!(
                "{name} must be an array of at most {MAX_FIELDS} field names"
            ))
        })?;
    let fields = items
        .iter()
        .map(|f| text(f, name))
        .collect::<StoreResult<Vec<_>>>()?;
    let mut sorted = fields.clone();
    sorted.sort_unstable();
    sorted.dedup();
    if sorted.len() != fields.len() {
        return Err(invalid(format!("{name} must not contain duplicate fields")));
    }
    Ok(fields)
}

/// `_pairs`
fn pairs(value: &Value) -> StoreResult<Vec<(&str, &str)>> {
    let items = value
        .as_array()
        .filter(|p| p.len() <= MAX_FIELDS)
        .ok_or_else(|| invalid("on must be an array of field-name pairs"))?;
    let mut pairs = Vec::with_capacity(items.len());
    for pair in items {
        let pair = pair
            .as_array()
            .filter(|p| p.len() == 2)
            .ok_or_else(|| invalid("each join condition must be a pair of field names"))?;
        pairs.push((
            text(&pair[0], "left field")?,
            text(&pair[1], "right field")?,
        ));
    }
    let mut sorted = pairs.clone();
    sorted.sort_unstable();
    sorted.dedup();
    if sorted.len() != pairs.len() {
        return Err(invalid("join conditions must not repeat"));
    }
    Ok(pairs)
}

fn select(args: &Value) -> StoreResult<Bag> {
    let bag = bag(need(args, "bag")?, "bag")?;
    let kind = text(need(args, "type")?, "type")?;
    let equals = need(args, "equals")?
        .as_object()
        .filter(|e| e.len() <= MAX_FIELDS)
        .ok_or_else(|| invalid("equals must be a bounded field-to-scalar object"))?;
    let mut criteria = Vec::with_capacity(equals.len());
    for (name, value) in equals {
        check_text(name, "field name")?;
        criteria.push((name, Scalar::parse(value)?));
    }
    Ok(bag
        .into_iter()
        .filter(|(_, (record, _))| {
            record.kind == kind
                && criteria
                    .iter()
                    .all(|(name, value)| record.fields.get(*name) == Some(value))
        })
        .collect())
}

fn project(args: &Value) -> StoreResult<Bag> {
    let bag = bag(need(args, "bag")?, "bag")?;
    let output_type = text(need(args, "output_type")?, "output_type")?;
    let fields = field_list(need(args, "fields")?, "fields")?;
    let mut result = Bag::new();
    for (record, weight) in bag.values() {
        record.require(&fields)?;
        let projected = fields
            .iter()
            .map(|f| ((*f).to_owned(), record.fields[*f].clone()))
            .collect();
        accumulate(
            &mut result,
            Record {
                kind: output_type.to_owned(),
                fields: projected,
            },
            weight,
        );
    }
    Ok(result)
}

/// One join input row: a record with its bag and delta weights.
struct Row<'a> {
    record: &'a Record,
    weight: BigInt,
    delta: BigInt,
}

/// `_join_rows` over the union of bag and delta keys, in key order.
fn join_rows<'a>(
    bag: &'a Bag,
    delta: &'a Bag,
    fields: &'a [&str],
) -> impl Iterator<Item = StoreResult<(Vec<&'a Scalar>, Row<'a>)>> + 'a {
    let mut keys: Vec<&String> = bag
        .keys()
        .chain(delta.keys().filter(|k| !bag.contains_key(*k)))
        .collect();
    keys.sort_unstable();
    keys.into_iter().filter_map(move |key| {
        let (record, _) = bag.get(key).or_else(|| delta.get(key))?;
        let weight = bag.get(key).map_or_else(BigInt::zero, |(_, w)| w.clone());
        let delta = delta.get(key).map_or_else(BigInt::zero, |(_, d)| d.clone());
        let row = record.require(fields).map(|()| {
            let signature = fields.iter().map(|f| &record.fields[*f]).collect();
            (
                signature,
                Row {
                    record,
                    weight,
                    delta,
                },
            )
        });
        Some(row)
    })
}

/// `_join`; `changes` holds the left and right deltas for `join_delta`.
fn join(
    left: &Bag,
    right: &Bag,
    output_type: &str,
    on: &[(&str, &str)],
    changes: Option<(&Bag, &Bag)>,
) -> StoreResult<Bag> {
    let empty = Bag::new();
    let (left_delta, right_delta) = changes.unwrap_or((&empty, &empty));
    let left_fields: Vec<&str> = on.iter().map(|(a, _)| *a).collect();
    let right_fields: Vec<&str> = on.iter().map(|(_, b)| *b).collect();
    let mut index: HashMap<Vec<&Scalar>, Vec<Row>> = HashMap::new();
    for row in join_rows(right, right_delta, &right_fields) {
        let (signature, row) = row?;
        index.entry(signature).or_default().push(row);
    }
    let mut result = Bag::new();
    for row in join_rows(left, left_delta, &left_fields) {
        let (signature, l) = row?;
        for r in index.get(&signature).map_or(&[][..], Vec::as_slice) {
            let weight = match changes {
                None => &l.weight * &r.weight,
                Some(_) => &l.delta * &r.weight + &l.weight * &r.delta + &l.delta * &r.delta,
            };
            if weight.is_zero() {
                continue;
            }
            // Joined records keep both inputs, so distinct pairs never collide.
            if result.len() >= MAX_ENTRIES {
                return Err(invalid(format!(
                    "result exceeds {MAX_ENTRIES} distinct records"
                )));
            }
            let mut fields = BTreeMap::new();
            fields.insert("left.type".to_owned(), Scalar::Str(l.record.kind.clone()));
            fields.insert("right.type".to_owned(), Scalar::Str(r.record.kind.clone()));
            for (name, value) in &l.record.fields {
                fields.insert(format!("left.field.{name}"), value.clone());
            }
            for (name, value) in &r.record.fields {
                fields.insert(format!("right.field.{name}"), value.clone());
            }
            let joined = Record::checked(output_type, fields)?;
            check_weight(&weight)?;
            result.insert(joined.key(), (joined, weight));
        }
    }
    Ok(result)
}

pub(crate) fn run(operation: &str, args: &Value) -> StoreResult<Value> {
    let result = match operation {
        "add" => {
            let mut result = bag(need(args, "left")?, "left")?;
            for (record, weight) in bag(need(args, "right")?, "right")?.into_values() {
                accumulate(&mut result, record, &weight);
            }
            result
        }
        "select" => select(args)?,
        "project" => project(args)?,
        "join" | "join_delta" => {
            let left = bag(need(args, "left")?, "left")?;
            let right = bag(need(args, "right")?, "right")?;
            let output_type = text(need(args, "output_type")?, "output_type")?;
            let on = pairs(need(args, "on")?)?;
            if operation == "join" {
                join(&left, &right, output_type, &on, None)?
            } else {
                let left_delta = bag(need(args, "left_delta")?, "left_delta")?;
                let right_delta = bag(need(args, "right_delta")?, "right_delta")?;
                join(
                    &left,
                    &right,
                    output_type,
                    &on,
                    Some((&left_delta, &right_delta)),
                )?
            }
        }
        _ => {
            return Err(invalid(format!(
                "unknown signed_views operation {}",
                py_repr_str(operation)
            )));
        }
    };
    output(result)
}
