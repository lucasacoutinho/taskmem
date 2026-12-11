use core::ops::ControlFlow;
use ephyra::{Gen, GenExt, Source, gens};
use serde_json::{Map, Number, Value};
use taskmem::features::digest::{canonical_json, json_digest, sha256_hex};

fn draw_json(source: &mut Source, depth: usize) -> Value {
    let max_kind = if depth == 0 { 4 } else { 6 };
    match source.int(0..=max_kind) {
        0 => Value::Null,
        1 => Value::Bool(source.bool()),
        2 => Value::Number(Number::from(source.int(-1_000_000i64..=1_000_000))),
        3 => {
            let scaled = source.int(-10_000i64..=10_000) as f64 / 128.0;
            Value::Number(Number::from_f64(scaled).unwrap())
        }
        4 => {
            let s = source.draw(&gens::string_len(gens::char(), 0..=16));
            Value::String(s)
        }
        5 => {
            let len = source.int(0usize..=4);
            Value::Array((0..len).map(|_| draw_json(source, depth - 1)).collect())
        }
        _ => {
            let len = source.int(0usize..=4);
            let mut map = Map::new();
            for _ in 0..len {
                let k = source.draw(&gens::string_len(gens::char(), 0..=8));
                map.insert(k, draw_json(source, depth - 1));
            }
            Value::Object(map)
        }
    }
}

#[ephyra::generator(metrics = json_metrics)]
fn json_values() -> impl Gen<Value = Value> {
    (|source: &mut Source| draw_json(source, 2))
        .with_shrink(|value, visit| {
            match value {
                Value::Array(items) if !items.is_empty() => {
                    visit(Value::Array(items[..items.len() - 1].to_vec()))?;
                    visit(items[0].clone())?;
                }
                Value::Object(map) if !map.is_empty() => {
                    let mut smaller = map.clone();
                    let last = smaller.keys().next_back().cloned().unwrap();
                    smaller.remove(&last);
                    visit(Value::Object(smaller))?;
                }
                Value::String(s) if !s.is_empty() => {
                    let cut = s.floor_char_boundary(s.len() / 2);
                    visit(Value::String(s[..cut].to_owned()))?;
                }
                Value::Null => {}
                _ => {
                    visit(Value::Null)?;
                }
            }
            ControlFlow::Continue(())
        })
        .with_mutate(|value, source| match value {
            Value::Array(items) => {
                let mut next = items.clone();
                if next.is_empty() || source.bool() {
                    next.push(draw_json(source, 1));
                } else {
                    next.pop();
                }
                Value::Array(next)
            }
            Value::Object(map) => {
                let mut next = map.clone();
                let k = source.draw(&gens::string_len(gens::char(), 1..=6));
                next.insert(k, draw_json(source, 1));
                Value::Object(next)
            }
            _ => draw_json(source, 2),
        })
}

fn json_metrics(value: &Value, _: usize) -> Vec<(&'static str, f64)> {
    let kind = match value {
        Value::Null => 0.0,
        Value::Bool(_) => 1.0,
        Value::Number(_) => 2.0,
        Value::String(_) => 3.0,
        Value::Array(_) => 4.0,
        Value::Object(_) => 5.0,
    };
    vec![("kind", kind)]
}

#[ephyra::test(config = crate::coverage_for("taskmem"))]
fn canonical_json_is_idempotent_and_key_order_invariant(
    #[ephyra(gen = json_values())] value: Value,
) {
    let encoded = canonical_json(&value).unwrap();
    let reparsed: Value = serde_json::from_str(&encoded).unwrap();
    let reencoded = canonical_json(&reparsed).unwrap();
    assert_eq!(encoded, reencoded);

    let digest1 = json_digest(&value).unwrap();
    let digest2 = json_digest(&reparsed).unwrap();
    assert_eq!(digest1, digest2);
    assert_eq!(digest1.len(), 64);
    assert!(
        digest1
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
    );
    assert_eq!(digest1, sha256_hex(encoded.as_bytes()));
}

#[ephyra::test(config = crate::coverage_for("taskmem"))]
fn canonical_json_normalizes_negative_zero_and_object_permutations(
    #[ephyra(gen = gens::vec((gens::string_len(gens::char(), 1..=8), gens::int(-100i64..=100))).len(1..=8))]
    entries: Vec<(String, i64)>,
) {
    let mut forward = Map::new();
    let mut reverse = Map::new();
    for (k, v) in &entries {
        forward.insert(k.clone(), Value::Number(Number::from(*v)));
    }
    for (k, v) in entries.iter().rev() {
        reverse
            .entry(k.clone())
            .or_insert(Value::Number(Number::from(*v)));
    }
    // Overwrite in forward order on a fresh reverse-built map to ensure identical logical entries.
    let mut permuted = Map::new();
    for (k, v) in forward.iter().rev() {
        permuted.insert(k.clone(), v.clone());
    }
    assert_eq!(
        canonical_json(&Value::Object(forward.clone())).unwrap(),
        canonical_json(&Value::Object(permuted.clone())).unwrap(),
    );
    assert_eq!(
        json_digest(&Value::Object(forward)).unwrap(),
        json_digest(&Value::Object(permuted)).unwrap(),
    );

    let neg_zero_int: Value = serde_json::from_str("-0").unwrap();
    assert_eq!(canonical_json(&neg_zero_int).unwrap(), "0");
}
