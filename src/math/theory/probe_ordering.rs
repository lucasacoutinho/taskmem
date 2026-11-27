//! Exact expected-work ordering for independent, distinct-key conjunctions
//! (port of `taskmem/probe_ordering.py`).

use std::collections::HashSet;

use serde_json::{Map, Value, json};

use super::num::{Q, array, invalid, need, py_repr_str, qj, rational, uj};
use crate::domain::StoreResult;

/// `taskmem.evidence.MAX_QUERY_ITEMS`
const MAX_QUERY_ITEMS: usize = 128;

pub(crate) fn run(operation: &str, args: &Value) -> StoreResult<Value> {
    match operation {
        "plan" => plan(
            need(args, "claims")?,
            need(args, "costs")?,
            need(args, "pass_probabilities")?,
        ),
        _ => Err(invalid(format!(
            "unknown probe_ordering operation {}",
            py_repr_str(operation)
        ))),
    }
}

/// Python `str.isspace` for one character.
fn py_isspace(c: char) -> bool {
    c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c)
}

/// `taskmem.evidence._key`
fn claim_key(value: &Value) -> StoreResult<String> {
    match value {
        Value::String(s)
            if !s.chars().all(py_isspace) && s.chars().count() <= 500 && !s.contains('\0') =>
        {
            Ok(s.clone())
        }
        _ => Err(invalid(
            "Each key must be nonempty text up to 500 characters, without NUL",
        )),
    }
}

/// `taskmem.evidence._claims`
fn claims(value: &Value) -> StoreResult<Vec<(String, Value)>> {
    let items = match value {
        Value::Array(items) if items.len() <= MAX_QUERY_ITEMS => items,
        _ => {
            return Err(invalid(format!(
                "claims must be a list of at most {MAX_QUERY_ITEMS} objects"
            )));
        }
    };
    let mut result = Vec::with_capacity(items.len());
    for claim in items {
        let shape_ok = claim.as_object().is_some_and(|map| {
            map.len() == 2
                && map.contains_key("key")
                && (map.contains_key("equals") || map.contains_key("exists"))
        });
        let map = match claim.as_object() {
            Some(map) if shape_ok => map,
            _ => {
                return Err(invalid(
                    "Each claim must contain exactly key and either equals or exists",
                ));
            }
        };
        let key = claim_key(&map["key"])?;
        if let Some(value) = map.get("equals") {
            match value {
                Value::String(s) if s.chars().count() <= 64_000 && !s.contains('\0') => {
                    let claim = json!({"key": &key, "equals": s});
                    result.push((key, claim));
                }
                _ => {
                    return Err(invalid(
                        "equals must be text up to 64000 characters, without NUL",
                    ));
                }
            }
        } else {
            match &map["exists"] {
                Value::Bool(b) => {
                    let claim = json!({"key": &key, "exists": b});
                    result.push((key, claim));
                }
                _ => return Err(invalid("exists must be a boolean")),
            }
        }
    }
    Ok(result)
}

fn plan(raw_claims: &Value, raw_costs: &Value, raw_probabilities: &Value) -> StoreResult<Value> {
    let claims = claims(raw_claims)?;
    if claims
        .iter()
        .map(|(key, _)| key.as_str())
        .collect::<HashSet<_>>()
        .len()
        != claims.len()
    {
        return Err(invalid("probe ordering requires distinct claim keys"));
    }
    let costs = array(raw_costs, "costs", MAX_QUERY_ITEMS, 0)?;
    let probabilities = array(raw_probabilities, "pass_probabilities", MAX_QUERY_ITEMS, 0)?;
    if costs.len() != claims.len() || probabilities.len() != claims.len() {
        return Err(invalid(
            "claims, costs, and pass_probabilities must have equal lengths",
        ));
    }
    let costs = costs
        .iter()
        .map(|value| rational(value, "cost"))
        .collect::<StoreResult<Vec<Q>>>()?;
    let probabilities = probabilities
        .iter()
        .map(|value| rational(value, "pass probability"))
        .collect::<StoreResult<Vec<Q>>>()?;
    let zero = Q::from_integer(0.into());
    let one = Q::from_integer(1.into());
    if costs.iter().any(|cost| cost <= &zero) {
        return Err(invalid("costs must be positive"));
    }
    if probabilities.iter().any(|p| p < &zero || p >= &one) {
        return Err(invalid("pass probabilities must satisfy 0 <= p < 1"));
    }
    let keys: Vec<Q> = costs
        .iter()
        .zip(&probabilities)
        .map(|(cost, p)| cost / (&one - p))
        .collect();
    let mut order: Vec<usize> = (0..claims.len()).collect();
    order.sort_by(|&a, &b| keys[a].cmp(&keys[b]));
    let mut work = zero;
    let mut reach = one;
    for &i in &order {
        work += &reach * &costs[i];
        reach *= &probabilities[i];
    }
    let mut out = Map::new();
    out.insert(
        "order".into(),
        Value::Array(order.iter().map(|&i| uj(i as u64)).collect()),
    );
    out.insert(
        "claims".into(),
        Value::Array(order.iter().map(|&i| claims[i].1.clone()).collect()),
    );
    out.insert("expected_work".into(), qj(&work));
    Ok(Value::Object(out))
}
