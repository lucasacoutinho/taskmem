//! Finite catalogue optimization and conditional exponential rate allocation
//! (port of `taskmem/planning.py`).

use std::cmp::{Ordering, Reverse};
use std::collections::{BinaryHeap, HashMap, HashSet};

use num_bigint::BigInt;
use num_traits::{One, Zero};
use serde_json::{Map, Value, json};

use super::num::{self, Q, fj, invalid, qj};
use crate::domain::StoreResult;

const MAX_VIEWS: usize = 10;
const MAX_QUERIES: usize = 16;
const MAX_PLANS: usize = 32;
const MAX_ENUMERATED_CHOICES: u128 = 200_000;

pub(crate) fn run(operation: &str, args: &Value) -> StoreResult<Value> {
    let args = object(args, "args")?;
    match operation {
        "joint_plans" => joint(args),
        "rate_allocation" => allocation(args),
        _ => Err(invalid("op must be joint_plans or rate_allocation")),
    }
}

const NULL: Value = Value::Null;

/// `obj.get(key)`: an absent key reads as `None`.
fn get<'a>(obj: &'a Map<String, Value>, key: &str) -> &'a Value {
    obj.get(key).unwrap_or(&NULL)
}

fn object<'a>(value: &'a Value, name: &str) -> StoreResult<&'a Map<String, Value>> {
    value
        .as_object()
        .ok_or_else(|| invalid(format!("{name} must be an object")))
}

fn name<'a>(value: &'a Value, label: &str) -> StoreResult<&'a str> {
    match value {
        Value::String(s) if !s.is_empty() && s.chars().count() <= 128 => Ok(s),
        _ => Err(invalid(format!(
            "{label} must be a nonempty string of at most 128 characters"
        ))),
    }
}

fn boolean(value: &Value, label: &str) -> StoreResult<bool> {
    value
        .as_bool()
        .ok_or_else(|| invalid(format!("{label} must be a boolean")))
}

fn unique(items: &[&str], label: &str) -> StoreResult<()> {
    if items.iter().collect::<HashSet<_>>().len() != items.len() {
        return Err(invalid(format!("{label} must be unique")));
    }
    Ok(())
}

struct Plan<'a> {
    id: &'a str,
    mask: u32,
    loss: Q,
    read: Q,
    context_ok: bool,
}

fn hull<'p, 'a>(plans: &[&'p Plan<'a>]) -> Vec<&'p Plan<'a>> {
    // Sort by read, retain the best loss for equal read, then discard dominated
    // points and build the lower convex hull. IDs resolve exact ties stably.
    let mut ordered: Vec<&Plan> = plans.to_vec();
    ordered.sort_by(|a, b| {
        a.read
            .cmp(&b.read)
            .then_with(|| a.loss.cmp(&b.loss))
            .then_with(|| a.id.cmp(b.id))
    });
    let mut points: Vec<&Plan> = Vec::new();
    for p in ordered {
        if let Some(last) = points.last()
            && (p.read == last.read || p.loss >= last.loss)
        {
            continue;
        }
        while points.len() >= 2 {
            let (a, b) = (points[points.len() - 2], points[points.len() - 1]);
            if (&b.loss - &a.loss) * (&p.read - &b.read) < (&p.loss - &b.loss) * (&b.read - &a.read)
            {
                break;
            }
            points.pop();
        }
        points.push(p);
    }
    points
}

type Mix<'a> = Vec<(&'a str, Q)>;

fn mixed<'a>(
    available: &[Vec<&Plan<'a>>],
    masses: &[Q],
    read_cap: &Q,
) -> StoreResult<Option<(Q, Q, Vec<Mix<'a>>)>> {
    let hulls: Vec<Vec<&Plan>> = available.iter().map(|plans| hull(plans)).collect();
    let mut positions = vec![0usize; hulls.len()];
    let mut mixes: Vec<Mix> = hulls.iter().map(|h| vec![(h[0].id, Q::one())]).collect();
    let mut read = masses
        .iter()
        .zip(&hulls)
        .fold(Q::zero(), |acc, (m, h)| acc + m * &h[0].read);
    let mut loss = masses
        .iter()
        .zip(&hulls)
        .fold(Q::zero(), |acc, (m, h)| acc + m * &h[0].loss);
    if &read > read_cap {
        return Ok(None);
    }
    let mut segments: Vec<(Q, usize, usize)> = Vec::new();
    for (j, (mass, hull)) in masses.iter().zip(&hulls).enumerate() {
        if !mass.is_zero() {
            for (k, pair) in hull.windows(2).enumerate() {
                let slope = (&pair[0].loss - &pair[1].loss) / (&pair[1].read - &pair[0].read);
                segments.push((-slope, j, k));
            }
        }
    }
    segments.sort();
    for (_, j, k) in segments {
        // Slopes within a convex hull are decreasing; ties preserve order.
        if positions[j] != k {
            return Err(invalid("internal error: hull segments out of order"));
        }
        let (a, b) = (hulls[j][k], hulls[j][k + 1]);
        let width = &masses[j] * (&b.read - &a.read);
        let ratio = (read_cap - &read) / &width;
        let fraction = if ratio < Q::one() { ratio } else { Q::one() };
        if fraction.is_zero() {
            break;
        }
        mixes[j] = vec![(a.id, Q::one() - &fraction), (b.id, fraction.clone())];
        read += &fraction * &width;
        loss += &fraction * &masses[j] * (&b.loss - &a.loss);
        if fraction < Q::one() {
            break;
        }
        positions[j] += 1;
    }
    let mixes = mixes
        .into_iter()
        .map(|mix| mix.into_iter().filter(|(_, v)| !v.is_zero()).collect())
        .collect();
    Ok(Some((loss, read, mixes)))
}

fn joint(args: &Map<String, Value>) -> StoreResult<Value> {
    let views = num::array(get(args, "views"), "views", MAX_VIEWS, 0)?;
    let queries = num::array(get(args, "queries"), "queries", MAX_QUERIES, 1)?;
    let budgets = object(get(args, "budgets"), "budgets")?;
    let cap = |key: &str| num::nonnegative(get(budgets, key), key);
    let (cap_storage, cap_construction, cap_read, cap_context) = (
        cap("storage")?,
        cap("construction")?,
        cap("read")?,
        cap("context")?,
    );
    let deterministic = boolean(
        args.get("deterministic").unwrap_or(&Value::Bool(false)),
        "deterministic",
    )?;
    let mut view_ids: Vec<&str> = Vec::new();
    let mut storage: Vec<Q> = Vec::new();
    let mut construction: Vec<Q> = Vec::new();
    for view in views {
        let view = object(view, "view")?;
        view_ids.push(name(get(view, "id"), "view id")?);
        storage.push(num::nonnegative(get(view, "storage"), "view storage")?);
        construction.push(num::nonnegative(
            get(view, "construction"),
            "view construction",
        )?);
    }
    unique(&view_ids, "view ids")?;
    let index: HashMap<&str, usize> = view_ids.iter().enumerate().map(|(i, n)| (*n, i)).collect();
    let mut parsed: Vec<Vec<Plan>> = Vec::new();
    let mut masses: Vec<Q> = Vec::new();
    let mut query_ids: Vec<&str> = Vec::new();
    for query in queries {
        let query = object(query, "query")?;
        query_ids.push(name(get(query, "id"), "query id")?);
        masses.push(num::nonnegative(get(query, "mass"), "query mass")?);
        let mut plans: Vec<Plan> = Vec::new();
        for plan in num::array(get(query, "plans"), "plans", MAX_PLANS, 1)? {
            let plan = object(plan, "plan")?;
            let required = num::array(get(plan, "views"), "plan views", MAX_VIEWS, 0)?;
            let mut required_ids: Vec<&str> = Vec::new();
            for v in required {
                match v.as_str() {
                    Some(s) if index.contains_key(s) => required_ids.push(s),
                    _ => return Err(invalid("plan references an unknown view")),
                }
            }
            unique(&required_ids, "plan views")?;
            let branches = num::array(get(plan, "branches"), "branches", 32, 1)?
                .iter()
                .map(|c| num::nonnegative(c, "branch context"))
                .collect::<StoreResult<Vec<Q>>>()?;
            let id = name(get(plan, "id"), "plan id")?;
            let mask = required_ids.iter().map(|v| 1u32 << index[v]).sum();
            let loss = num::nonnegative(get(plan, "loss"), "plan loss")?;
            let read = num::nonnegative(get(plan, "read"), "plan read")?;
            let context_ok = branches.iter().all(|c| c <= &cap_context);
            plans.push(Plan {
                id,
                mask,
                loss,
                read,
                context_ok,
            });
        }
        let plan_ids: Vec<&str> = plans.iter().map(|p| p.id).collect();
        unique(&plan_ids, "plan ids within each query")?;
        parsed.push(plans);
    }
    unique(&query_ids, "query ids")?;
    if masses.iter().fold(Q::zero(), |acc, m| acc + m) != Q::one() {
        return Err(invalid("query masses must sum to 1"));
    }

    type Key = (Q, Q, Q, Q, u32);
    let mut best: Option<(Key, Value)> = None;
    let mut choices: u128 = 0;
    for mask in 0u32..(1u32 << views.len()) {
        let pick = |values: &[Q]| {
            values
                .iter()
                .enumerate()
                .filter(|(i, _)| mask & (1 << i) != 0)
                .fold(Q::zero(), |acc, (_, x)| acc + x)
        };
        let (spent, work) = (pick(&storage), pick(&construction));
        if spent > cap_storage || work > cap_construction {
            continue;
        }
        let available: Vec<Vec<&Plan>> = parsed
            .iter()
            .map(|plans| {
                plans
                    .iter()
                    .filter(|p| p.context_ok && p.mask & mask == p.mask)
                    .collect()
            })
            .collect();
        if available.iter().any(|plans| plans.is_empty()) {
            continue;
        }
        let candidate = if deterministic {
            let count = available
                .iter()
                .fold(1u128, |acc, plans| acc.saturating_mul(plans.len() as u128));
            choices = choices.saturating_add(count);
            if choices > MAX_ENUMERATED_CHOICES {
                return Err(invalid(
                    "deterministic plan enumeration exceeds 200000 choices",
                ));
            }
            deterministic_best(&available, &masses, &cap_read)
        } else {
            mixed(&available, &masses, &cap_read)?
        };
        let Some((loss, read, mixes)) = candidate else {
            continue;
        };
        let key: Key = (loss, read, spent, work, mask);
        if best.as_ref().is_none_or(|(b, _)| key < *b) {
            let chosen: Vec<Value> = view_ids
                .iter()
                .enumerate()
                .filter(|(i, _)| mask & (1 << i) != 0)
                .map(|(_, v)| json!(v))
                .collect();
            let queries: Vec<Value> = query_ids
                .iter()
                .zip(&mixes)
                .map(|(q, mix)| {
                    let plans: Vec<Value> = mix
                        .iter()
                        .map(|(p, prob)| json!({"id": p, "probability": qj(prob)}))
                        .collect();
                    json!({"id": q, "plans": plans})
                })
                .collect();
            let value = json!({
                "feasible": true, "views": chosen, "storage": qj(&key.2), "construction": qj(&key.3),
                "expected_read": qj(&key.1), "expected_loss": qj(&key.0), "queries": queries,
            });
            best = Some((key, value));
        }
    }
    Ok(match best {
        Some((_, value)) => value,
        None => json!({"feasible": false}),
    })
}

/// Lexicographic minimum of (loss, read, plan ids) over the product of the
/// available plans, among selections within the read cap.
fn deterministic_best<'a>(
    available: &[Vec<&Plan<'a>>],
    masses: &[Q],
    read_cap: &Q,
) -> Option<(Q, Q, Vec<Mix<'a>>)> {
    let mut best: Option<(Q, Q, Vec<&str>)> = None;
    let mut cursor = vec![0usize; available.len()];
    loop {
        let selection: Vec<&Plan> = cursor
            .iter()
            .zip(available)
            .map(|(&c, plans)| plans[c])
            .collect();
        let read = masses
            .iter()
            .zip(&selection)
            .fold(Q::zero(), |acc, (m, p)| acc + m * &p.read);
        if &read <= read_cap {
            let loss = masses
                .iter()
                .zip(&selection)
                .fold(Q::zero(), |acc, (m, p)| acc + m * &p.loss);
            let ids: Vec<&str> = selection.iter().map(|p| p.id).collect();
            let better = match &best {
                None => true,
                Some((bl, br, bi)) => (&loss, &read, &ids).cmp(&(bl, br, bi)) == Ordering::Less,
            };
            if better {
                best = Some((loss, read, ids));
            }
        }
        // Advance like itertools.product: the last position varies fastest.
        let mut position = available.len();
        loop {
            if position == 0 {
                return best.map(|(loss, read, ids)| {
                    (
                        loss,
                        read,
                        ids.into_iter().map(|id| vec![(id, Q::one())]).collect(),
                    )
                });
            }
            position -= 1;
            cursor[position] += 1;
            if cursor[position] < available[position].len() {
                break;
            }
            cursor[position] = 0;
        }
    }
}

fn allocation(args: &Map<String, Value>) -> StoreResult<Value> {
    let components = num::array(get(args, "components"), "components", 128, 1)?;
    let mut coefficients: Vec<Q> = Vec::new();
    for component in components {
        let component = object(component, "component")?;
        let weight = num::nonnegative(get(component, "weight"), "weight")?;
        let amplitude = num::nonnegative(get(component, "amplitude"), "amplitude")?;
        coefficients.push(weight * amplitude);
    }
    let integral = boolean(
        args.get("integer").unwrap_or(&Value::Bool(false)),
        "integer",
    )?;
    if integral {
        let budget = num::integer(get(args, "budget"), "budget", 0, 4096)?;
        let mut rates = vec![0u32; coefficients.len()];
        // Every heap entry is distinct, so pops follow Python's heapq exactly.
        let mut heap: BinaryHeap<Reverse<(Q, usize)>> = coefficients
            .iter()
            .enumerate()
            .filter(|(_, c)| !c.is_zero())
            .map(|(i, c)| Reverse((-c, i)))
            .collect();
        if !heap.is_empty() {
            for _ in 0..budget {
                let Some(Reverse((neg_gain, i))) = heap.pop() else {
                    break;
                };
                rates[i] += 1;
                heap.push(Reverse((neg_gain / num::q_int(2), i)));
            }
        }
        let loss = coefficients
            .iter()
            .zip(&rates)
            .fold(Q::zero(), |acc, (c, &r)| {
                acc + c / Q::from_integer(BigInt::one() << r)
            });
        return Ok(json!({"rates": rates, "error_bound": qj(&loss), "integer": true}));
    }
    let budget = num::nonnegative(get(args, "budget"), "budget")?;
    if budget > num::q_int(100_000) {
        return Err(invalid("continuous budget exceeds 100000"));
    }
    // Bounded float conversion is explicit: this mode is numerical, not rational.
    let big = num_traits::pow(BigInt::from(10), 200);
    let (low, high) = (Q::new(BigInt::one(), big.clone()), Q::from_integer(big));
    let mut logs: Vec<Option<f64>> = Vec::new();
    for c in &coefficients {
        if c.is_zero() {
            logs.push(None);
        } else if c < &low || c > &high {
            return Err(invalid(
                "positive continuous coefficients must be in [1e-200, 1e200]",
            ));
        } else {
            logs.push(Some(num::q_to_f64(c)?.log2()));
        }
    }
    let mut active: Vec<f64> = logs.iter().flatten().copied().collect();
    // sorted(reverse=True) is stable; equal floats are indistinguishable.
    active.sort_by(|a, b| b.partial_cmp(a).unwrap_or(Ordering::Equal));
    if active.is_empty() {
        let zeros: Vec<Value> = coefficients
            .iter()
            .map(|_| fj(0.0))
            .collect::<StoreResult<_>>()?;
        return Ok(json!({"rates": zeros, "error_bound": fj(0.0)?, "integer": false}));
    }
    let b = num::q_to_f64(&budget)?;
    let mut total = 0.0f64;
    let mut level = active[0];
    for (i, &x) in active.iter().enumerate() {
        total += x;
        level = (total - b) / ((i + 1) as f64);
        if i + 1 == active.len() || level >= active[i + 1] {
            break;
        }
    }
    let rates: Vec<f64> = logs
        .iter()
        .map(|x| match x {
            Some(x) => {
                let y = x - level;
                if y > 0.0 { y } else { 0.0 }
            }
            None => 0.0,
        })
        .collect();
    let two = std::hint::black_box(2.0f64);
    let error = num::py_sum(
        logs.iter()
            .zip(&rates)
            .filter_map(|(x, r)| x.map(|x| two.powf(x - r))),
    );
    let rates_json: Vec<Value> = rates.iter().map(|&r| fj(r)).collect::<StoreResult<_>>()?;
    Ok(json!({"rates": rates_json, "error_bound": fj(error)?, "integer": false}))
}
