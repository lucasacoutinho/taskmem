//! Finite demand-risk and prototype calculations (port of `taskmem/risk.py`,
//! with `anytime_select` from `taskmem/anytime_demand.py`).
//!
//! Rational outputs are exact; fields ending in `_approx` are binary64 values
//! computed in the same order as the Python oracle.

use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use serde_json::{Map, Value, json};

use super::num::{self, Q, fj, invalid, qj, uj};
use crate::domain::{StoreError, StoreResult};

type Args = Map<String, Value>;

/// Marker for a Python `KeyError` raised while reading a risk argument. The
/// two Python entry points render it differently (see `run`).
const KEY_ERROR: &str = "\u{0}risk-key-error:";

const RANGE: &str = "value exceeds the supported approximation range";
const BOUND_RANGE: &str = "bound exceeds the supported approximation range";

const QUANTIZE_SCOPE: &str =
    "finite supplied representative pool; task-loss pseudometric; binary64 root";
const SELECT_ASSUMPTIONS: &str = "fixed finite candidates and losses in [0,1], independent demands, deterministic \
                                  weights, declared drift; one decision time; binary64 approximation";
const ALLOCATION_SCOPE: &str = "exact finite independent-stream surrogate, local event ages; controller bits supplied by caller";
const AGGREGATE_ASSUMPTIONS: &str = "independent observations, deterministic normalized weights, declared mean \
                                     drift and variance bounds; binary64 root";
const ANYTIME_ASSUMPTIONS: &str = "fixed finite candidate losses in [0,1]; deterministic weights chosen in advance; \
                                   conditional risk drift at most the supplied rate; all-time probability bound \
                                   with delta/(t*(t+1)) allocation";
const ANYTIME_ARITHMETIC: &str = "exact rational upper bounds; logarithm bounded by range reduction and \
                                  ln(2)<7/10; square roots rounded upward to multiples of 2^-40";

pub(crate) fn run(operation: &str, args: &Value) -> StoreResult<Value> {
    let args = args
        .as_object()
        .ok_or_else(|| invalid("args must be an object"))?;
    if operation == "anytime_select" {
        return anytime_select(args).map_err(|e| {
            key_error(e, |key| {
                format!("anytime_select needs field {}", num::py_repr_str(key))
            })
        });
    }
    let result = match operation {
        "quantize" => quantize(args),
        "select" => select(args, args.contains_key("delta")).map(|s| Value::Object(s.result)),
        "allocation" => allocation(args),
        "moments" => moments(args),
        "drifting_aggregate" => drifting_aggregate(args),
        _ => return Err(invalid("unknown operation")),
    };
    result.map_err(|e| key_error(e, |key| format!("missing required argument: {key}")))
}

fn key_error(mut error: StoreError, render: impl Fn(&str) -> String) -> StoreError {
    if let Some(key) = error.message.strip_prefix(KEY_ERROR) {
        error.message = render(key);
    }
    error
}

/// `obj[key]`; a missing key is a Python `KeyError`.
fn need<'a>(obj: &'a Args, key: &str) -> StoreResult<&'a Value> {
    obj.get(key)
        .ok_or_else(|| invalid(format!("{KEY_ERROR}{key}")))
}

/// `obj.get(key, 0)` (a present `null` stays `null`).
fn get_or_zero(obj: &Args, key: &str) -> Value {
    obj.get(key).cloned().unwrap_or_else(|| json!(0))
}

// ---------------------------------------------------------------------------
// Checked inputs (risk.py's size-limited wrappers over theory_numbers).

fn rational(value: &Value, name: &str) -> StoreResult<Q> {
    let result = num::rational(value, name)?;
    let limit = BigInt::from(1_000_000_000);
    if result.numer().abs() > limit || result.denom() > &limit {
        return Err(invalid(format!(
            "{name} exceeds the supported rational size"
        )));
    }
    Ok(result)
}

fn nonnegative(value: &Value, name: &str) -> StoreResult<Q> {
    let result = rational(value, name)?;
    if result.is_negative() {
        return Err(invalid(format!("{name} must be nonnegative")));
    }
    Ok(result)
}

fn vector(value: &Value, name: &str, maximum: usize) -> StoreResult<Vec<Q>> {
    num::array(value, name, maximum, 1)?
        .iter()
        .map(|x| rational(x, name))
        .collect()
}

fn matrix(value: &Value, name: &str, maximum: usize) -> StoreResult<Vec<Vec<Q>>> {
    let rows = num::array(value, name, maximum, 1)?
        .iter()
        .map(|row| vector(row, name, maximum))
        .collect::<StoreResult<Vec<_>>>()?;
    if rows.iter().any(|row| row.len() != rows[0].len()) {
        return Err(invalid(format!("{name} must be rectangular")));
    }
    Ok(rows)
}

fn sum<'a>(values: impl IntoIterator<Item = &'a Q>) -> Q {
    values.into_iter().fold(Q::zero(), |acc, x| acc + x)
}

fn weights(value: &Value, count: usize, name: &str) -> StoreResult<Vec<Q>> {
    let w = vector(value, name, 256)?;
    if w.len() != count || w.iter().any(|x| x.is_negative()) || sum(&w) != Q::one() {
        return Err(invalid(format!(
            "{name} must be nonnegative, normalized, and match the population"
        )));
    }
    Ok(w)
}

fn losses(value: &Value, name: &str) -> StoreResult<Vec<Vec<Q>>> {
    let rows = matrix(value, name, 128)?;
    if rows
        .iter()
        .flatten()
        .any(|x| x.is_negative() || x > &Q::one())
    {
        return Err(invalid(format!("{name} must be in [0, 1]")));
    }
    Ok(rows)
}

fn risks(losses: &[Vec<Q>], weights: &[Q]) -> Vec<Q> {
    losses
        .iter()
        .map(|row| {
            weights
                .iter()
                .zip(row)
                .fold(Q::zero(), |acc, (w, x)| acc + w * x)
        })
        .collect()
}

/// First index of a minimum (`min(range(n), key=...)`).
fn argmin(values: &[Q]) -> usize {
    let mut best = 0;
    for (i, v) in values.iter().enumerate() {
        if v < &values[best] {
            best = i;
        }
    }
    best
}

fn to_float(value: &Q, message: &str) -> StoreResult<f64> {
    num::q_to_f64(value).map_err(|_| invalid(message))
}

/// `math.sqrt(float(value))`, rejecting out-of-range values.
fn root(value: &Q) -> StoreResult<f64> {
    let x = to_float(value, RANGE)?;
    if x < 0.0 {
        return Err(invalid(RANGE));
    }
    let result = x.sqrt();
    if !result.is_finite() {
        return Err(invalid(RANGE));
    }
    Ok(result)
}

/// Least multiple of 2^-40 whose square is at least this nonnegative rational.
pub(crate) fn root_upper(value: &Q) -> StoreResult<Q> {
    let scale = BigInt::one() << 40u32;
    let numerator = value.numer() * &scale * &scale;
    let quotient = num::floordiv(&numerator, value.denom());
    if quotient.is_negative() {
        return Err(invalid("isqrt() argument must be nonnegative"));
    }
    let floor = num::isqrt(&quotient);
    let bump = u8::from(&floor * &floor * value.denom() < numerator);
    Ok(Q::new(floor + bump, scale))
}

/// Rational upper bound for ln(x) on x >= 1 by range reduction.
pub(crate) fn log_upper(value: &Q) -> StoreResult<Q> {
    let shift = |exponent: i64| -> StoreResult<Q> {
        if exponent < 0 {
            return Err(invalid("negative shift count"));
        }
        Ok(Q::from_integer(BigInt::one() << (exponent as u64)))
    };
    let mut exponent =
        num::bit_length(value.numer()) as i64 - num::bit_length(value.denom()) as i64;
    if &shift(exponent)? > value {
        exponent -= 1;
    }
    let remainder = value / shift(exponent)?;
    // ln(2) < 7/10 by the first four terms of exp(7/10); ln(r) <= r-1 for r >= 1.
    Ok(num::q_int(exponent) * num::q(7, 10) + remainder - Q::one())
}

fn task_distances(obs: &[Vec<Q>], reps: &[Vec<Q>]) -> StoreResult<Vec<Vec<Q>>> {
    if obs.len() != reps.len() {
        return Err(invalid(
            "observation and representative losses must have the same candidates",
        ));
    }
    Ok((0..obs[0].len())
        .map(|i| {
            (0..reps[0].len())
                .map(|j| {
                    obs.iter()
                        .zip(reps)
                        .map(|(o, r)| (&o[i] - &r[j]).abs())
                        .max()
                        .unwrap_or_else(Q::zero)
                })
                .collect()
        })
        .collect())
}

fn qlist(values: &[Q]) -> Value {
    Value::Array(values.iter().map(qj).collect())
}

fn qmatrix(rows: &[Vec<Q>]) -> Value {
    Value::Array(rows.iter().map(|row| qlist(row)).collect())
}

// ---------------------------------------------------------------------------
// Operations.

/// Advance `c` to the next k-combination of `0..n` in lexicographic order.
fn next_combination(c: &mut [usize], n: usize) -> bool {
    let k = c.len();
    for i in (0..k).rev() {
        if c[i] != i + n - k {
            c[i] += 1;
            for j in i + 1..k {
                c[j] = c[j - 1] + 1;
            }
            return true;
        }
    }
    false
}

fn quantize(args: &Args) -> StoreResult<Value> {
    let obs = losses(need(args, "losses")?, "losses")?;
    let reps = losses(
        need(args, "representative_losses")?,
        "representative_losses",
    )?;
    let w = weights(need(args, "weights")?, obs[0].len(), "weights")?;
    let d = task_distances(&obs, &reps)?;
    let m = reps[0].len();
    let k = num::integer(need(args, "k")?, "k", 1, m as i64)? as usize;
    let work = num::comb(m as u64, k as u64) * BigInt::from(w.len() * k * obs.len());
    if work > BigInt::from(2_000_000) {
        return Err(invalid("quantization search exceeds the work limit"));
    }
    // Each term w[i] * d[i][j]**2; exact sums do not depend on grouping.
    let terms: Vec<Vec<Q>> = d
        .iter()
        .zip(&w)
        .map(|(row, wi)| row.iter().map(|x| wi * x * x).collect())
        .collect();
    let mut choices: Vec<usize> = (0..k).collect();
    let mut best: Option<(Q, Vec<usize>, Vec<usize>)> = None;
    loop {
        let assignment: Vec<usize> = d
            .iter()
            .map(|row| {
                let mut pick = choices[0];
                for &j in &choices[1..] {
                    if row[j] < row[pick] {
                        pick = j;
                    }
                }
                pick
            })
            .collect();
        let distortion = assignment
            .iter()
            .enumerate()
            .fold(Q::zero(), |acc, (i, &j)| acc + &terms[i][j]);
        // Combinations ascend, so an equal distortion never improves the tuple.
        if best.as_ref().is_none_or(|(b, _, _)| distortion < *b) {
            best = Some((distortion, choices.clone(), assignment));
        }
        if !next_combination(&mut choices, m) {
            break;
        }
    }
    let Some((distortion, choices, assignment)) = best else {
        return Err(invalid("quantization search found no candidate"));
    };
    let masses: Vec<Q> = choices
        .iter()
        .map(|&c| {
            sum(assignment
                .iter()
                .zip(&w)
                .filter(|(j, _)| **j == c)
                .map(|(_, wi)| wi))
        })
        .collect();
    let upper = root_upper(&distortion)?;
    let approx = root(&distortion)?;
    Ok(json!({
        "representatives": choices, "assignments": assignment, "masses": qlist(&masses),
        "distortion": qj(&distortion), "task_distances": qmatrix(&d),
        "risk_error_bound_upper": qj(&upper), "risk_error_bound_approx": fj(approx)?,
        "scope": QUANTIZE_SCOPE,
    }))
}

struct Selected {
    result: Map<String, Value>,
    raw: Vec<Q>,
    choice: usize,
    /// Number of observations (columns of `losses`).
    observations: usize,
    risk_error_bound_upper: Q,
    precision: Q,
}

fn select(args: &Args, with_delta: bool) -> StoreResult<Selected> {
    let losses_value = need(args, "losses")?;
    let obs = losses(losses_value, "losses")?;
    let w = weights(need(args, "weights")?, obs[0].len(), "weights")?;
    let raw = risks(&obs, &w);
    let reps = losses(
        args.get("representative_losses").unwrap_or(losses_value),
        "representative_losses",
    )?;
    let distances = task_distances(&obs, &reps)?;
    let m = reps[0].len();
    let default: Vec<Value> = (0..w.len()).map(|i| json!(i)).collect();
    let assignment = match args.get("assignments") {
        None => &default,
        Some(Value::Array(items)) if items.len() == w.len() => items,
        Some(_) => return Err(invalid("assignments must match observations")),
    };
    let a = assignment
        .iter()
        .map(|x| num::integer(x, "assignment", 0, m as i64 - 1).map(|v| v as usize))
        .collect::<StoreResult<Vec<usize>>>()?;
    let masses: Vec<Q> = (0..m)
        .map(|j| {
            sum(a
                .iter()
                .zip(&w)
                .filter(|(ai, _)| **ai == j)
                .map(|(_, wi)| wi))
        })
        .collect();
    let scores = risks(&reps, &masses);
    let distortion = a
        .iter()
        .zip(&w)
        .enumerate()
        .fold(Q::zero(), |acc, (i, (&ai, wi))| {
            acc + wi * &distances[i][ai] * &distances[i][ai]
        });
    let encoded = match args.get("encoded_masses") {
        Some(value) => weights(value, masses.len(), "encoded_masses")?,
        None => masses.clone(),
    };
    let encoded_rows = match args.get("encoded_losses") {
        Some(value) => losses(value, "encoded_losses")?,
        None => reps.clone(),
    };
    if encoded_rows.len() != reps.len() || encoded_rows[0].len() != masses.len() {
        return Err(invalid(
            "encoded losses must match the candidate and representative dimensions",
        ));
    }
    let displacement = reps
        .iter()
        .zip(&encoded_rows)
        .flat_map(|(row, encoded_row)| row.iter().zip(encoded_row).map(|(x, y)| (x - y).abs()))
        .max()
        .unwrap_or_else(Q::zero);
    let location_error = match args.get("location_error") {
        Some(value) => nonnegative(value, "location_error")?,
        None => displacement.clone(),
    };
    if location_error < displacement {
        return Err(invalid(
            "location_error understates the supplied representative loss changes",
        ));
    }
    let shift = masses
        .iter()
        .zip(&encoded)
        .fold(Q::zero(), |acc, (x, y)| acc + (x - y).abs());
    let precision = &location_error + shift / num::q_int(2);
    let encoded_scores = risks(&encoded_rows, &encoded);
    let choice = argmin(&encoded_scores);
    let upper = root_upper(&distortion)?;
    let approx = root(&distortion)?;
    let mut result = Map::new();
    result.insert("choice".into(), uj(choice));
    result.insert("empirical_risks".into(), qlist(&raw));
    result.insert("representative_risks".into(), qlist(&scores));
    result.insert("encoded_risks".into(), qlist(&encoded_scores));
    result.insert("masses".into(), qlist(&masses));
    result.insert("distortion".into(), qj(&distortion));
    result.insert("risk_error_bound_upper".into(), qj(&upper));
    result.insert("risk_error_bound_approx".into(), fj(approx)?);
    result.insert("precision_error_bound".into(), qj(&precision));
    if let Some(value) = args.get("distribution_set") {
        let distributions = num::array(value, "distribution_set", 128, 1)?;
        let by_distribution = distributions
            .iter()
            .map(|p| Ok(risks(&obs, &weights(p, w.len(), "distribution")?)))
            .collect::<StoreResult<Vec<Vec<Q>>>>()?;
        let robust: Vec<Q> = (0..obs.len())
            .map(|i| {
                by_distribution
                    .iter()
                    .map(|row| &row[i])
                    .max()
                    .cloned()
                    .unwrap_or_else(Q::zero)
            })
            .collect();
        result.insert("robust_choice".into(), uj(argmin(&robust)));
        result.insert("robust_risks".into(), qlist(&robust));
    }
    if with_delta {
        let delta = rational(need(args, "delta")?, "delta")?;
        if !(delta.is_positive() && delta < Q::one()) {
            return Err(invalid("delta must lie in (0, 1)"));
        }
        let ages = vector(need(args, "observation_ages")?, "observation_ages", 256)?;
        if ages.len() != w.len() || ages.iter().any(|x| x.is_negative() || !x.denom().is_one()) {
            return Err(invalid(
                "observation_ages must be nonnegative integer current-time ages",
            ));
        }
        let v = nonnegative(need(args, "drift")?, "drift")?;
        let xi = nonnegative(
            &get_or_zero(args, "optimization_error"),
            "optimization_error",
        )?;
        let squares = w.iter().fold(Q::zero(), |acc, x| acc + x * x);
        let current_age = w
            .iter()
            .zip(&ages)
            .fold(Q::zero(), |acc, (x, y)| acc + x * y);
        let next_age = &current_age + Q::one();
        let count = obs.len();
        let float = |value: &Q| to_float(value, BOUND_RANGE);
        let delta_f = float(&delta)?;
        let confidence = ((2 * count) as f64 / delta_f).ln() * float(&squares)? / 2.0;
        let confidence = confidence.sqrt();
        let drift_term = float(&(&v * &next_age + &precision))?;
        let distortion_root = root(&distortion).map_err(|_| invalid(BOUND_RANGE))?;
        let bound = 2.0 * (drift_term + confidence + distortion_root) + float(&xi)?;
        if !bound.is_finite() {
            return Err(invalid(BOUND_RANGE));
        }
        let radius = root_upper(
            &(log_upper(&(num::q_int(2 * count as i64) / &delta))? * &squares / num::q_int(2)),
        )?;
        let upper = num::q_int(2)
            * (&v * &next_age + &precision + &radius + root_upper(&distortion)?)
            + &xi;
        result.insert("confidence_radius_upper".into(), qj(&radius));
        result.insert("excess_risk_bound_upper".into(), qj(&upper));
        result.insert("n_eff".into(), qj(&(Q::one() / &squares)));
        result.insert("current_mean_age".into(), qj(&current_age));
        result.insert("next_mean_age".into(), qj(&next_age));
        result.insert("confidence_radius_approx".into(), fj(confidence)?);
        result.insert("precision_error_bound".into(), qj(&precision));
        result.insert("excess_risk_bound_approx".into(), fj(bound)?);
        result.insert("assumptions".into(), json!(SELECT_ASSUMPTIONS));
    }
    Ok(Selected {
        result,
        raw,
        choice,
        observations: obs[0].len(),
        risk_error_bound_upper: upper,
        precision,
    })
}

fn allocation(args: &Args) -> StoreResult<Value> {
    let streams = num::array(need(args, "streams")?, "streams", 12, 1)?;
    let data = num::integer(need(args, "total_bits")?, "total_bits", 0, 128)?;
    let controller = num::integer(
        &get_or_zero(args, "controller_bits"),
        "controller_bits",
        0,
        128,
    )?;
    let demand = num::integer(&get_or_zero(args, "demand_bits"), "demand_bits", 0, 128)?;
    let budget = data - controller - demand;
    if budget < 0 {
        return Err(invalid("controller and demand bits exceed total_bits"));
    }
    if budget > 32 {
        return Err(invalid("history-bit search exceeds the work limit"));
    }
    let budget = budget as usize;
    let mut rows: Vec<(Q, Vec<Q>)> = Vec::new();
    for stream in streams {
        let Some(stream) = stream.as_object() else {
            return Err(invalid("each stream must be an object"));
        };
        let rho = rational(need(stream, "rho")?, "rho")?;
        if !(rho.is_positive() && rho < Q::one()) {
            return Err(invalid("rho must lie in (0, 1)"));
        }
        let probs = vector(need(stream, "age_weights")?, "age_weights", 129)?;
        if probs.iter().any(|p| p.is_negative()) {
            return Err(invalid("age_weights must be nonnegative"));
        }
        rows.push((rho, probs));
    }
    if rows.iter().fold(Q::zero(), |acc, (_, p)| acc + sum(p)) != Q::one() {
        return Err(invalid("age_weights across streams must sum to one"));
    }
    // Dynamic programming over exact used history bits, lexicographic tie-breaking.
    // Each total keeps the least (value, allocation) pair, which Python's
    // strict-improvement updates also reach whatever the visiting order.
    let mut dp: Vec<Option<(Q, Vec<usize>)>> = vec![None; budget + 1];
    dp[0] = Some((Q::zero(), Vec::new()));
    let four = num::q_int(4);
    for (rho, probs) in &rows {
        let squared = rho * rho;
        let powers: Vec<Q> = (0..=budget)
            .map(|e| num_traits::pow(squared.clone(), e))
            .collect();
        let costs: Vec<Q> = (0..=budget)
            .map(|s| {
                probs.iter().enumerate().fold(Q::zero(), |acc, (j, p)| {
                    acc + p * &powers[s.saturating_sub(j)] / &four
                })
            })
            .collect();
        let mut next: Vec<Option<(Q, Vec<usize>)>> = vec![None; budget + 1];
        for (used, entry) in dp.iter().enumerate() {
            let Some((value, alloc)) = entry else {
                continue;
            };
            for s in 0..=budget - used {
                let candidate_value = value + &costs[s];
                let better = match &next[used + s] {
                    None => true,
                    Some((v, a)) => {
                        candidate_value < *v
                            || (candidate_value == *v && alloc.iter().chain([&s]).lt(a.iter()))
                    }
                };
                if better {
                    let mut candidate_alloc = alloc.clone();
                    candidate_alloc.push(s);
                    next[used + s] = Some((candidate_value, candidate_alloc));
                }
            }
        }
        dp = next;
    }
    let mut best: Option<(usize, &Q, &Vec<usize>)> = None;
    for (used, entry) in dp.iter().enumerate() {
        let Some((loss, alloc)) = entry else { continue };
        let better = match best {
            None => true,
            Some((bu, bl, ba)) => (loss, used, alloc) < (bl, bu, ba),
        };
        if better {
            best = Some((used, loss, alloc));
        }
    }
    let Some((used, loss, alloc)) = best else {
        return Err(invalid("allocation search found no candidate"));
    };
    Ok(json!({
        "allocation": alloc, "surrogate_risk": qj(loss), "history_bits": used,
        "demand_bits": demand, "controller_bits": controller, "total_bits": data,
        "scope": ALLOCATION_SCOPE,
    }))
}

fn moments(args: &Args) -> StoreResult<Value> {
    let points = matrix(need(args, "points")?, "points", 128)?;
    let weights = vector(need(args, "weights")?, "weights", 128)?;
    let labels = need(args, "groups")?;
    let labels = match labels {
        Value::Array(items) if points.len() == weights.len() && items.len() == points.len() => {
            items
        }
        _ => return Err(invalid("points, weights and groups must match")),
    };
    let total = sum(&weights);
    if weights.iter().any(|w| w.is_negative()) || !total.is_positive() {
        return Err(invalid("weights must be nonnegative with positive total"));
    }
    let labels = labels
        .iter()
        .map(|x| num::integer(x, "group", 0, 127))
        .collect::<StoreResult<Vec<i64>>>()?;
    let mut distinct = labels.clone();
    distinct.sort_unstable();
    distinct.dedup();
    let dims = points[0].len();
    struct Group {
        label: i64,
        mass: Q,
        sums: Vec<Q>,
        square_sum: Q,
        center: Vec<Q>,
        residual: Q,
    }
    let mut groups: Vec<Group> = Vec::new();
    for label in distinct {
        let indices: Vec<usize> = (0..labels.len()).filter(|&i| labels[i] == label).collect();
        let mass = sum(indices.iter().map(|&i| &weights[i]));
        if mass.is_zero() {
            return Err(invalid("each group must have positive mass"));
        }
        let sums: Vec<Q> = (0..dims)
            .map(|d| {
                indices
                    .iter()
                    .fold(Q::zero(), |acc, &i| acc + &weights[i] * &points[i][d])
            })
            .collect();
        let square_sum = indices.iter().fold(Q::zero(), |acc, &i| {
            acc + &weights[i] * points[i].iter().fold(Q::zero(), |s, x| s + x * x)
        });
        let center: Vec<Q> = sums.iter().map(|s| s / &mass).collect();
        let residual = &square_sum - sums.iter().fold(Q::zero(), |acc, s| acc + s * s) / &mass;
        groups.push(Group {
            label,
            mass,
            sums,
            square_sum,
            center,
            residual,
        });
    }
    let distortion = sum(groups.iter().map(|g| &g.residual)) / &total;
    let mut merge: Vec<Value> = Vec::new();
    for (i, a) in groups.iter().enumerate() {
        for b in &groups[i + 1..] {
            let spread = a
                .center
                .iter()
                .zip(&b.center)
                .fold(Q::zero(), |acc, (x, y)| acc + (x - y) * (x - y));
            let cost = &a.mass * &b.mass / (&a.mass + &b.mass) * spread;
            merge.push(json!({"groups": [a.label, b.label], "cost": qj(&cost)}));
        }
    }
    let groups_json: Vec<Value> = groups
        .iter()
        .map(|g| {
            json!({
                "group": g.label, "mass": qj(&g.mass), "sum": qlist(&g.sums), "square_sum": qj(&g.square_sum),
                "center": qlist(&g.center), "unnormalized_distortion": qj(&g.residual),
            })
        })
        .collect();
    let mut result = Map::new();
    result.insert("total_weight".into(), qj(&total));
    result.insert("groups".into(), Value::Array(groups_json));
    result.insert("distortion".into(), qj(&distortion));
    result.insert("merge_costs".into(), Value::Array(merge));
    if let Some(value) = args.get("lipschitz") {
        let lip = nonnegative(value, "lipschitz")?;
        let lip_f = to_float(&lip, "integer division result too large for a float")?;
        result.insert(
            "lipschitz_bound_approx".into(),
            fj(lip_f * root(&distortion)?)?,
        );
        result.insert(
            "lipschitz_bound_upper".into(),
            qj(&(&lip * root_upper(&distortion)?)),
        );
    }
    if let Some(value) = args.get("smoothness") {
        let smoothness = nonnegative(value, "smoothness")?;
        result.insert(
            "smooth_bound".into(),
            qj(&(smoothness * &distortion / num::q_int(2))),
        );
    }
    Ok(Value::Object(result))
}

fn drifting_aggregate(args: &Args) -> StoreResult<Value> {
    let ages = vector(need(args, "observation_ages")?, "observation_ages", 256)?;
    if ages.iter().any(|x| x.is_negative() || !x.denom().is_one()) {
        return Err(invalid("observation_ages must be nonnegative integers"));
    }
    let w = weights(need(args, "weights")?, ages.len(), "weights")?;
    let v = nonnegative(need(args, "drift")?, "drift")?;
    let variance = nonnegative(need(args, "variance_bound")?, "variance_bound")?;
    let distortion = nonnegative(
        &get_or_zero(args, "expected_distortion"),
        "expected_distortion",
    )?;
    let lip = nonnegative(&get_or_zero(args, "lipschitz"), "lipschitz")?;
    let age = w
        .iter()
        .zip(&ages)
        .fold(Q::zero(), |acc, (x, y)| acc + x * y);
    let squares = w.iter().fold(Q::zero(), |acc, x| acc + x * x);
    let drift = &v * &age;
    let mse = &drift * &drift + &variance * &squares;
    let upper = &lip * root_upper(&distortion)? + root_upper(&mse)?;
    let lip_f = to_float(&lip, "integer division result too large for a float")?;
    let approx = lip_f * root(&distortion)? + root(&mse)?;
    Ok(json!({
        "current_mean_age": qj(&age), "next_mean_age": qj(&(&age + Q::one())), "weight_squares": qj(&squares),
        "mse_bound": qj(&mse), "prototype_rmse_bound_upper": qj(&upper),
        "prototype_rmse_bound_approx": fj(approx)?, "assumptions": AGGREGATE_ASSUMPTIONS,
    }))
}

/// Simultaneous coverage concerns the uncompressed losses. The choice can be
/// data-dependent, including an encoded minimizer that reverses the raw order.
fn selection_certificate(raw: &[Q], choice: usize, radius: &Q) -> Value {
    let intervals: Vec<_> = raw
        .iter()
        .map(|score| {
            (
                (score - radius).max(Q::zero()),
                (score + radius).min(Q::one()),
            )
        })
        .collect();
    let upper = &intervals[choice].1;
    let excess = intervals
        .iter()
        .enumerate()
        .filter(|(i, _)| *i != choice)
        .map(|(_, (lower, _))| upper - lower)
        .fold(Q::zero(), Q::max);
    json!({
        "raw_radius_upper": qj(radius),
        "intervals": intervals.iter().map(|(lo, hi)| [qj(lo), qj(hi)]).collect::<Vec<_>>(),
        "excess_risk_bound_upper": qj(&excess),
        "vacuous": excess >= Q::one(),
    })
}

/// `anytime_demand.run("anytime_select", args)`.
fn anytime_select(args: &Args) -> StoreResult<Value> {
    let t = num::integer(need(args, "time")?, "time", 1, 100_000)?;
    let spending_scale = args
        .get("spending_scale")
        .map(|s| num::integer(s, "spending_scale", 1, 100_000))
        .transpose()?;
    let delta = rational(need(args, "delta")?, "delta")?;
    if !(delta.is_positive() && delta < Q::one()) {
        return Err(invalid("delta must lie in (0, 1)"));
    }
    let drift = nonnegative(need(args, "drift")?, "drift")?;
    let xi = nonnegative(
        &get_or_zero(args, "optimization_error"),
        "optimization_error",
    )?;
    // The fixed-time selector computes the same encoded empirical scores,
    // compression distortion, and finite-precision error without its old bound.
    let Selected {
        mut result,
        raw,
        choice,
        observations,
        risk_error_bound_upper,
        precision,
    } = select(args, false)?;
    let w = weights(need(args, "weights")?, observations, "weights")?;
    let times: Vec<i64> = if let Some(value) = args.get("observation_times") {
        let times = num::array(value, "observation_times", 256, 1)?
            .iter()
            .map(|x| num::integer(x, "observation time", 1, t))
            .collect::<StoreResult<Vec<i64>>>()?;
        if times.len() != w.len() || times.windows(2).any(|pair| pair[0] >= pair[1]) {
            return Err(invalid(
                "observation_times must match weights and be strictly increasing",
            ));
        }
        times
    } else if w.len() as i64 == t {
        (1..=t).collect()
    } else {
        return Err(invalid(
            "observation_times are required when weights omit earlier observations",
        ));
    };
    let squares = w.iter().fold(Q::zero(), |acc, x| acc + x * x);
    let age = w
        .iter()
        .zip(&times)
        .fold(Q::zero(), |acc, (x, &i)| acc + x * num::q_int(t + 1 - i));
    let s = spending_scale.unwrap_or(1);
    let budget = &delta * num::q_int(s) / num::q_int((s + t - 1) * (s + t));
    let log = log_upper(&(num::q_int(2 * raw.len() as i64) / &budget))?;
    let noise = root_upper(&(&squares * log / num::q_int(2)))?;
    let empirical_radius = &drift * &age + &noise;
    let raw_radius = &empirical_radius + &risk_error_bound_upper + &precision;
    let raw_excess = num::q_int(2) * &raw_radius + &xi;
    let one = Q::one();
    let capped = |x: &Q| if x < &one { x.clone() } else { one.clone() };
    result.insert("time".into(), uj(t));
    result.insert("failure_budget".into(), qj(&budget));
    result.insert("weight_squares".into(), qj(&squares));
    result.insert("n_eff".into(), qj(&(Q::one() / &squares)));
    result.insert("next_mean_age".into(), qj(&age));
    result.insert("confidence_radius_upper".into(), qj(&noise));
    result.insert("risk_radius_upper".into(), qj(&capped(&raw_radius)));
    result.insert("excess_risk_bound_upper".into(), qj(&capped(&raw_excess)));
    result.insert("uncapped_risk_radius_upper".into(), qj(&raw_radius));
    result.insert("uncapped_excess_risk_bound_upper".into(), qj(&raw_excess));
    result.insert("vacuous".into(), Value::Bool(raw_excess >= one));
    if let Some(scale) = spending_scale {
        result.insert("spending_scale".into(), uj(scale));
        result.insert(
            "selection_certificate".into(),
            selection_certificate(&raw, choice, &empirical_radius),
        );
        result.insert("assumptions".into(), json!(
            "Fixed finite candidates with adapted losses in [0,1]. Set the scale s and deterministic weights in advance. Conditional risk drift is at most the supplied rate. All-time allocation is delta*s/((s+t-1)*(s+t))."
        ));
    } else {
        result.insert("assumptions".into(), json!(ANYTIME_ASSUMPTIONS));
    }
    result.insert("arithmetic".into(), json!(ANYTIME_ARITHMETIC));
    Ok(Value::Object(result))
}
