//! Port of `taskmem/temporal.py`: finite rational realizations of temporal
//! kernels and composable chunk effects.
//!
//! Inputs are limited to 256 bits per rational component; intermediate
//! numerators and denominators to 4096 bits. A per-call arithmetic-work budget
//! may reject otherwise valid problems. These are resource limits, not
//! mathematical claims. Python keeps the work counter in a context variable;
//! here each call owns an `Arith` value.

use num_traits::{One, Signed, Zero};
use serde_json::{Value, json};

use crate::domain::{StoreError, StoreResult};
use crate::math::theory::num::{self, Q, invalid, need, q, q_int, qj};

const MAX_INPUT_BITS: u64 = 256;
const MAX_INTERMEDIATE_BITS: u64 = 4096;
const MAX_WORK: u64 = 2_000_000;

fn size(value: &Q) -> u64 {
    num::bit_length(value.numer()).max(num::bit_length(value.denom()))
}

fn check(value: Q, limit: u64) -> StoreResult<Q> {
    if size(&value) > limit {
        return Err(invalid(
            "temporal exact arithmetic exceeds rational bit limit",
        ));
    }
    Ok(value)
}

/// CPython's `Fraction` addition, multiplication and division: the same
/// reduced results as `BigRational`, with fewer and smaller gcds, using
/// Lehmer's gcd instead of the binary gcd in `num-bigint`.
mod exact {
    use num_bigint::BigInt;
    use num_traits::{One, Signed, ToPrimitive, Zero};

    use crate::math::theory::num::Q;

    /// `gcd(|a|, |b|)` by Lehmer's algorithm (Knuth, TAOCP 4.5.2, Algorithm L)
    /// on 63-bit leading parts, finishing in machine words.
    pub(super) fn gcd(a: &BigInt, b: &BigInt) -> BigInt {
        let (mut u, mut v) = (a.abs(), b.abs());
        if u < v {
            std::mem::swap(&mut u, &mut v);
        }
        while v.bits() > 64 {
            let shift = u.bits() - 63;
            let mut uh = (&u >> shift).to_i128().unwrap_or(0);
            let mut vh = (&v >> shift).to_i128().unwrap_or(0);
            let (mut a1, mut b1, mut c1, mut d1) = (1i128, 0i128, 0i128, 1i128);
            loop {
                let (num_a, num_b, den_c, den_d) = (uh + a1, uh + b1, vh + c1, vh + d1);
                if den_c <= 0 || den_d <= 0 || num_a < 0 || num_b < 0 {
                    break;
                }
                let quotient = num_a / den_c;
                if quotient != num_b / den_d {
                    break;
                }
                (a1, c1) = (c1, a1 - quotient * c1);
                (b1, d1) = (d1, b1 - quotient * d1);
                (uh, vh) = (vh, uh - quotient * vh);
            }
            if b1 == 0 {
                let r = &u % &v;
                u = std::mem::replace(&mut v, r);
            } else {
                let next_u = &u * BigInt::from(a1) + &v * BigInt::from(b1);
                let next_v = &u * BigInt::from(c1) + &v * BigInt::from(d1);
                (u, v) = (next_u, next_v);
            }
        }
        if v.is_zero() {
            return u;
        }
        let (mut x, mut y) = (v.to_u64().unwrap_or(0), (&u % &v).to_u64().unwrap_or(0));
        while y != 0 {
            (x, y) = (y, x % y);
        }
        BigInt::from(x)
    }

    pub(super) fn add(a: &Q, b: &Q) -> Q {
        let (na, da, nb, db) = (a.numer(), a.denom(), b.numer(), b.denom());
        let g = gcd(da, db);
        if g.is_one() {
            return Q::new_raw(na * db + da * nb, da * db);
        }
        let s = da / &g;
        let t = na * (db / &g) + nb * &s;
        let g2 = gcd(&t, &g);
        if g2.is_one() {
            return Q::new_raw(t, s * db);
        }
        Q::new_raw(t / &g2, s * (db / &g2))
    }

    pub(super) fn mul(a: &Q, b: &Q) -> Q {
        let (mut na, mut da) = (a.numer().clone(), a.denom().clone());
        let (mut nb, mut db) = (b.numer().clone(), b.denom().clone());
        let g1 = gcd(&na, &db);
        if !g1.is_one() {
            na /= &g1;
            db /= &g1;
        }
        let g2 = gcd(&nb, &da);
        if !g2.is_one() {
            nb /= &g2;
            da /= &g2;
        }
        Q::new_raw(na * nb, db * da)
    }

    /// `a / b` for nonzero `b`.
    pub(super) fn div(a: &Q, b: &Q) -> Q {
        let (mut na, mut da) = (a.numer().clone(), a.denom().clone());
        let (mut nb, mut db) = (b.numer().clone(), b.denom().clone());
        let g1 = gcd(&na, &nb);
        if !g1.is_one() {
            na /= &g1;
            nb /= &g1;
        }
        let g2 = gcd(&db, &da);
        if !g2.is_one() {
            da /= &g2;
            db /= &g2;
        }
        let (n, d) = (na * db, nb * da);
        if d.is_negative() {
            Q::new_raw(-n, -d)
        } else {
            Q::new_raw(n, d)
        }
    }
}

/// Exact arithmetic charged against one call's work budget.
#[derive(Default)]
struct Arith {
    work: u64,
}

impl Arith {
    fn charge(&mut self, a: &Q, b: &Q) -> StoreResult<()> {
        let used = self.work + 1 + size(a).saturating_mul(size(b)) / 1024;
        if used > MAX_WORK {
            return Err(invalid("temporal exact arithmetic exceeds work limit"));
        }
        self.work = used;
        Ok(())
    }

    fn add(&mut self, a: &Q, b: &Q) -> StoreResult<Q> {
        self.charge(a, b)?;
        check(exact::add(a, b), MAX_INTERMEDIATE_BITS)
    }

    fn mul(&mut self, a: &Q, b: &Q) -> StoreResult<Q> {
        self.charge(a, b)?;
        check(exact::mul(a, b), MAX_INTERMEDIATE_BITS)
    }

    fn div(&mut self, a: &Q, b: &Q) -> StoreResult<Q> {
        self.charge(a, b)?;
        if b.is_zero() {
            return Err(invalid("temporal exact arithmetic divided by zero"));
        }
        check(exact::div(a, b), MAX_INTERMEDIATE_BITS)
    }

    fn sum<'a>(&mut self, values: impl IntoIterator<Item = &'a Q>) -> StoreResult<Q> {
        let mut result = Q::zero();
        for value in values {
            result = self.add(&result, value)?;
        }
        Ok(result)
    }

    /// `_dot`: each product is added before the next is formed.
    fn dot(&mut self, a: &[Q], b: &[Q]) -> StoreResult<Q> {
        let mut result = Q::zero();
        for (x, y) in a.iter().zip(b) {
            let product = self.mul(x, y)?;
            result = self.add(&result, &product)?;
        }
        Ok(result)
    }

    fn matmul(&mut self, left: &[Vec<Q>], right: &[Vec<Q>]) -> StoreResult<Vec<Vec<Q>>> {
        if left.first().map_or(0, Vec::len) != right.len() {
            return Err(invalid("matrix dimensions do not compose"));
        }
        let width = right.iter().map(Vec::len).min().unwrap_or(0);
        let columns: Vec<Vec<Q>> = (0..width)
            .map(|j| right.iter().map(|row| row[j].clone()).collect())
            .collect();
        let mut result = Vec::with_capacity(left.len());
        for row in left {
            let mut out = Vec::with_capacity(columns.len());
            for column in &columns {
                out.push(self.dot(row, column)?);
            }
            result.push(out);
        }
        Ok(result)
    }

    /// Rational row reduction over the leading `columns` columns; trailing
    /// columns carry right-hand sides.
    fn reduce(&mut self, rows: Vec<Vec<Q>>, columns: usize) -> StoreResult<(usize, Vec<Vec<Q>>)> {
        let mut work = rows;
        let mut rank = 0;
        for j in 0..columns {
            let Some(pivot) =
                (rank..work.len()).find(|&i| work[i].get(j).is_some_and(|v| !v.is_zero()))
            else {
                continue;
            };
            work.swap(rank, pivot);
            let scale = work[rank][j].clone();
            let mut scaled = Vec::with_capacity(work[rank].len());
            for v in &work[rank] {
                scaled.push(self.div(v, &scale)?);
            }
            work[rank] = scaled;
            for i in 0..work.len() {
                let factor = match work[i].get(j) {
                    Some(f) if i != rank && !f.is_zero() => f.clone(),
                    _ => continue,
                };
                let mut updated = Vec::with_capacity(work[i].len());
                for (v, p) in work[i].iter().zip(&work[rank]) {
                    let product = self.mul(&factor, p)?;
                    updated.push(self.add(v, &-product)?);
                }
                work[i] = updated;
            }
            rank += 1;
        }
        Ok((rank, work))
    }

    /// `_tv`: half the L1 distance between two rows.
    fn tv(&mut self, r: &[Q], s: &[Q]) -> StoreResult<Q> {
        let mut total = Q::zero();
        for (x, y) in r.iter().zip(s) {
            let difference = self.add(x, &-y)?;
            total = self.add(&total, &difference.abs())?;
        }
        self.div(&total, &q_int(2))
    }

    fn max_tv<'a>(
        &mut self,
        pairs: impl IntoIterator<Item = (&'a Vec<Q>, &'a Vec<Q>)>,
    ) -> StoreResult<Q> {
        let mut best: Option<Q> = None;
        for (x, y) in pairs {
            let value = self.tv(x, y)?;
            if best.as_ref().is_none_or(|b| value > *b) {
                best = Some(value);
            }
        }
        best.ok_or_else(|| invalid("max() arg is an empty sequence"))
    }
}

// ---------------------------------------------------------------------------
// Checked inputs.

fn rational(value: &Value, name: &str) -> StoreResult<Q> {
    check(num::rational(value, name)?, MAX_INPUT_BITS)
}

/// Parse every entry, then bit-check every entry.
fn vector(value: &Value, name: &str, maximum: usize, minimum: usize) -> StoreResult<Vec<Q>> {
    num::vector(value, name, maximum, minimum)?
        .into_iter()
        .map(|x| check(x, MAX_INPUT_BITS))
        .collect()
}

fn matrix(value: &Value, name: &str, maximum: usize) -> StoreResult<Vec<Vec<Q>>> {
    num::matrix(value, name, maximum)?
        .into_iter()
        .map(|row| row.into_iter().map(|x| check(x, MAX_INPUT_BITS)).collect())
        .collect()
}

fn nonnegative(value: &Value, name: &str) -> StoreResult<Q> {
    let result = rational(value, name)?;
    if result.is_negative() {
        return Err(invalid(format!("{name} must be nonnegative")));
    }
    Ok(result)
}

/// `_returned_vector`: a realization or previous state can carry exact
/// intermediate results, so each entry is parsed and checked against the
/// intermediate limits in turn.
fn returned_vector(value: &Value, name: &str) -> StoreResult<Vec<Q>> {
    num::array(value, name, 32, 0)?
        .iter()
        .map(|x| {
            check(
                num::rational_limits(x, name, 2500, MAX_INTERMEDIATE_BITS)?,
                MAX_INTERMEDIATE_BITS,
            )
        })
        .collect()
}

fn strings(values: &[Q]) -> Vec<Value> {
    values.iter().map(qj).collect()
}

fn matrix_strings(rows: &[Vec<Q>]) -> Vec<Vec<Value>> {
    rows.iter().map(|row| strings(row)).collect()
}

// ---------------------------------------------------------------------------
// Operations.

fn realize(ar: &mut Arith, args: &Value) -> StoreResult<Value> {
    let kind = need(args, "kind")?.as_str();
    let samples = match kind {
        Some("recurrence") => {
            let initial = vector(need(args, "initial")?, "initial", 32, 0)?;
            let coefficients = vector(need(args, "coefficients")?, "coefficients", 32, 0)?;
            if initial.len() != coefficients.len() {
                return Err(invalid("initial and coefficients must have the same order"));
            }
            let order = coefficients.len();
            let mut samples = initial;
            for _ in 0..=order {
                // `samples[-0:]` is the whole (empty) list.
                let tail = &samples[samples.len() - order..];
                let next = ar.dot(tail, &coefficients)?;
                samples.push(next);
            }
            samples
        }
        Some("sum") | Some("exponential") => {
            let (rates, gains) = if kind == Some("sum") {
                (vec![Q::one()], vec![Q::one()])
            } else {
                let rates = vector(need(args, "rates")?, "rates", 32, 1)?;
                (rates, vector(need(args, "gains")?, "gains", 32, 1)?)
            };
            if rates.len() != gains.len() {
                return Err(invalid("rates and gains must have equal length"));
            }
            let mut powers = vec![Q::one(); rates.len()];
            let mut samples = Vec::with_capacity(2 * rates.len() + 1);
            for j in 0..=2 * rates.len() {
                samples.push(ar.dot(&gains, &powers)?);
                if j < 2 * rates.len() {
                    powers = powers
                        .iter()
                        .zip(&rates)
                        .map(|(p, r)| ar.mul(p, r))
                        .collect::<StoreResult<_>>()?;
                }
            }
            samples
        }
        Some("window") => {
            let width = num::integer(need(args, "width")?, "width", 0, 32)?;
            (0..2 * width + 1)
                .map(|j| q_int(i64::from(j < width)))
                .collect()
        }
        Some("inverse_age") => {
            return Ok(
                json!({"dimension": "infinite", "kernel": "1/(j+1)", "finite_realization": false}),
            );
        }
        _ => {
            return Err(invalid(
                "kind must be sum, exponential, window, recurrence or inverse_age",
            ));
        }
    };
    // A sequence generated by an order-at-most-order recurrence has rank r in
    // its leading order-square Hankel block, and its leading r-square block is
    // invertible. Delays can make smaller leading blocks singular.
    let order = samples.len() / 2;
    let block = (0..order).map(|i| samples[i..i + order].to_vec()).collect();
    let (n, _) = ar.reduce(block, order)?;
    let hankel = (0..n)
        .map(|i| {
            let mut row = samples[i..i + n].to_vec();
            row.push(samples[i + n].clone());
            row
        })
        .collect();
    let (rank, reduced) = ar.reduce(hankel, n)?;
    let coefficients: Vec<Q> = reduced
        .iter()
        .filter_map(|row| row.last().cloned())
        .collect();
    let mut matched = rank == n;
    if matched {
        for i in 0..=order {
            let Some(expected) = samples.get(i + n) else {
                matched = false;
                break;
            };
            if ar.dot(&samples[i..i + n], &coefficients)? != *expected {
                matched = false;
                break;
            }
        }
    }
    if !matched {
        // Python raises ArithmeticError here.
        return Err(invalid("No realization matched the declared recurrence"));
    }
    Ok(json!({
        "dimension": n, "initial": strings(&samples[..n]), "coefficients": strings(&coefficients),
        "finite_realization": true, "state": vec![0; n],
    }))
}

/// One recurrence step: the shifted state plus the recurrence term, then the
/// impulse response scaled by the input.
fn step_state(ar: &mut Arith, a: &[Q], b: &[Q], m: &[Q], input: &Q) -> StoreResult<Vec<Q>> {
    let last = ar.dot(m, a)?;
    let mut next = Vec::with_capacity(m.len());
    for (v, w) in m.iter().skip(1).chain(std::iter::once(&last)).zip(b) {
        let product = ar.mul(w, input)?;
        next.push(ar.add(v, &product)?);
    }
    Ok(next)
}

/// The realization and state vectors `step` reads, in its validation order.
/// `state` defaults to `args["state"]`.
fn step_operands(args: &Value, state: Option<&Value>) -> StoreResult<(Vec<Q>, Vec<Q>, Vec<Q>)> {
    let b = returned_vector(need(args, "initial")?, "initial")?;
    let a = returned_vector(need(args, "coefficients")?, "coefficients")?;
    let state = match state {
        Some(state) => state,
        None => need(args, "state")?,
    };
    let m = returned_vector(state, "state")?;
    if !(b.len() == a.len() && a.len() == m.len()) {
        return Err(invalid(
            "state, initial impulse and recurrence must have equal dimensions",
        ));
    }
    Ok((a, b, m))
}

fn step(ar: &mut Arith, args: &Value) -> StoreResult<Value> {
    let (a, b, m) = step_operands(args, None)?;
    let input = rational(need(args, "input")?, "input")?;
    let next = step_state(ar, &a, &b, &m, &input)?;
    let output = next.first().map_or(json!(0), qj);
    Ok(json!({"state": strings(&next), "output": output}))
}

fn hankel(ar: &mut Arith, args: &Value) -> StoreResult<Value> {
    let samples = vector(need(args, "samples")?, "samples", 127, 1)?;
    let n = num::integer(need(args, "size")?, "size", 1, 64)? as usize;
    if samples.len() < 2 * n - 1 {
        return Err(invalid("not enough samples for requested Hankel section"));
    }
    let block = (0..n).map(|i| samples[i..i + n].to_vec()).collect();
    let (rank, _) = ar.reduce(block, n)?;
    Ok(json!({"section_rank": rank, "section_size": n, "infinite_rank_determined": false}))
}

fn inverse_approx(ar: &mut Arith, args: &Value) -> StoreResult<Value> {
    let horizon = num::integer(need(args, "horizon")?, "horizon", 1, 512)?;
    let modes = num::integer(need(args, "modes")?, "modes", 1, 32)?;
    let rates: Vec<Q> = (0..modes).map(|i| q(2 * i + 1, 2 * modes)).collect();
    let gains = vec![q(1, modes); modes as usize];
    let count = q_int(modes);
    let mut error = Q::zero();
    let mut powers = vec![Q::one(); modes as usize];
    for j in 0..horizon {
        let total = ar.sum(&powers)?;
        let estimate = ar.div(&total, &count)?;
        let difference = ar.add(&q(1, j + 1), &-estimate)?;
        error = ar.add(&error, &difference.abs())?;
        if j + 1 < horizon {
            powers = powers
                .iter()
                .zip(&rates)
                .map(|(p, r)| ar.mul(p, r))
                .collect::<StoreResult<_>>()?;
        }
    }
    let bound = nonnegative(need(args, "input_bound")?, "input_bound")?;
    let uniform = ar.mul(&bound, &error)?;
    Ok(
        json!({"rates": strings(&rates), "gains": strings(&gains), "horizon": horizon,
              "uniform_output_error": qj(&uniform)}),
    )
}

fn affine(ar: &mut Arith, args: &Value) -> StoreResult<Value> {
    let a = matrix(need(args, "first_matrix")?, "first_matrix", 32)?;
    let b = vector(need(args, "first_offset")?, "first_offset", 32, 1)?;
    let c = matrix(need(args, "second_matrix")?, "second_matrix", 32)?;
    let d = vector(need(args, "second_offset")?, "second_offset", 32, 1)?;
    if a.len() != b.len() || c.len() != d.len() {
        return Err(invalid(
            "each offset must match its matrix output dimension",
        ));
    }
    let composed = ar.matmul(&c, &a)?;
    let mut offset = Vec::with_capacity(c.len());
    for (row, v) in c.iter().zip(&d) {
        let mapped = ar.dot(row, &b)?;
        offset.push(ar.add(&mapped, v)?);
    }
    Ok(json!({"matrix": matrix_strings(&composed), "offset": strings(&offset)}))
}

fn chunk_error(ar: &mut Arith, args: &Value) -> StoreResult<Value> {
    let lipschitz = nonnegative(need(args, "second_lipschitz")?, "second_lipschitz")?;
    let first = nonnegative(need(args, "first_error")?, "first_error")?;
    let carried = ar.mul(&lipschitz, &first)?;
    let second = nonnegative(need(args, "second_error")?, "second_error")?;
    let local = ar.add(&carried, &second)?;
    let zero = json!(0);
    let recompression = nonnegative(
        num::get(args, "recompression").unwrap_or(&zero),
        "recompression",
    )?;
    let bound = ar.add(&local, &recompression)?;
    Ok(json!({"uniform_error_bound": qj(&bound)}))
}

fn markov_kernel(ar: &mut Arith, value: &Value) -> StoreResult<Vec<Vec<Q>>> {
    let rows = matrix(value, "Markov kernel", 32)?;
    let one = Q::one();
    for row in &rows {
        if row.iter().any(Signed::is_negative) || ar.sum(row)? != one {
            return Err(invalid("Markov rows must be probability distributions"));
        }
    }
    Ok(rows)
}

fn markov(ar: &mut Arith, args: &Value) -> StoreResult<Value> {
    let a = markov_kernel(ar, need(args, "first")?)?;
    let b = markov_kernel(ar, need(args, "second")?)?;
    let aa = markov_kernel(ar, need(args, "first_approx")?)?;
    let bb = markov_kernel(ar, need(args, "second_approx")?)?;
    let shape = |m: &[Vec<Q>]| (m.len(), m[0].len());
    if (shape(&a), shape(&b)) != (shape(&aa), shape(&bb)) {
        return Err(invalid(
            "exact and approximate kernels need matching shapes",
        ));
    }
    let exact = ar.matmul(&a, &b)?;
    let approx = ar.matmul(&aa, &bb)?;
    let delta = ar.max_tv(b.iter().flat_map(|x| b.iter().map(move |y| (x, y))))?;
    let observed = ar.max_tv(exact.iter().zip(&approx))?;
    let first = ar.max_tv(a.iter().zip(&aa))?;
    let carried = ar.mul(&delta, &first)?;
    let second = ar.max_tv(b.iter().zip(&bb))?;
    let bound = ar.add(&carried, &second)?;
    Ok(json!({
        "composed": matrix_strings(&exact), "approximation": matrix_strings(&approx), "contraction": qj(&delta),
        "observed_error": qj(&observed), "error_bound": qj(&bound),
    }))
}

/// Run one bounded exact-rational operation; oversized arithmetic is rejected.
pub(crate) fn run(operation: &str, args: &Value) -> StoreResult<Value> {
    let mut ar = Arith::default();
    match operation {
        "realize" => realize(&mut ar, args),
        "step" => step(&mut ar, args),
        "hankel" => hankel(&mut ar, args),
        "inverse_approx" => inverse_approx(&mut ar, args),
        "affine" => affine(&mut ar, args),
        "chunk_error" => chunk_error(&mut ar, args),
        "markov" => markov(&mut ar, args),
        _ => Err(invalid(format!(
            "unknown temporal operation {}",
            num::py_repr_str(operation)
        ))),
    }
}

// ---------------------------------------------------------------------------
// Persistent model hooks, mirroring the "temporal" family in model_store.py.

fn rewrite(operation: &str, mut error: StoreError) -> StoreError {
    if let Some(key) = error.message.strip_prefix(num::MISSING_FIELD) {
        error.message = format!("temporal.{operation} needs field {key}");
    }
    error
}

/// `(config, initial state)` for a new temporal model.
///
/// The configuration is the `realize` result without `state`. The state is the
/// list of `str(Fraction)` values that the model store keeps as its JSON
/// payload; a new model starts with one `"0"` per dimension.
pub(crate) fn model_create(spec: &Value) -> StoreResult<(Value, Vec<String>)> {
    if !spec.is_object() {
        return Err(invalid(
            "supply an operation name and a JSON object of arguments",
        ));
    }
    let mut config = run("realize", spec).map_err(|e| rewrite("realize", e))?;
    if config.get("finite_realization") != Some(&Value::Bool(true)) {
        return Err(invalid(
            "this kernel has no finite realization; supply a finite recurrence or exponential mixture",
        ));
    }
    let state = match config.as_object_mut().and_then(|map| map.remove("state")) {
        Some(Value::Array(items)) => items.iter().map(Value::to_string).collect(),
        _ => return Err(invalid("temporal realization returned no state")),
    };
    Ok((config, state))
}

/// Apply `step` once per event with a fresh work budget per event, as the
/// model store does. On error the state is unchanged.
pub(crate) fn model_advance(
    config: &Value,
    state: &mut Vec<String>,
    events: &[Value],
) -> StoreResult<()> {
    if events.is_empty() {
        return Ok(());
    }
    let current = Value::Array(state.iter().cloned().map(Value::String).collect());
    let (a, b, mut m) = step_operands(config, Some(&current)).map_err(|e| rewrite("step", e))?;
    for event in events {
        // Each step's state round-trips through `str(Fraction)`, which stays
        // within the 2500-character and 4096-bit limits `step` re-checks.
        let input = rational(event, "input")?;
        m = step_state(&mut Arith::default(), &a, &b, &m, &input)?;
    }
    *state = m.iter().map(num::frac_str).collect();
    Ok(())
}

/// The current output: the first state entry, or `"0"` for dimension zero.
pub(crate) fn model_output(state: &[String]) -> Value {
    json!({"output": state.first().map_or("0", String::as_str), "dimension": state.len()})
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigInt;

    #[test]
    fn exact_arithmetic_matches_big_rational() {
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = move || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let big = |limbs: usize, next: &mut dyn FnMut() -> u64| {
            let mut value = BigInt::zero();
            for _ in 0..limbs {
                value = (value << 64) + BigInt::from(next());
            }
            value >> (next() % 64)
        };
        let common = BigInt::from(3u32).pow(400) * BigInt::from(1u64 << 40);
        let fibonacci = {
            let (mut f, mut g) = (BigInt::zero(), BigInt::one());
            for _ in 0..3000 {
                (f, g) = (g.clone(), f + g);
            }
            (f, g)
        };
        let mut values = vec![
            Q::zero(),
            Q::one(),
            -Q::one(),
            q(1, 2),
            q(-3, 7),
            Q::new(fibonacci.0.clone(), fibonacci.1.clone()),
        ];
        for i in 0..18usize {
            let limbs = [1, 2, 3, 8, 21, 40][i % 6];
            let mut n = big(limbs, &mut next);
            let mut d = big(1 + (i * 7) % 24, &mut next) + 1;
            if i % 3 == 0 {
                n *= &common;
                d *= &common;
            }
            if i % 2 == 1 {
                n = -n;
            }
            values.push(Q::new(n, d));
        }
        for x in &values {
            for y in &values {
                assert_eq!(exact::add(x, y), x + y);
                assert_eq!(exact::mul(x, y), x * y);
                if !y.is_zero() {
                    assert_eq!(exact::div(x, y), x / y);
                }
                for (got, want) in [(exact::add(x, y), x + y), (exact::mul(x, y), x * y)] {
                    assert_eq!((got.numer(), got.denom()), (want.numer(), want.denom()));
                }
            }
        }
        assert_eq!(exact::gcd(&fibonacci.0, &fibonacci.1), BigInt::one());
        assert_eq!(
            exact::gcd(&(&fibonacci.0 * &common), &(&fibonacci.1 * &common)),
            common
        );
        assert_eq!(exact::gcd(&BigInt::zero(), &common), common);
        assert_eq!(exact::gcd(&-&common, &BigInt::zero()), common);
    }

    fn fold(config: &Value, state: &[String], events: &[Value]) -> StoreResult<Vec<String>> {
        let mut current = json!(state);
        for event in events {
            let mut args = config.as_object().cloned().unwrap_or_default();
            args.insert("state".into(), current);
            args.insert("input".into(), event.clone());
            current = run("step", &Value::Object(args))?["state"].clone();
        }
        Ok(current
            .as_array()
            .unwrap()
            .iter()
            .map(|v| v.as_str().unwrap().to_string())
            .collect())
    }

    #[test]
    fn advance_matches_per_event_step() {
        let specs = [
            json!({"kind": "exponential", "rates": ["1/2", "1/3"], "gains": ["1", "-2/7"]}),
            json!({"kind": "recurrence", "initial": ["1", "0", "1/5"], "coefficients": ["1/2", "0", "1/4"]}),
            json!({"kind": "window", "width": 3}),
            json!({"kind": "sum"}),
            json!({"kind": "recurrence", "initial": [], "coefficients": []}),
        ];
        let events: Vec<Value> = vec![
            json!(1),
            json!("1/3"),
            json!(-2),
            json!("0.25"),
            json!(0),
            json!(7),
        ];
        for spec in &specs {
            let (config, initial) = model_create(spec).unwrap();
            assert!(initial.iter().all(|s| s == "0"));
            assert!(config.get("state").is_none());
            for split in 0..=events.len() {
                let mut state = initial.clone();
                model_advance(&config, &mut state, &events[..split]).unwrap();
                model_advance(&config, &mut state, &events[split..]).unwrap();
                assert_eq!(
                    state,
                    fold(&config, &initial, &events).unwrap(),
                    "{spec} split {split}"
                );
            }
            let mut state = initial.clone();
            model_advance(&config, &mut state, &events).unwrap();
            let output = model_output(&state);
            assert_eq!(output["dimension"], json!(state.len()));
            assert_eq!(
                output["output"],
                json!(state.first().map_or("0", String::as_str))
            );
        }
    }

    #[test]
    fn errors_abort_batch() {
        let (config, initial) =
            model_create(&json!({"kind": "exponential", "rates": ["1/2"], "gains": ["1"]}))
                .unwrap();
        let mut state = initial.clone();
        model_advance(&config, &mut state, &[json!(1)]).unwrap();
        let before = state.clone();
        let err =
            model_advance(&config, &mut state, &[json!(2), json!(true), json!(3)]).unwrap_err();
        assert_eq!(
            err.message,
            "input must be an integer or a finite decimal or fraction string"
        );
        assert_eq!(state, before);
        let mut wrong = vec!["0".to_string(), "0".to_string()];
        let err = model_advance(&config, &mut wrong, &[json!(1)]).unwrap_err();
        assert_eq!(
            err.message,
            "state, initial impulse and recurrence must have equal dimensions"
        );
        let err = model_create(&json!({"kind": "inverse_age"})).unwrap_err();
        assert!(
            err.message
                .starts_with("this kernel has no finite realization")
        );
        let err = model_create(&json!({"kind": "exponential", "rates": ["1/2"]})).unwrap_err();
        assert_eq!(err.message, "temporal.realize needs field 'gains'");
        assert_eq!(model_output(&[]), json!({"output": "0", "dimension": 0}));
        // A state that keeps doubling eventually exceeds the intermediate bit limit.
        let (config, initial) =
            model_create(&json!({"kind": "exponential", "rates": ["3/2"], "gains": ["1"]}))
                .unwrap();
        let mut state = initial;
        let events = vec![json!(1); 8000];
        let err = model_advance(&config, &mut state, &events).unwrap_err();
        assert_eq!(
            err.message,
            "temporal exact arithmetic exceeds rational bit limit"
        );
        assert_eq!(state, vec!["0".to_string()]);
    }
}
