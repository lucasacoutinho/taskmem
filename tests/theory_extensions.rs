//! Extensions beyond the frozen Python oracle.
mod common;

use num_bigint::BigUint;
use num_rational::BigRational;
use num_traits::{One, Zero};
use serde_json::{Value, json};
use std::collections::{BTreeSet, VecDeque};
use taskmem::math::theory::{self, advance_model_state, create_model_state, read_model_state};

fn spec(horizon: usize, stride: usize) -> Value {
    json!({"family":"folded","horizon":horizon,"stride":stride,"rho":"1/4",
        "epsilon":if stride == 2 {"13/32"} else {"61/128"}})
}

fn register(op: &str, args: &Value) -> Value {
    theory::run("register", op, args).unwrap()
}

// Horizon, stride, alphabet size and reachable state/suffix pairs.
const CASES: [(usize, usize, usize, usize); 9] = [
    (1, 1, 4, 4),
    (2, 2, 6, 32),
    (4, 2, 14, 160),
    (6, 2, 30, 704),
    (8, 2, 62, 2944),
    (10, 2, 126, 12032),
    (12, 2, 254, 48640),
    (3, 3, 8, 176),
    (6, 3, 20, 1920),
];

// Each row contains m, stride-1, payload, both successors, and the age labels.
fn table() -> BTreeSet<Vec<usize>> {
    let mut rows = BTreeSet::new();
    for (d, l, count, _) in CASES {
        let start = register("start", &spec(d, l));
        assert_eq!(start["plan"], register("plan", &spec(d, l)));
        assert_eq!(start["state"]["payload"], 0);
        assert_eq!(start["plan"]["state_count"], count);
        let mut state = start["state"].clone();
        let (lo, den) = if l == 2 { (13, 32) } else { (61, 128) };
        for s in 0..count {
            state["payload"] = json!(s);
            let mut row = vec![d / l, l - 1, s];
            for b in 0..2 {
                let step = register("step", &json!({"state":state,"event":b}));
                let t = step["state"]["payload"].as_u64().unwrap() as usize;
                assert!(t < count);
                row.push(t);
            }
            for age in 0..=d {
                let r = register("query", &json!({"state":state,"age":age}));
                let bit = usize::from(r["value"]["numerator"] != lo);
                assert_eq!(
                    r["value"],
                    json!({"numerator":if bit==1 {den-lo} else {lo},"denominator":den})
                );
                assert_eq!(r["error_bound"], json!({"numerator":lo,"denominator":den}));
                row.push(bit);
            }
            assert!(rows.insert(row));
        }
    }
    rows
}

#[test]
#[ignore = "needs a built Lean project in TASKMEM_LEAN_PROJECT"]
fn live_folded_tables_match_lean() {
    let text = common::lean_run(&common::lean_project(), "examples/FoldedTables.lean");
    let rows: BTreeSet<Vec<usize>> = text
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    assert_eq!(rows.len(), text.lines().count());
    assert_eq!(rows, table());
}

#[test]
fn all_reachable_folded_suffixes_satisfy_delayed_queries() {
    let rows = table();
    for (d, l, count, pairs) in CASES {
        let machine: Vec<_> = rows
            .iter()
            .filter(|r| r[0] == d / l && r[1] == l - 1)
            .collect();
        let mask = (1usize << (d + l)) - 1;
        let mut seen = BTreeSet::new();
        let mut queue = VecDeque::from([(0usize, 0usize)]);
        while let Some((s, w)) = queue.pop_front() {
            if !seen.insert((s, w)) {
                continue;
            }
            let row = machine[s];
            assert_eq!(row[2], s);
            for j in 0..=d {
                assert!((0..l).any(|i| ((w >> (i + j)) & 1) == row[5 + j]));
            }
            for b in 0..2 {
                let next = row[3 + b];
                assert_eq!(&machine[next][6..], &row[5..5 + d]);
                queue.push_back((next, ((w << 1) | b) & mask));
            }
        }
        assert_eq!(seen.len(), pairs);
        assert_eq!(
            seen.iter().map(|x| x.0).collect::<BTreeSet<_>>().len(),
            count
        );
        assert_eq!(
            seen.iter().map(|x| x.1).collect::<BTreeSet<_>>().len(),
            mask + 1
        );
    }
}

#[test]
fn folded_boundaries_and_atomic_batches() {
    let mut args = spec(8, 2);
    let start = register("start", &args);
    assert_eq!(start["plan"]["state_lower_bound"], 62);
    assert_eq!(start["plan"]["minimum_states"], 62);
    assert_eq!(start["plan"]["minimum_bits"], 6);
    let events: Vec<_> = (0..40).map(|i| json!(usize::from(i % 5 < 2))).collect();
    let mut model = create_model_state("register", &args).unwrap();
    let mut state = start["state"].clone();
    for b in &events {
        state = register("step", &json!({"state":state,"event":b}))["state"].clone();
    }
    advance_model_state(&mut model, &events).unwrap();
    for age in 0..=8 {
        assert_eq!(
            read_model_state(&model, Some(&json!(age))).unwrap()["answer"],
            register("query", &json!({"state":state,"age":age}))
        );
    }
    let saved = model.clone();
    assert!(advance_model_state(&mut model, &[json!(1), json!(2)]).is_err());
    assert_eq!(saved, model);
    assert!(
        theory::run(
            "register",
            "query",
            &json!({"state":state,"age":5,"time":4})
        )
        .is_err()
    );
    state["payload"] = json!(62);
    for op in ["query", "step"] {
        assert!(theory::run("register", op, &json!({"state":state,"event":0,"age":0})).is_err());
    }
    args["epsilon"] = json!("7/16");
    let endpoint = register("plan", &args);
    assert_eq!(endpoint["state_lower_bound"], 18);
    assert!(endpoint["minimum_states"].is_null());
    assert!(endpoint["minimum_bits"].is_null());
    for eps in ["2/5", "1/2"] {
        args["epsilon"] = json!(eps);
        assert!(theory::run("register", "start", &args).is_err());
    }
    assert!(theory::run("register", "plan", &spec(7, 2)).is_err());
    assert!(theory::run("register", "plan", &spec(0, 2)).is_err());
}

#[test]
fn exact_pair_minima_stay_inside_the_separated_band() {
    for m in 1..=32 {
        let d = 2 * m;
        let expected = (1u64 << (m + 2)) - 2;
        for (rho, epsilon) in [("1/4", "13/32"), ("1/4", "27/64"), ("1/5", "21/50")] {
            let args =
                json!({"family":"folded","stride":2,"horizon":d,"rho":rho,"epsilon":epsilon});
            let plan = register("plan", &args);
            assert_eq!(plan["minimum_states"], expected);
            assert_eq!(plan["state_lower_bound"], plan["state_count"]);
            assert_eq!(plan["minimum_bits"], m + 2);
        }
    }
    let large = register("plan", &spec(128, 2));
    assert_eq!(large["minimum_states"].to_string(), "73786976294838206462");
    assert_eq!(large["minimum_bits"], 66);
    let mut outside = spec(10, 2);
    outside["epsilon"] = json!("7/16");
    let plan = register("plan", &outside);
    assert_eq!(plan["state_lower_bound"], 22);
    assert!(plan["minimum_states"].is_null());
    assert!(plan["minimum_bits"].is_null());
}

fn json_uint(n: &BigUint) -> Value {
    serde_json::from_str(&n.to_string()).unwrap()
}

#[test]
fn exact_pair_plan_covers_the_complete_horizon_range() {
    for m in 1..=2048 {
        let expected = (BigUint::one() << (m + 2)) - 2u32;
        let plan = register("plan", &spec(2 * m, 2));
        let expected_json = json_uint(&expected);
        for key in ["state_count", "state_lower_bound", "minimum_states"] {
            assert_eq!(plan[key], expected_json, "{key}, horizon {}", 2 * m);
        }
        for key in ["width_bits", "minimum_bits"] {
            assert_eq!(plan[key], m + 2, "{key}, horizon {}", 2 * m);
        }
        assert_eq!(plan["capacity_basis"], "exact");
    }
    assert!(theory::run("register", "plan", &spec(4098, 2)).is_err());
}

// This reference stores samples as individual booleans, newest first, and
// advances the countdown directly. It deliberately does not use packed shifts.
struct Samples {
    word: Vec<bool>,
    wait: usize,
    stride: usize,
}

impl Samples {
    fn step(&mut self, bit: bool) {
        if self.wait > 0 {
            self.wait -= 1;
        } else {
            self.word.pop();
            self.word.insert(0, bit);
            if self.word.iter().any(|b| *b != self.word[0]) {
                self.wait = self.stride - 1;
            }
        }
    }

    fn payload(&self) -> BigUint {
        if self.word.iter().all(|b| !b) {
            return BigUint::zero();
        }
        if self.word.iter().all(|b| *b) {
            return BigUint::one();
        }
        let mut word = BigUint::zero();
        for (i, bit) in self.word.iter().enumerate() {
            if *bit {
                word.set_bit(i as u64, true);
            }
        }
        (word - 1u32) * self.stride + self.wait + 2u32
    }

    fn answer(&self, age: usize, epsilon: &BigRational) -> Value {
        let value = if self.word[(age + self.wait) / self.stride] {
            BigRational::one() - epsilon
        } else {
            epsilon.clone()
        };
        json!({
            "numerator": json_uint(value.numer().magnitude()),
            "denominator": json_uint(value.denom().magnitude())
        })
    }
}

fn check_samples(state: &Value, samples: &Samples, ages: &[usize]) {
    assert_eq!(state["payload"], json_uint(&samples.payload()));
    let epsilon = rational(&state["epsilon"]);
    let bound = register("plan", state)["error_bound"].clone();
    for &age in ages {
        let answer = register("query", &json!({"state":state,"age":age}));
        assert_eq!(
            answer["value"],
            samples.answer(age, &epsilon),
            "age {age}, state {state}"
        );
        assert_eq!(answer["error_bound"], bound);
    }
}

#[test]
fn folded_large_dense_states_match_boolean_reference() {
    // Sample counts straddle 64- and 128-bit boundaries; stride 3 exercises
    // a non-power-of-two residue, and stride 129 covers a single stride.
    for (d, stride) in [
        (10, 2),
        (126, 2),
        (128, 2),
        (254, 2),
        (256, 2),
        (384, 3),
        (4096, 2),
        (129, 129),
        (129, 1),
    ] {
        let args = if stride == 129 {
            let power = BigUint::one() << stride;
            json!({"family":"folded","horizon":d,"stride":stride,"rho":"1/2",
                "epsilon":format!("{}/{}", &power - 1u32, &power * 2u32)})
        } else {
            spec(d, stride)
        };
        let start = register("start", &args);
        let mut state = start["state"].clone();
        let len = d / stride + 1;
        let count = ((BigUint::one() << len) - 2u32) * stride + 2u32;
        assert_eq!(start["plan"]["state_count"], json_uint(&count));
        let mut ages = vec![0, 1, d / 2, d.saturating_sub(1), d];
        for age in [63, 64, 65, 127, 128, 129, 255, 256, 257] {
            if age <= d {
                ages.push(age);
            }
        }
        ages.sort_unstable();
        ages.dedup();
        if d <= 256 {
            ages = (0..=d).collect();
        }

        // Include both constants and arbitrary valid mixed states at each
        // end of the countdown, including the first and last dense codes.
        let mut samples = Samples {
            word: vec![false; len],
            wait: 0,
            stride,
        };
        check_samples(&state, &samples, &ages);
        assert!(theory::run("register", "query", &json!({"state":state,"age":d + 1})).is_err());
        assert!(
            theory::run(
                "register",
                "query",
                &json!({"state":state,"age":1,"time":0})
            )
            .is_err()
        );
        for (word, wait) in [
            (vec![true; len], 0),
            ((0..len).map(|i| i % 7 < 3).collect(), 0),
            ((0..len).map(|i| i % 5 == 0).collect(), stride - 1),
            ((0..len).map(|i| i == 0).collect(), 0),
            ((0..len).map(|i| i != 0).collect(), stride - 1),
        ] {
            samples = Samples { word, wait, stride };
            state["payload"] = json_uint(&samples.payload());
            check_samples(&state, &samples, &ages);
            for bit in [true, false, true, true, false] {
                samples.step(bit);
                state = register("step", &json!({"state":state,"event":usize::from(bit)}))["state"]
                    .clone();
                check_samples(&state, &samples, &ages);
            }
        }
        for payload in [count.clone(), count + 1u32] {
            state["payload"] = json_uint(&payload);
            for op in ["step", "query"] {
                assert!(
                    theory::run("register", op, &json!({"state":state,"event":0,"age":0})).is_err(),
                    "{op}, horizon {d}"
                );
            }
        }
        state["payload"] = json!(-1);
        assert!(theory::run("register", "query", &json!({"state":state,"age":0})).is_err());
    }
}

#[test]
fn folded_large_batches_and_uniform_resets_match_steps() {
    for (d, stride) in [(130, 2), (384, 3), (4096, 2)] {
        let args = spec(d, stride);
        let epsilon = rational(&args["epsilon"]);
        let mut model = create_model_state("register", &args).unwrap();
        assert!(read_model_state(&model, Some(&json!(1))).is_err());
        let mut state = register("start", &args)["state"].clone();
        let mut reference = Samples {
            word: vec![false; d / stride + 1],
            wait: 0,
            stride,
        };
        for phase in 0usize..3 {
            let events: Vec<Value> = (0..(d + 2 * stride))
                .map(|i| {
                    let bit = match phase {
                        0 => (i * 13 + i / 7) % 19 < 9,
                        1 => true,
                        _ => false,
                    };
                    reference.step(bit);
                    json!(usize::from(bit))
                })
                .collect();
            // Compare each step at the smaller boundaries, and retain a fast
            // independent batch oracle at the maximum horizon.
            if d < 4096 {
                for event in &events {
                    state =
                        register("step", &json!({"state":state,"event":event}))["state"].clone();
                }
                assert_eq!(state["payload"], json_uint(&reference.payload()));
            }
            advance_model_state(&mut model, &events).unwrap();
            assert_eq!(
                BigUint::from_bytes_be(model.payload.as_bytes()),
                reference.payload(),
                "phase {phase}, horizon {d}"
            );
            if phase > 0 {
                assert_eq!(reference.payload(), BigUint::from(2 - phase));
            }
            for age in [0, 1, d / 2, d - 1, d] {
                let answer = read_model_state(&model, Some(&json!(age))).unwrap()["answer"].clone();
                assert_eq!(answer["value"], reference.answer(age, &epsilon));
            }
        }
    }
}

#[test]
fn exact_coarse_minima_and_stride_separation() {
    for d in 1..=12 {
        // For rho=1/2 the exact coarse band begins at 2*epsilon=1-2^-d.
        let eps = format!("{}/{}", (1u32 << d) - 1, 2u32 << d);
        let args = json!({"family":"folded","rho":"1/2","epsilon":eps,"horizon":d,"stride":d});
        let p = register("plan", &args);
        assert_eq!(p["minimum_states"], 2 * (d + 1));
        assert_eq!(p["minimum_bits"], p["width_bits"]);
    }
    assert_eq!(register("plan", &spec(3, 3))["minimum_states"], 8);
    assert_eq!(register("plan", &spec(3, 3))["minimum_bits"], 3);
    assert_eq!(register("plan", &spec(6, 3))["state_lower_bound"], 14);
    assert_eq!(register("plan", &spec(12, 3))["state_lower_bound"], 34);
}

fn risk(args: &Value) -> Value {
    theory::run("risk", "anytime_select", args).unwrap()
}
fn window(t: usize) -> Value {
    json!({"time":t, "weights":vec!["1/32";32], "delta":"1/20","drift":0,
        "observation_times":(t-31..=t).collect::<Vec<_>>(),
        "losses":[vec![0;32],vec![1;32],vec![1;32]]})
}
fn rational(v: &Value) -> BigRational {
    v.as_str().unwrap().parse().unwrap()
}

#[test]
fn calendar_and_observed_gaps() {
    for t in [32, 235, 236, 272, 1000, 100_000] {
        let mut args = window(t);
        let legacy = risk(&args);
        assert!(legacy.get("selection_certificate").is_none());
        assert_eq!(legacy["vacuous"], t >= 236);
        args["spending_scale"] = json!(1);
        let same = risk(&args);
        for key in [
            "failure_budget",
            "uncapped_excess_risk_bound_upper",
            "vacuous",
        ] {
            assert_eq!(same[key], legacy[key]);
        }
        args["spending_scale"] = json!(32);
        let scaled = risk(&args);
        let cert = &scaled["selection_certificate"];
        assert_eq!(
            rational(&scaled["failure_budget"]),
            BigRational::new(32.into(), (20 * (t + 31) * (t + 32)).into())
        );
        assert_eq!(scaled["next_mean_age"], "33/2");
        assert_eq!(cert["intervals"][0][0], "0");
        assert_eq!(cert["intervals"][1][1], "1");
        assert_eq!(cert["intervals"][0][1], scaled["confidence_radius_upper"]);
        args["losses"][1] = json!(vec!["1/2"; 32]);
        let half = risk(&args);
        let r = rational(&scaled["confidence_radius_upper"]);
        let zero = BigRational::from_integer(0.into());
        let lower = (BigRational::new(1.into(), 2.into()) - &r).max(zero.clone());
        assert_eq!(
            rational(&half["selection_certificate"]["excess_risk_bound_upper"]),
            (r - lower).max(zero)
        );
        if t <= 1000 {
            assert_eq!(scaled["vacuous"], false);
            assert_eq!(cert["excess_risk_bound_upper"], "0");
        }
        println!(
            "t={t} legacy={} scaled={} gap_half={} gap_one={}",
            legacy["uncapped_excess_risk_bound_upper"],
            scaled["uncapped_excess_risk_bound_upper"],
            half["selection_certificate"]["excess_risk_bound_upper"],
            cert["excess_risk_bound_upper"]
        );
    }
}

#[test]
fn certificate_uses_actual_choice_drift_and_distinct_competitors() {
    let mut args = window(236);
    args["spending_scale"] = json!(32);
    let mut tied = args.clone();
    tied["losses"] = json!(vec![vec!["1/2"; 32]; 3]);
    let ties = risk(&tied);
    assert_eq!(
        ties["selection_certificate"]["excess_risk_bound_upper"],
        ties["excess_risk_bound_upper"]
    );
    args["encoded_losses"] = json!([vec![1; 32], vec![0; 32], vec![1; 32]]);
    let reversed = risk(&args);
    assert_eq!(reversed["choice"], 1);
    assert_eq!(
        reversed["selection_certificate"]["excess_risk_bound_upper"],
        "1"
    );
    args.as_object_mut().unwrap().remove("encoded_losses");
    args["drift"] = json!("1/10");
    assert_eq!(risk(&args)["selection_certificate"]["vacuous"], true);
    args["losses"] = json!([vec![0; 32]]);
    assert_eq!(
        risk(&args)["selection_certificate"]["excess_risk_bound_upper"],
        "0"
    );
    for s in [
        json!(0),
        json!(100001),
        json!(true),
        json!("32"),
        json!(1.5),
    ] {
        args["spending_scale"] = s;
        assert!(theory::run("risk", "anytime_select", &args).is_err());
    }
}
