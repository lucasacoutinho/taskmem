//! Checks all 12 theory families and 67 operations against the machine contract and
//! the CPython 3.12 reference outputs in `tests/fixtures/theory_oracle.json`.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::OnceLock;

use num_bigint::BigInt;
use num_rational::BigRational;
use serde_json::{Value, json};
use taskmem::domain::StoreError;
use taskmem::math::theory::{
    self, INLINE_PAYLOAD_BYTES, MAX_EVENTS, ModelState, PyRandom, advance_model_state,
    allocate_sources, create_model_state, read_model_state,
};

fn repo() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn read_json(relative: &str) -> Value {
    let text = std::fs::read_to_string(repo().join(relative)).expect("contract file");
    serde_json::from_str(&text).expect("contract JSON")
}

#[derive(serde::Deserialize)]
struct TheoryOracle {
    operations: Vec<Value>,
    models: Vec<Value>,
}

fn oracle() -> &'static TheoryOracle {
    static ORACLE: OnceLock<TheoryOracle> = OnceLock::new();
    ORACLE.get_or_init(|| {
        let path = repo().join("tests/fixtures/theory_oracle.json");
        let bytes = std::fs::read(path).expect("read Python theory oracle");
        serde_json::from_slice(&bytes).expect("parse Python theory oracle")
    })
}

/// The contract reports backend "rust" where Python reports python or lean-*.
fn normalize_backend(value: &mut Value) {
    match value {
        Value::Object(map) => {
            for (key, item) in map.iter_mut() {
                if key == "backend" && item.is_string() {
                    *item = Value::String("rust".into());
                } else {
                    normalize_backend(item);
                }
            }
        }
        Value::Array(items) => items.iter_mut().for_each(normalize_backend),
        _ => {}
    }
}

/// Compare one Rust result with an oracle record holding `ok` or `error`.
/// Oracle errors other than ValueError (`error_type`) only require an error.
fn agrees(got: &Result<Value, StoreError>, expected: &Value) -> bool {
    match (got, expected.get("ok"), expected.get("error")) {
        (Ok(value), Some(want), _) => {
            let mut want = want.clone();
            normalize_backend(&mut want);
            *value == want
        }
        (Err(_), None, Some(_)) if expected.get("error_type").is_some() => true,
        (Err(error), None, Some(Value::String(message))) => error.message == *message,
        _ => false,
    }
}

fn describe(got: &Result<Value, StoreError>) -> String {
    let text = match got {
        Ok(value) => format!("ok {value}"),
        Err(error) => format!("error {:?}", error.message),
    };
    text.chars().take(500).collect()
}

fn run_case(case: &Value) -> Result<Value, StoreError> {
    theory::run(
        case["family"].as_str().expect("family"),
        case["operation"].as_str().expect("operation"),
        &case["arguments"],
    )
}

#[test]
fn inventory_matches_compatibility_contract() {
    let contract = read_json("assets/mcp-catalog.json");
    let expected = contract["theory_operations"]
        .as_object()
        .expect("theory_operations");
    assert_eq!(expected.len(), 12);
    let mut total = 0;
    for (family, operations) in theory::OPERATIONS {
        let want: Vec<&str> = expected[family]
            .as_array()
            .unwrap()
            .iter()
            .map(|v| v.as_str().unwrap())
            .collect();
        assert_eq!(operations.to_vec(), want, "{family}");
        total += operations.len();
    }
    assert_eq!(total, 67);
    let catalog = theory::catalog();
    assert_eq!(catalog["edition"], "0.8");
    assert_eq!(catalog["families"].as_array().unwrap().len(), 12);
    assert_eq!(catalog["operations"].as_object().unwrap().len(), 12);
    assert!(catalog["interface"].as_str().unwrap().starts_with('#'));
    assert_eq!(
        theory::BACKEND,
        read_json("tests/fixtures/contract.json")["backend"]["register_or_model_operation_with_backend"]
    );
}

#[test]
fn dispatcher_rejects_unknown_names_and_non_objects() {
    let err = theory::run("nope", "plan", &json!({})).unwrap_err();
    assert_eq!(
        err.message,
        "family must be one of register, machine, temporal, risk, evidence, planning, six_state, stochastic, \
         simplex, lazy_migration, probe_ordering, signed_views"
    );
    let err = theory::run("register", "plan", &json!([])).unwrap_err();
    assert_eq!(
        err.message,
        "supply an operation name and a JSON object of arguments"
    );
    let err = theory::run("machine", "fly", &json!({})).unwrap_err();
    assert_eq!(err.message, "unknown machine operation 'fly'");
    let err = theory::run("machine", "it's", &json!({})).unwrap_err();
    assert_eq!(err.message, "unknown machine operation \"it's\"");
    assert_eq!(err.class.category(), "invalid");
}

#[test]
fn golden_cases_match_python_oracle() {
    let mut failures = Vec::new();
    let cases = &oracle().operations;
    assert_eq!(cases.len(), 2_704);
    for case in cases {
        let got = run_case(case);
        if !agrees(&got, case) {
            failures.push(format!(
                "{}.{} args={}\n   got: {}\n  want: {}",
                case["family"].as_str().unwrap(),
                case["operation"].as_str().unwrap(),
                case["arguments"]
                    .to_string()
                    .chars()
                    .take(300)
                    .collect::<String>(),
                describe(&got),
                case.get("ok")
                    .map(|v| format!("ok {v}"))
                    .unwrap_or_else(|| format!("error {}", case["error"]))
                    .chars()
                    .take(500)
                    .collect::<String>(),
            ));
        }
    }
    for failure in failures.iter().take(20) {
        eprintln!("MISMATCH {failure}");
    }
    eprintln!(
        "golden: {} of {} oracle cases agree",
        cases.len() - failures.len(),
        cases.len()
    );
    assert!(failures.is_empty(), "{} golden mismatches", failures.len());
}

#[test]
fn every_operation_has_success_and_error_goldens() {
    let mut table: BTreeMap<(String, String), (usize, usize)> = BTreeMap::new();
    for case in &oracle().operations {
        let key = (
            case["family"].as_str().unwrap().to_string(),
            case["operation"].as_str().unwrap().to_string(),
        );
        let entry = table.entry(key).or_default();
        if case.get("ok").is_some() {
            entry.0 += 1
        } else {
            entry.1 += 1
        }
    }
    // `six_state.start` ignores its arguments, so only the dispatcher can reject it.
    let never_fails = [("six_state", "start")];
    let mut missing = Vec::new();
    for (family, operations) in theory::OPERATIONS {
        for operation in operations {
            let (ok, err) = table
                .get(&(family.to_string(), operation.to_string()))
                .copied()
                .unwrap_or_default();
            eprintln!("coverage {family}.{operation}: {ok} ok, {err} error");
            if ok == 0 || (err == 0 && !never_fails.contains(&(family, *operation))) {
                missing.push(format!("{family}.{operation} ({ok} ok, {err} error)"));
            }
        }
    }
    assert!(
        missing.is_empty(),
        "operations lacking success or error goldens: {missing:?}"
    );
}

// ---------------------------------------------------------------------------
// Machine-contract vectors.

#[test]
fn allocate_sources_contract_examples() {
    let examples = read_json("tests/fixtures/contract.json")["allocate_sources_examples"].clone();
    let candidates: Vec<(i64, usize, BigRational)> = examples["candidates"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| {
            (
                c[0].as_i64().unwrap(),
                c[1].as_u64().unwrap() as usize,
                BigRational::from_integer(BigInt::from(c[2].as_i64().unwrap())),
            )
        })
        .collect();
    for case in examples["cases"].as_array().unwrap() {
        let budget = case["budget"].as_u64().unwrap() as usize;
        let (sources, spent, benefit) = allocate_sources(&candidates, budget);
        let result = &case["result"];
        let want: Vec<i64> = result[0]
            .as_array()
            .unwrap()
            .iter()
            .map(|v| v.as_i64().unwrap())
            .collect();
        assert_eq!(sources, want, "budget {budget}");
        assert_eq!(spent as u64, result[1].as_u64().unwrap());
        assert_eq!(
            benefit,
            BigRational::from_integer(BigInt::from(result[2].as_i64().unwrap()))
        );
    }
    // Ties keep the cheaper plan, then the lexicographically smaller sources.
    let one = || BigRational::from_integer(BigInt::from(1));
    let (sources, spent, _) = allocate_sources(&[(5, 2, one()), (3, 2, one()), (9, 1, one())], 3);
    assert_eq!((sources, spent), (vec![3, 9], 3));
    assert_eq!(
        allocate_sources(&[], 10),
        (vec![], 0, BigRational::from_integer(BigInt::from(0)))
    );
}

/// Python `float.hex`.
fn float_hex(value: f64) -> String {
    if value == 0.0 {
        return if value.is_sign_negative() {
            "-0x0.0p+0".into()
        } else {
            "0x0.0p+0".into()
        };
    }
    let bits = value.to_bits();
    let sign = if value < 0.0 { "-" } else { "" };
    let exponent = ((bits >> 52) & 0x7ff) as i64;
    let mantissa = bits & ((1 << 52) - 1);
    let (lead, exp) = if exponent == 0 {
        (0, -1022)
    } else {
        (1, exponent - 1023)
    };
    let esign = if exp < 0 { '-' } else { '+' };
    format!("{sign}0x{lead}.{mantissa:013x}p{esign}{}", exp.abs())
}

#[test]
fn rng_vectors_match_cpython() {
    let vectors = read_json("tests/fixtures/contract.json")["rng_vectors"].clone();
    let vectors = vectors.as_object().unwrap();
    assert_eq!(vectors.len(), 3);
    for (seed, transcript) in vectors {
        let calls = transcript["calls"].as_array().unwrap();
        assert_eq!(calls[0]["call"], "seed");
        let mut rng = PyRandom::new(&seed.parse::<BigInt>().unwrap());
        for call in &calls[1..] {
            let arguments = call["arguments"].as_array().unwrap();
            match call["call"].as_str().unwrap() {
                "random" => assert_eq!(
                    float_hex(rng.random()),
                    call["result_hex"].as_str().unwrap(),
                    "seed {seed}"
                ),
                "randrange" => {
                    assert_eq!(
                        rng.randrange(arguments[0].as_u64().unwrap()),
                        call["result"].as_u64().unwrap(),
                        "seed {seed}"
                    )
                }
                "shuffle" => {
                    let mut items: Vec<u64> = arguments[0]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|v| v.as_u64().unwrap())
                        .collect();
                    rng.shuffle(&mut items);
                    let want: Vec<u64> = call["mutated_argument"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|v| v.as_u64().unwrap())
                        .collect();
                    assert_eq!(items, want, "seed {seed}");
                }
                other => panic!("unknown rng call {other}"),
            }
        }
    }
    assert_eq!(float_hex(0.5), "0x1.0000000000000p-1");
}

// ---------------------------------------------------------------------------
// Acquisition memo budget.

#[test]
fn evidence_memo_budget_never_changes_results() {
    assert_eq!(theory::EVIDENCE_MEMO_BUDGET_BYTES, 4 * 1024 * 1024);
    let mut checked = 0;
    for case in &oracle().operations {
        if case["family"] != "evidence" || case.get("ok").is_none() {
            continue;
        }
        let operation = case["operation"].as_str().unwrap();
        for budget in [0, 1, 256, 4096, theory::EVIDENCE_MEMO_BUDGET_BYTES] {
            let got = theory::run_evidence_with_memo_budget(operation, &case["arguments"], budget);
            assert!(
                agrees(&got, case),
                "evidence.{operation} with memo budget {budget}: {}",
                describe(&got)
            );
        }
        checked += 1;
    }
    assert!(checked > 0);
}

// ---------------------------------------------------------------------------
// Finite-model runtime against the reference model-store scenarios.

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn without_name(value: &Value) -> Value {
    let mut value = value.clone();
    if let Some(map) = value.as_object_mut() {
        map.remove("name");
        map.remove("created");
        map.remove("duplicate");
        map.remove("backend");
    }
    value
}

#[test]
fn model_runtime_matches_python_model_store() {
    assert_eq!(oracle().models.len(), 16);
    for scenario in &oracle().models {
        let family = scenario["family"].as_str().unwrap();
        let label = format!("{family} {}", scenario["spec"]);
        let created = create_model_state(family, &scenario["spec"]);
        if let Some(message) = scenario.get("create_error") {
            assert_eq!(
                created.unwrap_err().message,
                message.as_str().unwrap(),
                "{label}"
            );
            continue;
        }
        let mut state = created.unwrap_or_else(|e| panic!("{label}: {}", e.message));
        assert_eq!(state.config, scenario["config"], "{label}");
        assert_eq!(
            state.bits as u64,
            scenario["bits0"].as_u64().unwrap(),
            "{label}"
        );
        assert_eq!(
            hex(state.payload.as_bytes()),
            scenario["payload0"].as_str().unwrap(),
            "{label}"
        );
        let mut created_view = state.inspect();
        created_view["name"] = json!("m");
        created_view["created"] = json!(true);
        let mut want_created = scenario["create"].clone();
        want_created.as_object_mut().unwrap().remove("family");
        created_view.as_object_mut().unwrap().remove("family");
        assert_eq!(created_view, want_created, "{label}");

        let events = scenario["events"].as_array().unwrap();
        let half = events.len() / 2;
        let mut error = None;
        for event in &events[..half] {
            if let Err(e) = advance_model_state(&mut state, std::slice::from_ref(event)) {
                error = Some(e.message);
                break;
            }
        }
        if error.is_none() && half < events.len() {
            let before = state.clone();
            if let Err(e) = advance_model_state(&mut state, &events[half..]) {
                assert_eq!(state, before, "failed batch must not mutate: {label}");
                error = Some(e.message);
            }
        }
        assert_eq!(
            error.as_deref(),
            scenario.get("advance_error").and_then(Value::as_str),
            "{label}"
        );
        assert_eq!(
            state.bits as u64,
            scenario["bits"].as_u64().unwrap(),
            "{label}"
        );
        assert_eq!(
            hex(state.payload.as_bytes()),
            scenario["payload"].as_str().unwrap(),
            "{label}"
        );
        assert_eq!(
            state.version,
            scenario["version"].as_u64().unwrap(),
            "{label}"
        );
        assert_eq!(
            state.payload.is_inline(),
            state.payload.as_bytes().len() <= INLINE_PAYLOAD_BYTES
        );
        for read in scenario["reads"].as_array().unwrap() {
            let query = read["query"].clone();
            let got = read_model_state(&state, if query.is_null() { None } else { Some(&query) });
            match read.get("ok") {
                Some(want) => {
                    let mut got =
                        got.unwrap_or_else(|e| panic!("{label} read {query}: {}", e.message));
                    let mut want = without_name(want);
                    normalize_backend(&mut want);
                    normalize_backend(&mut got);
                    assert_eq!(without_name(&got), want, "{label} read {query}");
                }
                None => assert_eq!(
                    got.unwrap_err().message,
                    read["error"].as_str().unwrap(),
                    "{label} read {query}"
                ),
            }
        }
    }
}

fn register_spec(horizon: u32) -> Value {
    json!({"family": "full", "rho": "1/2", "epsilon": "1/1099511627776", "horizon": horizon})
}

#[test]
fn payload_is_inline_through_256_bits_and_heap_beyond() {
    let at = create_model_state("register", &register_spec(217)).unwrap();
    assert_eq!(at.bits, 256);
    assert!(at.payload.is_inline());
    assert_eq!(at.payload.as_bytes().len(), 32);
    let beyond = create_model_state("register", &register_spec(218)).unwrap();
    assert_eq!(beyond.bits, 257);
    assert!(!beyond.payload.is_inline());
    assert_eq!(beyond.payload.as_bytes().len(), 33);
}

#[test]
fn batches_of_one_and_100000_agree_and_oversized_batches_are_rejected() {
    for horizon in [217, 218] {
        let events: Vec<Value> = (0..MAX_EVENTS)
            .map(|i| json!(((i * 7) % 3 == 0) as u8))
            .collect();
        let mut batch = create_model_state("register", &register_spec(horizon)).unwrap();
        advance_model_state(&mut batch, &events).unwrap();
        let mut single = create_model_state("register", &register_spec(horizon)).unwrap();
        for event in &events {
            advance_model_state(&mut single, std::slice::from_ref(event)).unwrap();
        }
        assert_eq!(batch, single);
        assert_eq!(batch.version, MAX_EVENTS as u64);
        assert_eq!(
            read_model_state(&batch, Some(&json!(5))).unwrap(),
            read_model_state(&single, Some(&json!(5))).unwrap()
        );

        let before: ModelState = batch.clone();
        let too_many: Vec<Value> = vec![json!(1); MAX_EVENTS + 1];
        let error = advance_model_state(&mut batch, &too_many).unwrap_err();
        assert_eq!(error.message, "events must be a list of 1 to 100000 events");
        assert_eq!(batch, before);
        assert!(advance_model_state(&mut batch, &[]).is_err());
        assert_eq!(batch, before);
    }
}

#[test]
fn model_state_round_trips_through_stored_parts() {
    let mut state = create_model_state("register", &register_spec(218)).unwrap();
    advance_model_state(&mut state, &[json!(1), json!(0), json!(1)]).unwrap();
    let rebuilt = ModelState::from_parts(
        "register",
        state.config.clone(),
        state.bits,
        state.payload.as_bytes(),
        state.version,
    )
    .unwrap();
    assert_eq!(rebuilt, state);
    let mut wide = state.payload.as_bytes().to_vec();
    wide[0] |= 0x80; // bit 263 is outside a 257-bit payload
    assert!(
        ModelState::from_parts("register", state.config.clone(), state.bits, &wide, 3).is_err()
    );
    assert!(
        ModelState::from_parts("register", state.config.clone(), state.bits, &wide[1..], 3)
            .is_err()
    );
    assert!(create_model_state("unknown", &json!({})).is_err());
    assert_eq!(
        create_model_state("register", &json!([]))
            .unwrap_err()
            .message,
        "specification must be a JSON object"
    );
}

/// `six_state`, `overlap_register` and `lazy_migration` have no Python model
/// store, so their runtime is checked against the stateless theory operations:
/// after the same events, every model read equals the matching `run` read.
#[test]
fn derived_model_families_agree_with_stateless_operations() {
    fn same_answer(
        got: Result<Value, StoreError>,
        want: Result<Value, StoreError>,
        label: &str,
    ) -> usize {
        let got = got.map(|v| v["answer"].clone()).map_err(|e| e.message);
        let want = want.map_err(|e| e.message);
        assert_eq!(got, want, "{label}");
        usize::from(want.is_ok())
    }
    let mut oks = 0;
    let events: Vec<Value> = (0..40u32)
        .map(|i| json!(((i * 5 + i / 3) % 2) as u8))
        .collect();

    // six_state: state chained through `step`, read with elapsed = event count.
    let mut model = create_model_state("six_state", &json!({})).unwrap();
    let mut state = theory::run("six_state", "start", &json!({})).unwrap()["state"].clone();
    for (n, event) in events.iter().enumerate() {
        advance_model_state(&mut model, std::slice::from_ref(event)).unwrap();
        state = theory::run(
            "six_state",
            "step",
            &json!({"state": state, "symbol": event}),
        )
        .unwrap()["state"]
            .clone();
        for age in 0..=n.min(4) + 1 {
            let want = theory::run(
                "six_state",
                "read",
                &json!({"state": state, "age": age, "elapsed": n + 1}),
            );
            let got = read_model_state(&model, Some(&json!({"age": age})));
            oks += same_answer(
                got,
                want,
                &format!("six_state after {} events, age {age}", n + 1),
            );
        }
    }
    assert_eq!(model.bits, 3);
    assert!(read_model_state(&model, Some(&json!({"age": 0, "state": 1}))).is_err());

    // overlap_register: grid and suffix chained through `overlap_step`.
    let spec = json!({"rho": "1/2", "epsilon": "1/8", "horizon": 3});
    let mut model = create_model_state("overlap_register", &spec).unwrap();
    let start = theory::run("register", "overlap_start", &spec).unwrap();
    assert_eq!(u64::from(model.bits), start["width_bits"].as_u64().unwrap());
    let mut state = start["state"].clone();
    for (n, event) in events.iter().enumerate() {
        advance_model_state(&mut model, std::slice::from_ref(event)).unwrap();
        state = theory::run(
            "register",
            "overlap_step",
            &json!({"state": state, "event": event}),
        )
        .unwrap()["state"]
            .clone();
        for age in 0..=n.min(5) + 1 {
            let want = theory::run(
                "register",
                "overlap_query",
                &json!({"state": state, "age": age, "time": n + 1}),
            );
            let got = read_model_state(&model, Some(&json!(age)));
            oks += same_answer(
                got,
                want,
                &format!("overlap after {} events, age {age}", n + 1),
            );
        }
    }

    // lazy_migration: slots chained through `step`.
    let spec = json!({"rho": "2/3", "width": 6});
    let mut model = create_model_state("lazy_migration", &spec).unwrap();
    let mut state = theory::run("lazy_migration", "start", &spec).unwrap()["state"].clone();
    assert_eq!(model.bits, 6);
    for (n, event) in events.iter().enumerate() {
        advance_model_state(&mut model, std::slice::from_ref(event)).unwrap();
        state = theory::run(
            "lazy_migration",
            "step",
            &json!({"state": state, "event": event}),
        )
        .unwrap()["state"]
            .clone();
        for age in 0..=n.min(7) + 1 {
            let want = theory::run(
                "lazy_migration",
                "query",
                &json!({"state": state, "age": age}),
            );
            let got = read_model_state(&model, Some(&json!({"age": age})));
            oks += same_answer(
                got,
                want,
                &format!("lazy after {} events, age {age}", n + 1),
            );
        }
    }

    assert!(oks > 300, "only {oks} successful reads compared");

    // Batches equal single steps, and every state survives a stored round trip.
    for (family, spec) in [
        ("six_state", json!({})),
        (
            "overlap_register",
            json!({"rho": "1/2", "epsilon": "1/8", "horizon": 3}),
        ),
        ("lazy_migration", json!({"rho": "2/3", "width": 6})),
    ] {
        let mut single = create_model_state(family, &spec).unwrap();
        for event in &events {
            advance_model_state(&mut single, std::slice::from_ref(event)).unwrap();
        }
        let mut batch = create_model_state(family, &spec).unwrap();
        advance_model_state(&mut batch, &events).unwrap();
        assert_eq!(batch, single, "{family}");
        let before = batch.clone();
        let mut bad = events.clone();
        bad.push(json!(2));
        assert!(advance_model_state(&mut batch, &bad).is_err(), "{family}");
        assert_eq!(batch, before, "failed {family} batch must not mutate");
        let rebuilt = ModelState::from_parts(
            family,
            batch.config.clone(),
            batch.bits,
            batch.payload.as_bytes(),
            batch.version,
        )
        .unwrap();
        assert_eq!(rebuilt, batch, "{family}");
        assert_eq!(batch.inspect()["encoding"], "packed-bits");
    }
}

/// Every packed family advances a full `MAX_EVENTS` batch on a thread with a
/// 256 KiB stack, so stack use cannot grow with the batch length, and the batch
/// equals the same events applied one at a time.
#[test]
fn full_batches_run_on_a_small_stack_for_every_packed_family() {
    let machine = json!({
        "alphabet": ["a", "b"],
        "old": {"initial": 0, "transitions": [[1, 0], [1, 1]], "outputs": [0, 1]},
        "candidates": [
            {"initial": 0, "transitions": [[1, 0], [1, 1]], "outputs": [0, 1]},
            {"initial": 0, "transitions": [[0, 1], [1, 0]], "outputs": [0, 1]}
        ]
    });
    let cases = [
        ("machine", machine, ["a", "b"].map(|s| json!(s))),
        ("six_state", json!({}), [json!(0), json!(1)]),
        (
            "overlap_register",
            json!({"rho": "1/2", "epsilon": "1/8", "horizon": 3}),
            [json!(0), json!(1)],
        ),
        (
            "lazy_migration",
            json!({"rho": "2/3", "width": 6}),
            [json!(0), json!(1)],
        ),
        ("register", register_spec(218), [json!(0), json!(1)]),
    ];
    for (family, spec, symbols) in cases {
        let worker = std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(move || {
                let events: Vec<Value> = (0..MAX_EVENTS)
                    .map(|i| symbols[(i * 7 + i / 5) % 2].clone())
                    .collect();
                let mut batch = create_model_state(family, &spec).unwrap();
                advance_model_state(&mut batch, &events).unwrap();
                let mut single = create_model_state(family, &spec).unwrap();
                for event in &events {
                    advance_model_state(&mut single, std::slice::from_ref(event)).unwrap();
                }
                assert_eq!(batch, single, "{family}");
                assert_eq!(batch.version, MAX_EVENTS as u64, "{family}");
            })
            .unwrap();
        worker
            .join()
            .unwrap_or_else(|_| panic!("{family} batch failed on a 256 KiB stack"));
    }
}
