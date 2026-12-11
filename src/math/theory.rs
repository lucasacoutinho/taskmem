//! Finite theory operations (port of `taskmem/theory.py` and its family modules).
//!
//! Every operation takes a JSON object of arguments and returns JSON with the
//! same shape, exact rational strings and domain errors as the Python oracle.

use num_bigint::BigInt;
use num_rational::BigRational;
use serde_json::{Value, json};

use crate::domain::{StoreError, StoreResult};

pub(crate) mod num;

mod evidence;
mod lazy_migration;
mod planning;
mod probe_ordering;
mod risk;
mod rng;
mod signed_views;
mod simplex;
mod six_state;
mod stochastic;

mod models;

pub use models::{
    INLINE_PAYLOAD_BYTES, MAX_EVENTS, MAX_VERSION, ModelKind, ModelState, Payload,
    advance_model_state, create_model_state, read_model_state,
};
pub use rng::PyRandom;

/// Backend label reported by Rust theory and model operations.
pub const BACKEND: &str = "rust";

pub const EDITION: &str = "0.8";

pub const FAMILIES: [&str; 12] = [
    "register",
    "machine",
    "temporal",
    "risk",
    "evidence",
    "planning",
    "six_state",
    "stochastic",
    "simplex",
    "lazy_migration",
    "probe_ordering",
    "signed_views",
];

pub const OPERATIONS: [(&str, &[&str]); 12] = [
    (
        "register",
        &[
            "plan",
            "start",
            "step",
            "query",
            "indexed",
            "resolution",
            "overlap_start",
            "overlap_step",
            "overlap_query",
        ],
    ),
    (
        "machine",
        &[
            "present",
            "quotient",
            "monoid",
            "effect",
            "compose",
            "cover_verify",
            "cover_synthesize",
            "window",
            "static_migration",
            "plan",
            "start",
            "step",
            "decode",
        ],
    ),
    (
        "temporal",
        &[
            "realize",
            "step",
            "hankel",
            "inverse_approx",
            "affine",
            "chunk_error",
            "markov",
        ],
    ),
    (
        "risk",
        &[
            "quantize",
            "select",
            "allocation",
            "moments",
            "drifting_aggregate",
            "anytime_select",
        ],
    ),
    (
        "evidence",
        &[
            "decision",
            "acquire",
            "refine",
            "robust_reader",
            "log_loss",
            "frontier",
            "source_cover",
            "tolerance",
            "decision_bound",
        ],
    ),
    ("planning", &["joint_plans", "rate_allocation"]),
    ("six_state", &["start", "step", "encode", "read"]),
    ("stochastic", &["sampler_risk", "uniform_age_lower_bound"]),
    ("simplex", &["masses", "unrank", "coordinates", "encode"]),
    (
        "lazy_migration",
        &["start", "step", "widen", "query", "bound"],
    ),
    ("probe_ordering", &["plan"]),
    (
        "signed_views",
        &["add", "select", "project", "join", "join_delta"],
    ),
];

const LEAN_MODULES: &[&str] = &[
    "Binary",
    "BinaryPacking",
    "Capacity",
    "ClocklessCapacity",
    "Concentration",
    "Demand",
    "Evidence",
    "Hankel",
    "IndexedRecall",
    "LogLoss",
    "Migration",
    "ObservableWindow",
    "OnlineMigration",
    "Prototypes",
    "RecallSelection",
    "Register",
    "ScopedInterpretation",
    "ScopedProfile",
    "Similarities",
    "SparseRegister",
    "StableCover",
    "StrideCapacity",
    "Sufficiency",
    "TaskStatus",
];

const MANUSCRIPT_LEAN_MODULES: &[&str] = &[
    "AdaptiveAddress",
    "AddressCube",
    "AggregateCertificates",
    "AnytimeDemand",
    "AnytimeSelection",
    "BinaryStrideCount",
    "CenteredMoments",
    "ClocklessFibers",
    "ConditionalEntropy",
    "ConditionalHoeffding",
    "DyadicEntropy",
    "EditedRevision",
    "EntropyWindowConverse",
    "FoldedSampler",
    "FullPairFibers",
    "GridAccuracy",
    "HistoryEntropyChain",
    "LazyMigration",
    "OverlapCapacityUpper",
    "OverlapPacking",
    "OverlappingCapacity",
    "PrefixEntropy",
    "PrefixEntropyEndpoints",
    "PrefixEntropyIncrement",
    "ProbeOrdering",
    "RiskNumerics",
    "SamplerConditionalVariance",
    "SelectionCertificate",
    "SignedViews",
    "SimplexMassBound",
    "SimplexQuantization",
    "SimplexRank",
    "SimplexTotalVariation",
    "SingleGeneratorAllWidths",
    "SixState",
    "SixStateExact",
    "SixStateMinimum",
    "StationaryInfiniteMMSE",
    "StationaryLaw",
    "StationaryProductLaw",
    "StationarySampling",
    "StochasticConverseRisk",
    "StochasticRecall",
    "StrideFibers",
    "TaylorCertificate",
    "TwoGeneratorCapacity",
];

const INTERFACE: &str = include_str!("../../docs/operations.md");

/// The static theory catalog (`taskmem theory catalog`).
pub fn catalog() -> Value {
    let operations: serde_json::Map<String, Value> = OPERATIONS
        .iter()
        .map(|(family, ops)| ((*family).to_string(), json!(ops)))
        .collect();
    json!({
        "edition": EDITION,
        "families": FAMILIES,
        "operations": operations,
        "lean_modules": LEAN_MODULES,
        "manuscript_lean_modules": MANUSCRIPT_LEAN_MODULES,
        "interface": INTERFACE,
    })
}

fn operations_of(family: &str) -> Option<&'static [&'static str]> {
    OPERATIONS
        .iter()
        .find(|(f, _)| *f == family)
        .map(|(_, ops)| *ops)
}

/// Evaluate one finite theory operation (`taskmem.theory.run`).
pub fn run(family: &str, operation: &str, arguments: &Value) -> StoreResult<Value> {
    let Some(ops) = operations_of(family) else {
        return Err(StoreError::invalid(format!(
            "family must be one of {}",
            FAMILIES.join(", ")
        )));
    };
    if !arguments.is_object() {
        return Err(StoreError::invalid(
            "supply an operation name and a JSON object of arguments",
        ));
    }
    if !ops.contains(&operation) {
        return Err(StoreError::invalid(format!(
            "unknown {family} operation {}",
            num::py_repr_str(operation)
        )));
    }
    dispatch(family, operation, arguments).map_err(|mut error| {
        if let Some(key) = error.message.strip_prefix(num::MISSING_FIELD) {
            error.message = format!("{family}.{operation} needs field {key}");
        }
        error
    })
}

fn dispatch(family: &str, operation: &str, arguments: &Value) -> StoreResult<Value> {
    match family {
        "register" => crate::math::register::run(operation, arguments),
        "machine" => crate::math::machine::run(operation, arguments),
        "temporal" => crate::math::temporal::run(operation, arguments),
        "risk" => risk::run(operation, arguments),
        "evidence" => evidence::run(operation, arguments),
        "planning" => planning::run(operation, arguments),
        "six_state" => six_state::run(operation, arguments),
        "stochastic" => stochastic::run(operation, arguments),
        "simplex" => simplex::run(operation, arguments),
        "lazy_migration" => lazy_migration::run(operation, arguments),
        "probe_ordering" => probe_ordering::run(operation, arguments),
        "signed_views" => signed_views::run(operation, arguments),
        _ => unreachable!("family checked above"),
    }
}

/// Exact kernels that the Lean manuscript exports for the proof correspondence target.
/// They are the functions the theory operations call, not copies.
#[doc(hidden)]
pub mod kernels {
    use num_bigint::BigUint;
    use num_rational::BigRational;
    use serde_json::Value;

    use crate::domain::StoreResult;

    /// `simplex_quantization.rank_composition`: zero-based lexicographic rank of a
    /// weak composition, with the reference argument checks.
    pub fn rank_composition(counts: &Value) -> StoreResult<BigUint> {
        super::simplex::rank_counts(counts)
    }

    /// `risk._root_upper`: least multiple of `2^-40` whose square is at least `value >= 0`.
    pub fn root_upper(value: &BigRational) -> StoreResult<BigRational> {
        super::risk::root_upper(value)
    }

    /// `risk._log_upper`: rational upper bound for `ln(value)` on `value >= 1`.
    pub fn log_upper(value: &BigRational) -> StoreResult<BigRational> {
        super::risk::log_upper(value)
    }
}

/// `run` for `evidence` with an explicit acquisition-memo byte budget, so tests
/// can show that results do not depend on memoization.
#[doc(hidden)]
pub fn run_evidence_with_memo_budget(
    operation: &str,
    arguments: &Value,
    budget_bytes: usize,
) -> StoreResult<Value> {
    if !arguments.is_object() {
        return Err(StoreError::invalid(
            "supply an operation name and a JSON object of arguments",
        ));
    }
    evidence::run_with_memo_budget(operation, arguments, budget_bytes).map_err(|mut error| {
        if let Some(key) = error.message.strip_prefix(num::MISSING_FIELD) {
            error.message = format!("evidence.{operation} needs field {key}");
        }
        error
    })
}

/// Default per-request byte budget of the acquisition-planning memo.
pub const EVIDENCE_MEMO_BUDGET_BYTES: usize = evidence::MEMO_BUDGET_BYTES;

/// Whole-source allocation for a bounded window of labelled recall demands
/// (`taskmem.demand.allocate_sources`).
///
/// Each candidate is `(sequence, rendered_cost, weight)`. Maximizes covered
/// weight, then minimizes spent characters, then the sorted source sequence.
pub fn allocate_sources(
    candidates: &[(i64, usize, BigRational)],
    budget: usize,
) -> (Vec<i64>, usize, BigRational) {
    use std::collections::BTreeMap;
    let mut sorted: Vec<&(i64, usize, BigRational)> = candidates.iter().collect();
    sorted.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)));
    let zero = BigRational::from_integer(BigInt::from(0));
    let mut plans: BTreeMap<usize, (BigRational, Vec<i64>)> =
        BTreeMap::from([(0, (zero, Vec::new()))]);
    for (seq, cost, weight) in sorted {
        let mut updated = plans.clone();
        for (spent, (benefit, sources)) in &plans {
            let new_cost = spent + cost;
            if new_cost > budget {
                continue;
            }
            let benefit = benefit + weight;
            let mut chosen = sources.clone();
            chosen.push(*seq);
            let better = match updated.get(&new_cost) {
                None => true,
                Some((prev_benefit, prev_sources)) => {
                    benefit > *prev_benefit || (benefit == *prev_benefit && chosen < *prev_sources)
                }
            };
            if better {
                updated.insert(new_cost, (benefit, chosen));
            }
        }
        plans = BTreeMap::new();
        let mut best: Option<BigRational> = None;
        for (spent, plan) in updated {
            if best.as_ref().is_none_or(|b| plan.0 > *b) {
                best = Some(plan.0.clone());
                plans.insert(spent, plan);
            }
        }
    }
    let (&spent, (benefit, sources)) = plans
        .iter()
        .next_back()
        .expect("the empty plan is retained");
    (sources.clone(), spent, benefit.clone())
}
