# Finite theory API (v0.8)

`taskmem.theory.run(family, operation, arguments)` evaluates the supplied finite model and returns JSON-compatible data. `theory.catalog()` returns this interface, the family names, and the exported Lean module names. At the command line use `taskmem theory FAMILY OPERATION 'JSON'` or replace the JSON argument with `--file PATH` or `--stdin`. MCP exposes `theory_catalog` and `theory_run(family, operation, arguments)`. Invalid inputs and unsupported sizes raise `ValueError`. An exhausted search limit is not a proof of infeasibility. None of these stateless calls changes stored memory.

Except for evidence, rational inputs are JSON integers or decimal/fraction strings such as `"0.25"` and `"1/4"`, not JSON floating-point numbers. Temporal, risk and planning return rational strings. Register readouts and bounds use `{ "numerator": n, "denominator": d }`. Evidence accepts finite numeric JSON values and rational strings and returns rational strings except for log-loss calculations. Numerical roots, logarithms, entropy, and continuous rate allocation use binary64 and are not outward-rounded certificates. Input and output limits can reject large exact calculations. Consult the implementation when approaching a bound.

## Register

The binary recurrence starts at zero. Every family uses a zero-bit constant decoder when epsilon is at least one half. `plan` and `start` take `family` (`full`, `stride`, `phase`), `rho` in `(0,1)`, nonnegative `epsilon`, integer `horizon`, and for sampled families positive integer `stride` dividing `horizon`. `plan` reports whether the construction meets tolerance, its payload width and, only where established, an exact minimum. `start` requires a constructible plan and returns `state`. `step` takes `state`, binary `event`, and the truthful sequential post-update integer `time`. `query` takes `state`, current `time`, and `age <= min(time, horizon)`. Time may be omitted for full and stored-phase machines, and for the zero-bit case. With no elapsed time supplied, the caller ensures the requested age exists. Preserve the returned state after each step. `stride` uses the public clock. Nonzero-width `phase` stores phase and checks it against time. For `epsilon >= 1/2`, all three use zero payload bits and constant midpoint readout. Horizon and width are capped at 4096 bits, with further rational-computation limits.

Other operations:

- With `family: "similarities"`, supply integer `symbols >= 2`, `horizon`, rational `rho`, `epsilon`, positive `diameter` and `separation <= diameter`. `plan` returns conditional capacity bounds. For positive tolerance, `start` constructs the upper-bound register. `step` accepts a zero-based symbol and `query` returns the retained transformations in chronological order to apply to the public initial point, together with the metric error bound. Short startup words have distinct codes. Optional elapsed `time` checks reachability and certifies exact startup queries. To evaluate rational interval maps directly, add an `initial` point in `[0,diameter]` and one `{"sign":1,"offset":"0"}` record per symbol (up to 128). Each map sends `x` to `sign*rho*x+offset`; TaskMem checks invariance and separation. An interval query also returns the exact rational value of the truncated composition. The optional native kernel computes `lean-word-push` and `lean-word-read`. Its Lean refinement connects chronological application of the decoded symbols to the metric error bound for every valid history. Python evaluates the optional rational interval maps.
- `indexed` takes integers `n` (1–4096) and `bits` (0–4096). Exact codebook enumeration is available only for `n <= 4`, while the Fano inversion is numerical and assumption-dependent.
- `resolution` takes `rho`, integer `width`, and nonnegative `age_probabilities` summing to one. It reports the suffix-register error bound, not general optimality.

## Machine

A machine is `{"initial":0,"transitions":[[...],...],"outputs":[...]}`. Each transition row has one zero-based destination per event in `alphabet`, a unique nonempty list of strings. Machine operations require exactly the fields shown below. Machines have at most 128 states and alphabets 32 events. Public transition tables and codebooks are not counted as persistent bits.

- `present`, `quotient`, `monoid`: `alphabet`, `machine`. They calculate current-output classes, reachable future-output quotient, and transition monoid. Monoid enumeration is limited to 8 quotient states, 8 events, and 256 effects.
- `effect`: `alphabet`, `machine`, `events`. `compose`: `left`, `right` from compatible effects, in processing order.
- `plan`: `alphabet`, `old`, `candidates` (up to 8). It constructs a joint reachable-fiber codebook. `start` takes `plan`, `step` takes `plan`, `state`, `event`, and `decode` takes `plan`, `state`, zero-based `candidate`. The product and reachable-state searches have explicit resource limits.
- `window`: `alphabet`, `initial`, `edges`, `depth`. `initial` is an alphabet index and `edges` is a square boolean adjacency matrix indexed by alphabet positions, with an initial self-loop. `depth` is 0–16 and reachable windows are limited to 128 states. A disabled input leaves the state unchanged.
- `cover_verify` / `cover_synthesize`: `alphabet`, `world`, `answers`, `acceptable`, and respectively `cover` or `max_cells`. `answers[q]` lists candidate JSON values. `acceptable[state][q]` lists accepted answer indices. A cover is `{initial, transitions, cells}`, with cells listing world-state indices. Synthesis is limited to four world states, four cells and eight events. It can use overlapping cells.
- `static_migration`: `samples`, a list of at most 4096 `[old,new]` JSON pairs. The resulting codebook covers these pairs only.

## Temporal

- `realize`: `kind` is `sum`, `exponential` (`rates`, `gains`), `window` (integer `width` up to 32), `recurrence` (`initial`, `coefficients` in oldest-to-newest order), or `inverse_age` (declares no finite realization). Vectors have at most 32 entries.
- `step`: `initial`, `coefficients`, `state`, `input`. The first three vectors must have equal dimensions. Feed back its returned state.
- `hankel`: `samples`, `size` (1–64), with at least `2*size-1` samples. Finite section rank does not determine infinite rank.
- `inverse_approx`: `horizon` (1–512), `modes` (1–32), nonnegative `input_bound`. Reports the finite-horizon approximation and bound.
- `affine`: `first_matrix`, `first_offset`, `second_matrix`, `second_offset`. Dimensions must compose. `chunk_error`: nonnegative `first_error`, `second_error`, `second_lipschitz`, optional `recompression`.
- `markov`: row-stochastic matrices `first`, `second`, `first_approx`, `second_approx`, with matching exact/approximate shapes and composable dimensions. Reports total-variation contraction and error bound.

Temporal inputs admit up to 256 bits per rational component. Returned state and model vectors admit up to 4096 bits per component. Arithmetic work limits also apply.

## Demand risk and allocation

Risk `losses` matrices are candidates by observations, values in `[0,1]`. `weights` are nonnegative, normalized, and match the observation count. `representative_losses` is candidates by representative tasks. Values have numerator and denominator magnitude at most `10^9`.

- `quantize`: `losses`, `representative_losses`, `weights`, integer `k`. Exhaustively minimizes finite-pool task-loss distortion subject to a two-million-work limit.
- `select`: `losses`, `weights`, optional `representative_losses`, `assignments` (one representative index per observation), and `distribution_set` (normalized alternative weights). For the conditional drift bound supply `delta` in `(0,1)`, nonnegative integer `observation_ages`, and nonnegative `drift`. Optional `optimization_error`, `encoded_masses`, and `location_error` (the last requires encoded masses). Sampling, drift, bounded loss, and finite-family assumptions are not inferred from data.
- `allocation`: `streams` with `rho` and `age_weights`, integer `total_bits`, optional `controller_bits` and `demand_bits`. Joint age weights across streams sum to one. At most 12 streams and 32 remaining history bits. It optimizes the stated independent-stream surrogate.
- `moments`: `points`, `weights`, integer `groups`. Weights are nonnegative, total and each group positive. Optional `lipschitz` and `smoothness` add conditional bounds.
- `drifting_aggregate`: normalized `weights`, matching nonnegative integer `observation_ages`, nonnegative `drift` and `variance_bound`. Optional `expected_distortion` and `lipschitz`.

For `select`, optional `encoded_masses` and `encoded_losses` give the distribution actually used to choose the design. The location-error allowance must cover the supplied representative loss changes. Fields ending in `_upper` give exact rational upper bounds for the corresponding risk, confidence or RMSE expression under the declared assumptions. They use an upward-rounded square root and a rational majorant of the logarithm. Fields ending in `_approx` are binary64.

## Evidence and decisions

`decision`, `acquire`, `refine`, and `log_loss` use `worlds`: 1–128 objects with nonnegative normalized `weight`, scalar `target`, optional scalar `query`, and `sources` mapping at most 12 shared source IDs to scalar observations. Scalars are null, boolean, integer, or string. Optional `actions` supply `{id, losses:[{target,loss},...]}` with one nonnegative loss per target. Default actions are targets with zero-one loss. `loss_unit` is optional. `query` and `observed` condition on a supported event.

- `decision` optionally takes `source_ids`. It groups worlds by those observations and computes Bayes actions and risk.
- `refine` reports compatible answers and posterior under the supplied observations. The singleton answer certificate considers all compatible worlds, including zero-weight worlds. Set `allow_inconsistent` to distinguish incompatible observations from zero-probability observations.
- `acquire` takes `sources:[{id,cost,budget},...]` (at most 10, unobserved, distinct), plus integer `budget` up to 100. Per-source `budget` is positive integer consumption. `cost` adds to expected decision loss. It enumerates adaptive branches and may stop. Fix `query` when positive-mass worlds contain multiple queries.
- `log_loss` takes `stages:{history,admitted,evidence,context}` as nested source-ID lists. Optional `reader` is a list of `{context, probabilities:[{target,probability},...]}` entries. Every supported context and target needs a normalized distribution. A zero reader probability for a supported target raises an error.
- `frontier` takes one binary `tree` or an array of disjoint roots `trees` under a shared budget whose unique-ID nodes have nonnegative integer `cost`, nonnegative `loss`, and zero or two `children`. Integer `budget <= 500`, at most 128 nodes. It errors when no frontier is feasible.
- `source_cover` accepts `sources` with `id,cost,required?`, `views` with `id,sources,loss,cost?`, a `budget`, optional view-ID conflict pairs and `allow_overlap`. It minimizes additive view loss under the budget, charging the union of source IDs once.
- `robust_reader` accepts normalized probability-vector `vertices` over a common target order, `actions` with a scalar `id` and matching vector of `losses`, nonnegative `tolerance` and optional selected `action`. It reports exact worst-case regret and a witness vertex for each action. The certificate assumes the true full-history posterior belongs to their convex hull.
- `tolerance` takes at most 16 `{id,cost,error_bound}` `groups` and nonnegative `tolerance`. Additive residual bounds and exact removal on read are assumptions.
- `decision_bound` takes nonnegative `reward_max`, `reward_error`, `transition_tv <= 1`, and either integer `horizon <= 1000000` or `discount` in `[0,1)`. Its bound assumes uniform errors, common actions, and a causal recursive abstraction.
  For exact finite-horizon evaluation, supply `process` and `abstract`, each with `rewards[state][action]` and `transitions[state][action][next_state]`, plus a `state_map` from each process state to an abstract state and a `horizon`. Each probability row sums to one and rewards are nonnegative. The two models share actions. TaskMem derives the maximum reward error and successor total variation, solves both finite-horizon Bellman recurrences, and evaluates the abstract policy on the original process. Results include the chronological policies, per-state values, worst regret, a witness state, and the theoretical bound. This mode supports 1–24 states per model, 1–12 actions and 0–32 steps. Reduced input numerators fit in 128 bits and their denominators have a common multiple of at most 96 bits.

## Joint plans and exponential rate allocation

`joint_plans` takes `views:[{id,storage,construction}]`, `queries:[{id,mass,plans:[{id,views,loss,read,branches}]}]`, `budgets:{storage,construction,read,context}`, and optional boolean `deterministic` (default false). All costs, masses, losses and branch context usages are nonnegative. Masses sum exactly to one. IDs are unique within their respective catalogues, plan view IDs must exist, and every plan has at least one branch. Each branch must fit the context cap. A zero-view fallback is recommended. Absent or unaffordable plans can yield `{"feasible":false}`. View costs are charged once, and read is capped in expectation across query masses. Randomized whole-plan probabilities are optimized exactly over the supplied catalogue. Deterministic enumeration has a 200,000-combination limit. Limits are 10 views, 16 queries, 32 plans per query and 32 branches per plan. It does not model shared construction dependencies, maintenance, or temporary migration space.

`rate_allocation` takes `components:[{weight,amplitude}]`, nonnegative `budget`, and optional boolean `integer` (default false). It minimizes the assumed bound `sum(weight*amplitude*2**(-rate))`. Integer budget is at most 4096 and yields exact rational error. Continuous budget is at most 100000 and uses binary64 water filling, with each positive coefficient in `[1e-200,1e200]`. Zero-weight components receive no rate. This exponential model is an assumption, not a guarantee about summaries.

## Runnable examples

The following runs one call per family and a persistent-register lifecycle in memory, without creating a database file:

```python
from taskmem.theory import run
from taskmem.core import MemoryStore
from taskmem.demand import allocate_sources

reg = {"family":"full", "rho":"1/2", "epsilon":"1/8", "horizon":2}
state = run("register", "start", reg)["state"]
state = run("register", "step", {"state":state, "event":1, "time":1})["state"]
print(run("register", "query", {"state":state, "time":1, "age":0}))

machine = {"initial":0, "transitions":[[1,0],[1,1]], "outputs":[0,1]}
print(run("machine", "quotient", {"alphabet":["a","b"], "machine":machine}))
print(run("temporal", "realize", {"kind":"exponential", "rates":["1/2"], "gains":[1]}))
print(run("risk", "select", {"losses":[[0,1],[1,0]], "weights":["1/2","1/2"]}))
worlds = [{"weight":"1/2", "target":0, "sources":{"s":0}},
          {"weight":"1/2", "target":1, "sources":{"s":1}}]
print(run("evidence", "decision", {"worlds":worlds, "source_ids":["s"]}))
plans = {"views":[], "queries":[{"id":"q", "mass":1, "plans":[
    {"id":"fallback", "views":[], "loss":10, "read":0, "branches":[1]},
    {"id":"full", "views":[], "loss":0, "read":10, "branches":[1]}]}],
    "budgets":{"storage":0, "construction":0, "read":5, "context":1}}
print(run("planning", "joint_plans", plans))  # loss 5, each plan probability 1/2
print(run("planning", "rate_allocation", {"components":[{"weight":4,"amplitude":1},
      {"weight":1,"amplitude":1}], "budget":4, "integer":True}))
with MemoryStore(":memory:", namespace="example") as store:
    print(store.model_create("history", "register", reg))
    print(store.model_advance("history", 0, 1))
    print(store.model_read("history", 0))
    print(store.model_list(limit=16, after=""))
    store.note("active", kind="fact", key="status")
    print(store.read_fact("status", budget_chars=20))
print(allocate_sources([(1, 10, 2), (2, 5, 1)], budget=10))
```

For a durable model, use a file path and reopen the same database and namespace. The CLI supports `model-create NAME FAMILY 'SPECIFICATION_JSON'`, `model-advance NAME EXPECTED_VERSION 'EVENT_JSON'`, `model-advance-batch NAME EXPECTED_VERSION 'EVENTS_JSON'`, and `model-read NAME [QUERY]`. The Python and MCP operations use the corresponding underscore names.

- **Create and read.** The model name identifies an immutable specification. Creating it again with the same specification returns the current version. Register creation takes the `start` arguments, and its query is an age. Machine creation takes the `plan` arguments, and its query is a candidate index.
- **Advance and retry.** A single advance increments the version by one. A batch accepts 1 to 100,000 events in order and commits once, advancing the version by the event count. An invalid event leaves the model at its previous version. Retrying the last committed operation with the same expected version and inputs returns `duplicate: true`. The retry receipt distinguishes a single event from a one-event batch. Other stale requests fail.
- **Inspect and list.** Inspection reports the payload size in bits and bytes and the catalogue size in bytes. The version clock, receipt, and storage metadata take additional space. CLI `model-list --limit N --after CURSOR` and Python or MCP `model_list(limit=16, after="")` page names in order up to 128 at a time. Each entry gives the name, family, payload bits, and version. `next_after` is the continuation cursor or null. `wake` includes the first page as `available_models` when streams exist.
- **Temporal models.** Create with the `temporal.realize` arguments for a finite kernel. Events are exact integers or rationals. Omit the query to read the current output and dimension. SQLite stores the rational vector as UTF-8 JSON, and the reported size counts its encoded bytes at the current version. An infinite inverse-age kernel requires a caller-chosen finite approximation. The arithmetic and work limits for `temporal.step` apply to each event before the update commits.

**Storage and backups.** Schema 4 stores eligible register and machine payloads of up to 256 bits in per-namespace `.tmreg` files on systems with POSIX file locking and positional I/O. In-memory stores, temporal models, and wider models use SQLite. Existing eligible streams move to the arena on their first advance. Open with `MemoryStore(path, use_register_arena=False)` to keep new and existing SQLite-backed streams in SQLite. Previously allocated streams continue to use their arena. Single arena writes flush once per event. Batch writes flush the final state once for the whole batch.

Stop older clients before upgrading. To back up or restore, keep writers stopped while capturing the SQLite backup and matching `<db_path>.sidecars` directory. The `.tmreg` files hold authoritative state. A reader can recover from one damaged slot using the other valid slot. If both slots are unreadable, restore the matching backup.

## Existing source memory and Lean project

`MemoryStore.wake`, `recall`, `zoom`, `note`, `nap`, `merge`, and `learn_recall` manage source evidence and feedback. They do not call the finite optimization API. `demand.allocate_sources(candidates,budget)` is the separate whole-source character-budget allocator. `wake`, `recall` and `learn_recall` accept `demand_decay` and `demand_context`. The defaults give each of the most recent 32 labels equal weight. A rational decay discounts by observed label age. The context `previous_source` uses completed transitions from the last verified source with unconditional fallback. Scoped `profile` and `interpret` use the native Lean profile executable when installed. `scoped.select_recall` falls back to Python if the executable is absent, whereas scoped interpretation requires the executable. `MemoryStore.read_fact(key, budget_chars=8000)`, CLI `read-fact KEY [--budget-chars N]`, and MCP `read_fact` check an exact current fact key in the selected namespace and one SQLite read transaction. They return `present` with a source witness, `absent` within that recorded scope, or `abstain` with a witness and required character count if the text exceeds the budget. Absence says nothing about unrecorded or external facts. See [the API contract](api.md) for the wider operational contracts.

`theory.export_project(destination)` or `taskmem export-theory DIRECTORY` copies the pinned complete project to a new destination outside the installed project, excluding build artifacts. It does not build or verify it. The catalog enumerates all source modules, including `Binary`, `BinaryPacking`, `Capacity`, `ClocklessCapacity`, `Concentration`, `Demand`, `Evidence`, `Hankel`, `IndexedRecall`, `LogLoss`, `Migration`, `ObservableWindow`, `OnlineMigration`, `Prototypes`, `RecallSelection`, `Register`, `ScopedInterpretation`, `ScopedProfile`, `Similarities`, `SparseRegister`, `StableCover`, `StrideCapacity`, and `Sufficiency`. These are formal sources, not a claim that each Python operation is extracted Lean code or that any specific build ran. The smaller `taskmem/lean` tree is the native profile engine, not the exported full proof project. `taskmem build-register` explicitly builds the separate optional packed-register kernel. Eligible public register steps and full-register queries use its exact integer update and rational midpoint. A sparse read can use native bit extraction and Python rational arithmetic. Calls report the chosen `backend`. No build is implicit in the calls above.

## Manuscript constructions

Use `taskmem theory FAMILY OPERATION JSON`, Python's `theory.run`, or the read-only MCP tool `theory_run`. The caller retains the state returned by these operations. A chronological input history lists the oldest bit first.

| Family and operations | Inputs and result |
| --- | --- |
| `six_state` | `start {}` gives state 0. Use `step` with `state,symbol` or `encode` with `history`. Pass the resulting state, age and history length as `state,age,elapsed` to `read`. Elapsed time checks that the age exists. At decay 1/4 and ages 0–2 the worst error is 2/5, attained after one zero at age one. |
| `register` | `overlap_start` takes `rho,epsilon,horizon`. `overlap_step` takes `state,event`. `overlap_query` takes `state,age` and optional elapsed `time`. The state holds a midpoint bin and a zero-padded binary suffix. For decay at least 1/2 and either horizon zero or twice the tolerance strictly below one minus the decay, `overlap_start` also returns the packing lower bound in states and bits. The readout and error bound use exact fractions. |
| `stochastic` | `sampler_risk` takes `rho,bits,time,initial`, with `initial` equal to `zero` or `stationary`. It computes the suffix and even-time sampler's mean squared errors at age `bits` under independent fair bits. Stationarity includes samples from before time zero. `uniform_age_lower_bound` takes `rho,bits,window` and optional `precision_bits` (default 8, range 1–10). For 0–256 memory bits and a uniform query over the last 1–256 inputs, it returns a rational MSE lower bound and the maximum rounding error in that bound. For example, decay 1/2, one bit, a window of two and six precision bits give 7/512 with error at most 1/512. |
| `simplex` | `masses` takes normalized `weights` and `mass_bits`. It returns integer counts, their lexicographic rank and the total variation error. `unrank` takes `total,parts,rank`. `coordinates` takes a rectangular matrix of `coordinates` in [0,1] and `coordinate_bits`. `encode` takes both sets of arguments and returns their total bit width. |
| `risk` | `anytime_select` takes the empirical inputs of `select`, a positive integer `time`, `delta` and a nonnegative `drift`. Supply increasing `observation_times` when the weight vector omits earlier observations. The bound uses deterministic preselected weights and allocates failure probability `delta / (time * (time + 1))` at each time. |
| `lazy_migration` | `start` takes `rho,width`. `step` takes `state,event`. `widen` takes `state,width` and marks the discarded slots unknown. `query` takes `state,age` and returns the enclosing interval and midpoint. `bound` takes `state,age` and optional future `lag` to bound excess squared error from the actual known slots, including after repeated widening. Its planning form takes `rho,old_width,new_width,lag,age` and assumes all old slots are known. |
| `probe_ordering` | `plan` takes distinct-key `claims`, positive `costs`, and independent `pass_probabilities` in [0,1). It returns the permutation, ordered claims and expected cost to finish the conjunction. Pass the ordered claims to the usual verifier. |
| `signed_views` | A bag is an array of `{"record":{"type":"T","fields":{"key":"A"}},"weight":1}` entries with integer multiplicities. `add` takes `left,right`. `select` takes `bag,type,equals`. `project` takes `bag,output_type,fields`. `join` takes `left,right,output_type,on`, where `on` lists pairs of field names. `join_delta` also takes `left_delta,right_delta` and includes simultaneous changes on both sides. |

For example, `taskmem theory six_state read '{"state":3,"age":2,"elapsed":3}'` returns `{"value":"3/5"}`. The exported proof project contains the original `CausalMemory` library and the `TaskMemManuscript` extension. After `taskmem export-theory proofs`, run `lake build TaskMemManuscript` and `lake env lean scripts/AuditManuscript.lean` from `proofs/` with the pinned toolchain. From the checkout, `scripts/check-six-state proofs` compares all transitions and readouts to Python. Run `scripts/check-manuscript-arithmetic proofs` to compare the simplex index and rational risk-bound kernels.
