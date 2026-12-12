# TaskMem 1.0.0 finite theory API

The Rust function `taskmem::math::theory::run(family, operation, arguments)` evaluates a finite instance and returns `StoreResult<serde_json::Value>`. Run `taskmem theory catalog` to list the 12 families and 67 operations in catalog edition 0.8. Use `taskmem theory FAMILY OPERATION 'JSON'`, `--file PATH`, or `--stdin` for one operation. The full MCP catalog exposes `theory_catalog` and `theory_run`. These calls leave stored memory untouched. A size or search limit can stop a calculation before feasibility is known.

Except for evidence, rational inputs are JSON integers or decimal/fraction strings such as `"0.25"` and `"1/4"`, not JSON floating-point numbers. Temporal, risk and planning return rational strings. Register readouts and bounds use `{ "numerator": n, "denominator": d }`. Evidence accepts finite numeric JSON values and rational strings and returns rational strings except for log-loss calculations. Numerical roots, logarithms, entropy, and continuous rate allocation use binary64 and are not outward-rounded certificates. Input and output limits can reject large exact calculations. Consult the implementation when approaching a bound.

## Register

The binary recurrence starts at zero. `plan` and `start` take `family` (`full`, `stride`, `phase`), `rho` in `(0,1)`, nonnegative `epsilon`, integer `horizon`, and for sampled families positive integer `stride` dividing `horizon`. `plan` reports whether the construction meets tolerance, its payload width and, only where established, an exact minimum. `start` requires a constructible plan and returns `state`. `step` takes `state`, binary `event`, and the truthful sequential post-update integer `time`. `query` takes `state`, current `time`, and `age <= min(time, horizon)`. Time may be omitted for full and stored-phase machines, and for the zero-bit case. With no elapsed time supplied, the caller ensures the requested age exists. Preserve the returned state after each step. `stride` uses the public clock. Nonzero-width `phase` stores phase and checks it against time. For `epsilon >= 1/2`, all three use zero payload bits and constant midpoint readout. Horizon and width are capped at 4096 bits, with further rational-computation limits.

### Folded clockless register

Use `family: "folded"` for `plan`, `start`, `step`, `query` and stored register models. The stride L must be positive and divide a positive horizon D. The supported band is `1 - (1-rho)*rho^(L-1) <= 2*epsilon < 1`. Inputs outside that band are rejected. Neither updates nor readouts use a clock. Optional `time` checks the elapsed-time limit on queries. The caller must supply an existing age when omitting it.

For stride two the Rust implementation accepts even horizons from 2 through 4,096, subject to the register's rational input limits. At the maximum horizon the [packed register](theory.md#how-the-packed-register-implements-the-sampler) needs 2,050 payload bits (257 bytes). The catalogue, version counter and database metadata are separate storage costs.

```sh
taskmem theory register plan '{"family":"folded","rho":"1/4","epsilon":"13/32","stride":2,"horizon":8}'
```

The example has `state_lower_bound=62`, `state_count=62`, `minimum_states=62` and `minimum_bits=6`. In the stride-two band `1 - (1-rho)*rho <= 2*epsilon < 1 - 2*rho^2`, the [pair capacity theorem](../manuscript/paper/causal_memory.pdf#page=18) gives exactly `2^(m+2) - 2` states for every positive horizon `D = 2m`. With the same decay and error at horizon ten the minimum is 126 states and seven bits. The planner reports a minimum **width** only when the bit bounds coincide. The payload encodes a sample word and countdown jointly. Only nonconstant words need a countdown. The two unused six-bit codes are rejected.

For the exact coarse regime choose `stride = horizon`. Every valid folded plan with that choice uses the minimum `2*(horizon+1)` states. For example, `rho="1/4"`, `epsilon="61/128"` and `stride=horizon=3` give eight states in three bits. A null `minimum_states` means that the known lower bound and the constructed state count differ, even if the minimum width is known.

### Other register operations

- With `family: "similarities"`, supply integer `symbols >= 2`, `horizon`, rational `rho`, `epsilon`, positive `diameter` and `separation <= diameter`. `plan` returns conditional capacity bounds. For positive tolerance, `start` constructs the upper-bound register. `step` accepts a zero-based symbol and `query` returns the retained transformations in chronological order to apply to the public initial point, together with the metric error bound. Short startup words have distinct codes. Optional elapsed `time` checks reachability and certifies exact startup queries. To evaluate rational interval maps directly, add an `initial` point in `[0,diameter]` and one `{"sign":1,"offset":"0"}` record per symbol (up to 128). Each map sends `x` to `sign*rho*x+offset`; TaskMem checks invariance and separation. An interval query also returns the exact rational value of the truncated composition. The Rust kernel updates the packed word rank and decodes symbols in chronological order. A raw read that skips past startup history yields an empty word. The public query validates the requested age against retained history. The Lean refinement connects chronological application to the metric error bound for every valid history. Rust evaluates the optional rational interval maps.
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

The finite theory commands take JSON directly. Model commands store a named state and accept the expected version on each advance.

```sh
taskmem theory machine quotient '{"alphabet":["a","b"],"machine":{"initial":0,"transitions":[[1,0],[1,1]],"outputs":[0,1]}}'
taskmem theory temporal realize '{"kind":"exponential","rates":["1/2"],"gains":[1]}'
taskmem theory simplex masses '{"weights":["1/4","1/4","1/4","1/4"],"mass_bits":0}'
taskmem --namespace example model-create history register '{"family":"full","rho":"1/2","epsilon":"1/8","horizon":2}'
taskmem --namespace example model-advance history 0 1
taskmem --namespace example model-read history 0
```

For a durable model, use a file path and reopen the same database and namespace. The CLI supports `model-create NAME FAMILY 'SPECIFICATION_JSON'`, `model-advance NAME EXPECTED_VERSION 'EVENT_JSON'`, `model-advance-batch NAME EXPECTED_VERSION 'EVENTS_JSON'`, and `model-read NAME [QUERY]`. The full MCP catalog uses underscore names such as `model_advance_batch`.

- **Create and read.** The model name identifies an immutable specification. Creating it again with the same specification returns the current version. Register creation takes the `start` arguments, and its query is an age. Machine creation takes the `plan` arguments, and its query is a candidate index.
- **Advance and retry.** A single advance increments the version by one. A batch accepts 1 to 100,000 events in order and commits once, advancing the version by the event count. An invalid event leaves the model at its previous version. Retrying the last committed operation with the same expected version and inputs returns `duplicate: true`. The retry receipt distinguishes a single event from a one-event batch. Other stale requests fail.
- **Inspect and list.** Inspection reports the payload size in bits and bytes and the catalogue size in bytes. The version clock, receipt, and storage metadata take additional space. CLI `model-list --limit N --after CURSOR` and MCP `model_list` page names in order up to 128 at a time. Each entry gives the name, family, payload bits, and version. `next_after` is the continuation cursor or null. `wake` includes the first page as `available_models` when streams exist.
- **Temporal models.** Create with the `temporal.realize` arguments for a finite kernel. Events are exact integers or rationals. Omit the query to read the current output and dimension. SQLite stores the rational vector as UTF-8 JSON, and the reported size counts its encoded bytes at the current version. An infinite inverse-age kernel requires a caller-chosen finite approximation. The arithmetic and work limits for `temporal.step` apply to each event before the update commits.

**Storage and backups.** In schema v5, eligible file-backed register and machine payloads of up to 256 bits can use per-namespace `.tmreg` slots. In-memory stores, temporal models and wider payloads use SQLite. Previously allocated arena models need their matching files. Use `taskmem backup DIRECTORY` and `taskmem restore DIRECTORY NEW_DIRECTORY --manifest-sha256 HEX` to preserve and verify both kinds of state. [Platform support](../README.md#platform-support)

## Evidence and Lean reference

The evidence store handles notes, facts, retrieval and summaries independently of the stateless theory dispatcher. `taskmem export-theory NEW_DIRECTORY` copies the pinned Lean project. Run `lake build` there to build the libraries and reference executables. TaskMem evaluates its finite operations in Rust. The Lean register kernel and reference tables are used by the Rust refinement and correspondence tests. [Manuscript project](../manuscript/README.md)

## Manuscript constructions

Use `taskmem theory FAMILY OPERATION JSON`, Rust's `taskmem::math::theory::run`, or the full-catalog MCP tool `theory_run`. The caller retains the state returned by these operations. A chronological input history lists the oldest bit first.

| Family and operations | Inputs and result |
| --- | --- |
| `six_state` | `start {}` gives state 0. Use `step` with `state,symbol` or `encode` with `history`. Pass the resulting state, age and history length as `state,age,elapsed` to `read`. Elapsed time checks that the age exists. At decay 1/4 and ages 0–2 the worst error is 2/5, attained after one zero at age one. |
| `register` | `overlap_start` takes `rho,epsilon,horizon`. `overlap_step` takes `state,event`. `overlap_query` takes `state,age` and optional elapsed `time`. The state holds a midpoint bin and a zero-padded binary suffix. For decay at least 1/2 and either horizon zero or twice the tolerance strictly below one minus the decay, `overlap_start` also returns the packing lower bound in states and bits. The readout and error bound use exact fractions. |
| `stochastic` | `sampler_risk` takes `rho,bits,time,initial`, with `initial` equal to `zero` or `stationary`. It computes the suffix and even-time sampler's mean squared errors at age `bits` under independent fair bits. Stationarity includes samples from before time zero. `uniform_age_lower_bound` takes `rho,bits,window` and optional `precision_bits` (default 8, range 1–10). For 0–256 memory bits and a uniform query over the last 1–256 inputs, it returns a rational MSE lower bound and the maximum rounding error in that bound. For example, decay 1/2, one bit, a window of two and six precision bits give 7/512 with error at most 1/512. |
| `simplex` | `masses` takes normalized `weights` and `mass_bits`. It returns integer counts, their lexicographic rank and the total variation error. `unrank` takes `total,parts,rank`. `coordinates` takes a rectangular matrix of `coordinates` in [0,1] and `coordinate_bits`. `encode` takes both sets of arguments and returns their total bit width. |
| `risk` | `anytime_select` takes the empirical inputs of `select`, a positive integer `time`, `delta` and a nonnegative `drift`. Supply increasing `observation_times` when the weight vector omits earlier observations. Set deterministic weights in advance. The default allocates `delta / (time * (time + 1))` at each time. Explicit `spending_scale` enables the [observed-gap certificate](#observed-gap-certificate). |
| `lazy_migration` | `start` takes `rho,width`. `step` takes `state,event`. `widen` takes `state,width` and marks the discarded slots unknown. `query` takes `state,age` and returns the enclosing interval and midpoint. `bound` takes `state,age` and optional future `lag` to bound excess squared error from the actual known slots, including after repeated widening. Its planning form takes `rho,old_width,new_width,lag,age` and assumes all old slots are known. |
| `probe_ordering` | `plan` takes distinct-key `claims`, positive `costs`, and independent `pass_probabilities` in [0,1). It returns the permutation, ordered claims and expected cost to finish the conjunction. Pass the ordered claims to the usual verifier. |
| `signed_views` | A bag is an array of `{"record":{"type":"T","fields":{"key":"A"}},"weight":1}` entries with integer multiplicities. `add` takes `left,right`. `select` takes `bag,type,equals`. `project` takes `bag,output_type,fields`. `join` takes `left,right,output_type,on`, where `on` lists pairs of field names. `join_delta` also takes `left_delta,right_delta` and includes simultaneous changes on both sides. |

For example, `taskmem theory six_state read '{"state":3,"age":2,"elapsed":3}'` returns `{"value":"3/5"}`. The exported proof project contains the original `CausalMemory` library and the `TaskMemManuscript` extension. After `taskmem export-theory proofs`, run `lake build TaskMemManuscript` and `lake env lean scripts/AuditManuscript.lean` from `proofs/` with the pinned toolchain. From the checkout, run `cargo test --locked --test proof_correspondence --test register_refinement --test theory_extensions` to compare Rust with the exported arithmetic, six-state and packed-register fixtures.

### Observed-gap certificate

Choose a positive integer `spending_scale` s (at most 100,000) **before** observing losses. Failure probability at time t is `delta*s/((s+t-1)*(s+t))`. Setting s to 1 keeps the original schedule. Omitting the field preserves the original response. Choosing the best schedule after seeing outcomes requires separate error control.

```sh
taskmem theory risk anytime_select '{"time":3,"delta":"1/20","drift":0,"weights":["1/3","1/3","1/3"],"losses":[[0,0,0],[1,1,1]],"spending_scale":32}'
```

The top-level bound allows for distortion, precision and optimization errors. The additional `selection_certificate` instead uses all raw candidate losses and the actual encoded `choice`. Its `raw_radius_upper` includes noise and drift. Each row of `intervals` gives the clipped lower and upper next-risk endpoints in candidate order. The nested `excess_risk_bound_upper` is the largest positive difference between the chosen upper endpoint and any other lower endpoint, or zero if none. Each bound has its own `vacuous` flag. With only three observations this example cannot certify separation. The 32-observation examples in [the paper](../manuscript/paper/causal_memory.pdf) show when separation helps.

These guarantees require bounded adapted losses for a fixed finite candidate set, deterministic normalized nonnegative weights and a valid conditional drift bound. Omitting historical observations corresponds to preassigned zero weights. The routine cannot validate those statistical assumptions.
