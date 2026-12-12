# Causal Memory in TaskMem

TaskMem 2.0.0 executes the finite models from *Causal Memory Under Future Tasks* natively in Rust, verified with Google Anneal (`crates/taskmem-scalar/`, `proofs/anneal/`), Verus (`crates/taskmem-core/`), Ephyra, and Tear. Choose a model by specifying the events, admissible queries, loss, and available resources. These choices determine which histories the implementation can distinguish. [Paper](../manuscript/paper/causal_memory.pdf) · [Executable interface](operations.md)

## What runs

- `profile` and host-attributed `interpret` execute the Verus-verified scoped reducer natively in Rust (`crates/taskmem-core/src/profile.rs`). The owner can share review preferences across repositories. A standing grant for X leaves Y unspecified. SQLite replays durable profile events and suppresses duplicate one-change requests. The host supplies identity and enforces tool permissions.
- Packed registers execute natively in Rust (`crates/taskmem-core/src/shift.rs`, `folded.rs`, `pair_codec.rs`, verified in Verus, and `src/math/register.rs`). Full-register reads use exact rational midpoints. Sparse and folded clockless reads use bit-packed words with Verus-checked round-trip and index invariants. The multi-symbol register uses a bounded integer rank, a native update, and chronological decode. The response identifies the backend (`rust`). Eligible file-backed models can store their payload in a register arena.
- `theory_run` in the full MCP catalog and `taskmem theory` on the CLI evaluate supplied finite instances with exact rational arithmetic for discrete decisions. Numerical estimates and rational upper bounds have distinct output fields. [Operations and examples](operations.md)
- Reference fixtures under `tests/fixtures/` check exact arithmetic, six-state tables, and packed-register refinement in `tests/proof_correspondence.rs`, `tests/register_refinement.rs`, and `tests/theory_extensions.rs`.

## Paper-to-code map

| Paper | Executable result | Where the result applies |
| --- | --- | --- |
| §1. Problem and resources | Stream metadata reports payload bits, stored bytes and catalogue size. Planning separates storage, construction, expected reads and branch context. | Source text, public tables, the version clock, and database overhead have separate costs. |
| §2. Sufficient memory | `machine` computes present-answer classes, the minimal online quotient, compositional chunk effects and their monoid. It verifies and searches stable, potentially overlapping covers. | The input specifies a finite total machine, its observables and an answer domain. Exhaustive synthesis distinguishes infeasibility from exceeding its search limit. |
| §3. Representations | `temporal` realizes scalar recurrences and exponential mixtures, measures finite Hankel rank, approximates inverse age over a chosen horizon, and composes affine or Markov effects. `planning.rate_allocation` allocates a rate budget. | Named finite recurrences survive a restart with their exact rational state. A declared recurrence supplies an infinite continuation. Arbitrary samples determine only a finite section. Error and allocation bounds depend on stated input bounds, contraction or a supplied loss curve. |
| §4. Retrospective capacity | `register` constructs full, public-clock, stored-phase and folded clockless registers, executes the multi-symbol upper-bound register for separated similarities, solves small indexed-recall instances and evaluates age-weighted error. `machine.window` counts reachable observation windows. | The planner returns the optimum only in established parameter regimes. Fano inversion uses binary64. Exact Hamming codebook search covers at most four source bits. |
| §5. Future demand | `risk` quantizes a finite task-loss pseudometric, scores candidate designs under exact or encoded masses, and handles a supplied family of alternative demand laws. | `select` assumes independence for its fixed-time estimate. `anytime_select` allows bounded adapted losses with deterministic weights and conditional drift control. The optional interval certificate needs raw losses for every candidate. |
| §6. Allocation and migration | `risk.allocation` charges data, demand and controller bits. `machine.static_migration` computes fibers over supplied pairs. Online migration computes all reachable candidate-state vectors and encodes them relative to the retained state. | The exact online auxiliary width applies to readiness for the fixed catalogue. Choosing a design after information has been discarded requires preserving the distinctions needed for that design. |
| §7. Evidence | `evidence` computes Bayes decisions, finite acquisition policies, compatible answers, a four-stage log-loss decomposition, and costed reads. `read_fact` checks an exact current archive key. | Soundness depends on which worlds and observations are admissible. Acquisition can price complementary sources. Logarithmic estimates use floating point. |
| Sections 8 and 9. Scientific scope | The finite APIs expose witnesses, state counts, decisions and costs for reproducible instances. | A comparative claim on future coding tasks requires measured performance and matched resources. |
| Appendix A. Prototypes | `risk.moments` computes exact weighted centers, distortion and pairwise merge costs. `drifting_aggregate` returns current-time tracking bounds. | Smoothness, variance and drift constants apply to a specified aggregate. The SQLite retrieval index itself uses binary64 lexical features. |
| Appendix B. Decisions | `evidence.decision_bound` evaluates conditional discounted or finite-horizon policy regret. Given two explicit finite models and a state map, it also derives the reward and transition errors, computes the optimal policies, and returns the actual worst regret of the lifted policy. `robust_reader` finds the worst regret over a convex hull and returns a witness vertex. | Reward and transition errors must hold uniformly. The true full-history posterior must lie inside the declared hull for the reading certificate to apply. |
| Appendix C. Restricted optimization | `evidence.frontier` solves a fixed forest under one budget. `planning.joint_plans` selects shared views and deterministic or randomized whole plans. | Costs and loss are supplied. The expected-read cap applies to the mixture. Each retained branch must independently satisfy the context limit. |

## Ordinary agent sessions

`wake` prioritizes current facts and pins. Once an agent labels which source answered a query, the last 32 labels guide retrieval-mode selection and whole-source allocation under a character budget. The optional `demand_decay` discounts older feedback for both decisions. Its age counts intervening labelled queries, irrespective of the age of the evidence they requested. The optional `previous_source` selector conditions the same empirical loss calculation on the preceding verified source. Its behavior on dependent demands has a small prospective scoring example. The independent-demand confidence bound does not apply to that example. `RecallSelection.choose_minimizes` proves minimization of supplied integer counts. The [service](../src/service/recall.rs) keeps hybrid until five labels have positive weight, then minimizes weighted misses. Filtering by `previous_source` makes weights data-dependent and falls outside the deterministic-weight guarantee. A host using the full MCP catalog can use `model_create`, `model_advance`, and `model_read` for typed streams. `wake` lists the available streams. The source archive can continue growing independently of their fixed-width payloads.

`read_fact` consults the current-key index in a single SQLite read transaction. It returns a source witness, scoped absence, or abstention when the complete value exceeds the text budget. Summaries and retrieved text remain evidence. Their provenance alone cannot establish external truth or grant authority.

## Clockless state counts

**Exact coarse capacity.** For any decay in (0,1) and tolerance below one half, `TagBand.delay_lower` gives at least 2(D+1) states. Start with a long run of zeros and then switch to ones. For the first D+1 positions including the switch point, the age-D answer still indicates zero. If the machine repeats a state there, the same answer will recur arbitrarily late, when it must indicate one. Reversing the bits produces D+1 disjoint states. For every positive D with `1 - (1-rho)*rho^(D-1) <= 2*epsilon < 1`, `TagBand.exact_coarse` meets that lower bound by folding at stride D. The minimum width is 1 + ⌈log₂(D+1)⌉ bits.

For stride L and horizon D, the finite reduction applies when `1 - (1-rho)*rho^(L-1) <= 2*epsilon < 1 - 2*rho^L`. Every state and age must select a bit present in the corresponding L-input window for **every** history reaching that query. Pre-start bits are zero. Tracking D+L bits, the machine state and the valid ages suffices to check arbitrary stream lengths.

When D = mL, the sampler records m+1 bits. Constant words need no countdown, yielding `2 + L*(2^(m+1) - 2)` states. In the separated band with m >= 1 and L >= 2, the lower bound requires at least `2^(m+1) + 2` states even when several states share one label. For stride two, [Theorem 4.13](../manuscript/paper/causal_memory.pdf#page=18) gives **exactly `2^(m+2) - 2` states and `m+2` bits for every positive even horizon `D = 2m`**. Its lower bound applies to any finite state type whenever `2*epsilon < 1 - 2*rho^2`. The construction also needs the lower tolerance inequality.

| Horizon | General stride bounds | Exact pair minimum | Minimum bits |
| ---: | ---: | --- | ---: |
| 2 | 6 | 6 | 3 |
| 4 | 10-14 | 14 | 4 |
| 6 | 18-30 | 30 | 5 |
| 8 | 34-62 | 62 | 6 |
| 10 | 66-126 | 126 | 7 |
| 12 | 130-254 | 254 | 8 |
| 16 | 514-1,022 | 1,022 | 10 |

**Why the formula extends to every even horizon.** A pair of equal inputs forces a bit at its age. That requirement survives each update until it leaves the horizon. Each direction of a switch either permits adjacent opposite forced bits or leaves a gap where no history forces a bit. Counting conflicting patterns in all three cases (including the asymmetric case) matches the folded sampler even when several states share labels.

### How the packed register implements the sampler

The [Rust register](../src/math/register/folded.rs) stores a single integer between calls. At stride two a nonconstant word `w` with countdown `q` has code `2*w + q`. Codes 0 and 1 store the two constant words with zero countdown. The largest two bit patterns are invalid. Inside a batch, the kernel keeps the word in little-endian 64-bit limbs and the countdown separately. It packs them again on success.

| Claim | Evidence |
| --- | --- |
| Limb shifts preserve the retained bits. A constant result resets the countdown. Reading selects bit `(age + wait) / stride` using integer division. | Verus checks the Rust [shift register](../crates/taskmem-core/src/shift.rs) and [folded register](../crates/taskmem-core/src/folded.rs), including index and arithmetic bounds, under their input contracts. |
| At stride two the bit layout determines the integer uniquely, including at limb boundaries. | Verus checks the per-bit round-trip and validity contracts of the [Rust codec](../crates/taskmem-core/src/pair_codec.rs). |
| Packed arithmetic and transitions agree with the paper's reference tables and Boolean semantics. | The [extension tests](../tests/theory_extensions.rs) check 524 states, 1,048 transitions, and 5,724 age labels across nine configurations, including horizons 10 and 12, plus wide-state Boolean comparisons and persisted model reopens in [tests/rust_cli.rs](../tests/rust_cli.rs). |

## Open questions from the paper

The paper leaves open the exact state cost for larger strides, horizons between stride multiples and certain boundary capacities. Other open problems include distinguishable-history growth for overlapping dynamics, optimal expected risk beyond suffix registers, the joint bit cost of learning and switching under irreversible compression, dependent demand, efficient acquisition with complementary evidence, and total finite-precision error under uncertain parameters. TaskMem can settle specified finite instances and bound arithmetic error for selected formulas. Claims about the best general-purpose memory for agents still require broader mathematical results and empirical comparisons.

The [keyed evidence contract](revisions.md) describes revision-pinned lookup, verification and their read budgets.

## Rust verification coverage

TaskMem 2.0.0 verifies its Rust implementation directly instead of shipping a standalone mathlib Lean project:

| Verification layer | Location | What it verifies |
| --- | --- | --- |
| Google Anneal | `crates/taskmem-scalar/`, `proofs/anneal/` | 16 `#![no_std]` zero-dependency scalar decision kernels at the Rust MIR level (untainted Receipt v3). |
| Verus | `crates/taskmem-core/` | Evidence lookup/verify planning, dyadic interval scheduling, two-half register arena codec/selection, scoped profile reducer, demand/Smith probe ordering, `BitShiftRegister`, folded clockless register, and stride-two pair codec (zero `external_body`, `admit`, or `assume`). |
| Ephyra | `crates/taskmem-ephyra/` | Coverage-guided property testing across 6 generators and 26 properties. |
| Tear | `crates/taskmem-tear-host/`, `tear.pins.json` | Deterministic stateful simulation across 7 TaskMem lifecycles with pinned replay tokens. |
| Correspondence fixtures | `tests/proof_correspondence.rs`, `tests/register_refinement.rs`, `tests/theory_extensions.rs` | Checked-in arithmetic, six-state, and packed-register reference vectors verified on every `cargo test` run. |

See [API and examples](operations.md) for CLI and MCP invocation examples.
