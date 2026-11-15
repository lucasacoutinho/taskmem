# From formal memory to a prototype

This package instantiates parts of *Task-Sufficient Memory: State, Composition, and
Adaptive Recall*, foundations draft v0.3. It does not implement every proposed
mechanism or establish empirical superiority.

| Formal object | Prototype implementation | Scope |
| --- | --- | --- |
| Causal state update | `MemoryStore.note` transaction and active fact pointers | Typed event state; no universal task quotient is computed |
| Hierarchical views with refinement | Dyadic summaries, `nap/merge/zoom`, original leaves | Summaries authored by the calling agent; semantic fidelity unverified |
| Temporal basis bank | One-day/thirty-day exponential and permanent weighting | Event timestamps remain separate from optimization replay |
| Content approximation | Deterministic lexical feature vectors and prototype groups | Geometry is lexical, not pretrained semantics |
| Exact source moments | `N,S,Q` refreshed after freezing a source partition | Raw optimizer EMA statistics are discarded for certification |
| Metric refinement certificate | Group centers, conservative radii, branch-and-bound | Exact ranking under fixed features and tolerance; not semantic completeness |
| Resource accounting | Context character count, archive/index sizes, examined vectors | Metadata and tokenizer overhead separate; no fixed archive-size guarantee |

For a smooth aggregate `A_f = sum_i w_i f(z_i)/N`, exact source means yield
`|A_f - Ahat_f| <= L sqrt(D)` for an L-Lipschitz function and `<= beta D/2` for a
function with bounded Hessian. The code exposes source moments and distortion;
it does not claim that an arbitrary Codex answer satisfies either regularity
contract. IDs, negation, corrections, and exact instructions require source/typed
state checks.

For a group with center `c` and enclosing radius `r`, the lower bound
`max(0, ||q-c|| - r)` follows from the triangle inequality. A query may stop once
every unread bound is strictly worse than the current kth source distance.
Floating-point comparisons use conservative margins, and ties are retained for
deterministic ID ordering. This certificate only covers a complete, fresh source
partition. Core detects source revisions and falls back to exhaustive metric
search when the index is stale.

The current search implementation loads and validates the complete JSON snapshot.
Prototype pruning reduces distance evaluations, not the cost of loading the entire
index. Snapshot integrity is a generated-view contract; manually edited radii or
memberships are outside that certificate. Indexed and fallback ranking use the same
binary64 Euclidean-distance primitive and source-ID tie ordering.

One-day and thirty-day parameters are e-fold times: weight is `exp(-age/tau)`.
They are prototype defaults, not learned optimal retention laws. Reweighting does
not prove factual validity or delete a source. The optimizer's EMA step size is a
separate numerical parameter.

## Primary references

- Victor Taelin and contributors, [OptMem](https://github.com/VictorTaelin/OptMem):
  motivating wake/note/nap/recall/zoom workflow. The implementation here was written
  independently and uses a different store and interface.
- Victor Taelin and contributors, [UniiChat](https://github.com/VictorTaelin/uniichat):
  motivating hierarchical memory ideas.
- Bessa et al., [e-means: outperforming k-means (in one-tenth the epochs)](https://arxiv.org/abs/2611.09501),
  November 2026. Its fixed-dataset optimizer motivates EMA sum/count updates; its
  benchmark and fitted parameter laws are not reproduced here.
- Gu et al., [HiPPO](https://proceedings.neurips.cc/paper/2020/hash/102f0bb6efb3a6128a3c750dd16729be-Abstract.html),
  NeurIPS 2020: temporal projection as a general representation family.
- Lemaire, Montes, and Pages, [New Weak Error Bounds and Expansions for Optimal Quantization](https://montest.github.io/files/NewErrorBound.pdf),
  JCAM 2020: classical quantization error analysis.

## Intentionally unresolved research questions

1. Which learned representation preserves the actual future coding tasks?
2. What are the task-specific benefits of multiple retention horizons?
3. Can allocation reduce task error at equal total storage and maintenance cost?
4. How should relational evidence and contradictions affect retrieval plans?
5. How do compressed summaries behave under model changes and long update chains?

The release tests establish implementation invariants and protocol behavior. They
are not empirical answers to these research questions.
