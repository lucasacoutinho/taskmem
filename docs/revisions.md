# From formal memory to an executable contract

TaskMem implements a restricted revision-consistent evidence contract described in
*Causal Memory Under Future Tasks*. The main claim
is a precise contract over recorded keyed facts. It does not establish a new
general theory of memory or improved language-agent performance.

## Theory-to-code map

| Formal object | Implementation | Guarantee and boundary |
| --- | --- | --- |
| Revisioned typed state `D_r` | Immutable source events; latest fact per namespace/key with `seq <= r` | Admission-order state; timestamps do not reorder corrections |
| Exact lookup at a revision | `MemoryStore.lookup(keys, max_reads=64, revision=None)` | Resolved keys report exact stored values or verified absence; remaining keys are unresolved |
| Grounded conjunction verification | `MemoryStore.verify(claims, max_reads=64, revision=None)` | Exact string equality/existence checks; true, false, or unresolved |
| A common read snapshot | One SQLite read transaction for the complete query | Every source read in the call uses one revision; separate calls need the same explicit revision |
| Read resource | Cached authoritative key probes | One probe per distinct inspected key, including absence; separate from I/O, CPU, bytes and tokens |
| Hierarchical views and refinement | Dyadic summaries, `nap/merge/zoom`, original leaves | Agent-authored summaries; semantic preservation remains unverified |
| Temporal basis bank | One-day/thirty-day exponential and permanent weights | Defaults, not learned optimal retention laws |
| Content approximation | Lexical feature vectors and prototype groups | Feature-space geometry, not a semantic answer guarantee |
| Exact source moments | `N,S,Q` refreshed after a frozen source partition | Optimizer replay statistics are distinct; machine arithmetic needs its own conservative error analysis |
| Metric search stopping | Group centers, conservative radii, branch-and-bound | Exact ranking under the implementation's fixed metric contract; no guarantee of sufficient factual evidence |

## The implemented task family

The query language has two literals:

```json
{"key": "build.runtime", "equals": "Python 3.12"}
```

```json
{"key": "deployment.region", "exists": false}
```

`verify` interprets a list of these literals as a conjunction. The keys and typed
predicates are provided by the caller. Equality is exact and case-sensitive;
there is no semantic entailment, coercion, general join, or confidence estimate.
A missing key makes an equality false. `exists: false` means no admitted keyed
fact exists in the selected prefix. It is not evidence of an external-world
negative. A key remains present across appended corrections. Redacting its current fact makes it absent.

With `revision=None`, the call pins the current namespace source revision inside
its transaction. A supplied revision reads that historical prefix; `-1` is the
empty prefix. A future revision is rejected. The same explicit revision can be
reused across appended corrections. An in-place fact edit invalidates pins whose prefix included the changed event. Each result reports
its namespace, revision, work accounting, and supporting source metadata.

A verification result has `status: "verified"` and a Boolean `answer` only after
a complete proof for this query: all literals true, or one false literal. On
budget exhaustion it has `status: "unresolved"` and `answer: null`. The empty
conjunction is true without source probes. `lookup` distinguishes `complete`
from `partial`; partial evidence is preserved but the complete answer is null.
An unread key is never silently converted into an absent key.

The correctness proposition is conditional on the stored event semantics,
namespace isolation, consistent snapshot, and correct authoritative lookup.
Source URLs are provenance metadata, not independent verification of the source.
A language model can still misinterpret the task or add unsupported prose after
receiving a correct tool result.

## Resource and evaluation interpretation

For `m` distinct keys, direct verification uses at most `m` authoritative probes;
a budget of at least `m` is sufficient. A false literal can terminate earlier.
The corresponding worst-case lower bound assumes one independently variable key
per probe and no precomputed query answer or other side channel. It is not a
claim about optimal SQL latency or minimum physical I/O.

For a sound verifier with answer coverage `p_b` and abstention cost `lambda`,
expected loss is `lambda * (1 - p_b)`. Always abstaining therefore has positive
loss. The retained synthetic evaluation reports correctness, coverage and work;
its oracle admission and typed queries do not establish natural-language agent
performance. A direct typed-state baseline is essential because this task family
already exposes exact keys.

The manuscript also separates admission/storage, evidence acquisition, context
packing, and reader loss through a conditional log-loss identity. The identity
requires a pure-memory conditional Markov chain and complete accounting of side
information. Live tools can add new information and require an expanded
comparison. The implementation does not estimate these mutual informations.

## Prototype geometry remains a separate contract

For a weighted aggregate `A_f = sum_i w_i f(z_i)/N`, exact source centroids give
`|A_f - Ahat_f| <= L sqrt(D)` for an L-Lipschitz score, and `<= beta D/2` under a
bounded-Hessian contract. These bounds do not apply automatically to a Codex
answer. Lower distortion can increase a particular supported query's error;
the manuscript supplies a unit-vector example with a twofold distortion
improvement and fivefold query-error increase.

Metric recall on a fresh binary index reads the group directory and centroids
from a memory-mapped file, then scans vectors in the groups that survive pruning.
Stores with a legacy JSON index use an exhaustive source scan until the next
consolidation. The optional native filter
can reduce exact distance evaluations within a group. The storage benchmarks
report both visited members and exact evaluations. [Measurements](evaluation.md#binary-storage-measurements)
The metric certificate assumes generated, fresh groups and valid radii. Indexed
and exhaustive ranking use the same binary64 Euclidean-distance primitive and
source-ID tie rule. Source changes invalidate the index and trigger fallback.
The new keyed verifier reads authoritative fact events independently of this
index.

One-day and thirty-day parameters are e-fold times: weight is `exp(-age/tau)`.
These weights do not establish whether an assertion remains true. E-means is an
optional optimizer inspiration; this prototype does not reproduce its official
kernels, empirical scaling laws, or speedups.

## Prior work and remaining research

The bibliography now includes Approximate Information State, BIRCH, CluStream,
DenStream, split/merge clustering, hierarchical-memory theory, MemForest,
FlexA-Mem, AgeMem, anisotropic quantization, and database certificate complexity.
See [the manuscript](../manuscript/paper/causal_memory.pdf) and its
[references](../manuscript/paper/references.bib) for primary sources and exact versions.

The next research objective is the cost of obtaining a valid task certificate
under storage, maintenance, context and read limits. The additive aggregate
selection model is covering knapsack; relational evidence requires complete
witness plans. A nontrivial policy bound and an agent-level accuracy–cost
improvement remain open. Future comparisons must match extraction/admission,
reader, evidence, budgets and update costs, and must test the agent's actual
choice to invoke memory.
