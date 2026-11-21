# Causal Memory Under Future Tasks

Theory v0.8 is the edition used by the TaskMem scoped interpreter. Pages 5–6 develop the example of reading a user instruction in one repository and deciding what carries over to another. [Current paper](Causal_Memory_Theory_v0_8.pdf) · [Standalone LaTeX](Causal_Memory_Theory_v0_8.tex) · [Paper-to-code mapping](../docs/THEORY.md)

## Task-Sufficient Memory — research prototype v0.4

**Revision-Consistent Evidence and Costed Recall** connects the broad foundations
from v0.3 to a restricted executable memory contract. The manuscript distinguishes
established results, conditional derivations, implemented behavior, measured
synthetic results, and unresolved research claims.

The main deliverable is `memory_foundations.pdf`. Its source is
`memory_foundations.tex`, with the focused argument in `revision_contract.tex` and
measured results in the generated `evaluation_results.tex`. Detailed v0.3
constructions are retained in `foundations_appendix.tex`, which includes
`emeans_extension.tex` and `prototype_evidence_design.tex`.

## What changed

- Added direct comparisons with Approximate Information State, BIRCH, CluStream,
  DenStream, split/merge clustering, recent hierarchical-memory theory, MemForest,
  FlexA-Mem, AgeMem, query-aware quantization, and database certificate theory.
- Added a four-stage log-loss identity separating admission, acquisition, context
  packing, and reader errors. Its Markov assumptions, side information, and live
  observation limits are explicit.
- Defined revision-consistent lookup and conjunctions of exact keyed predicates.
  Proved conditional soundness, a scoped key-probe bound, and the connection
  between answer coverage and abstention loss.
- Added a concrete example in which a valid split/merge halves distortion while
  increasing a supported query's error fivefold.
- Defined the cost of reaching a task tolerance as a refinement objective,
  identified its covering-knapsack structure, and stated the harder algorithmic
  guarantee still to establish.
- Included a reproducible synthetic contract evaluation with explicit work units.
  Broad classical constructions and exploratory graph models are now appendices.

## Supported implementation contract

The runtime supports named fact-key lookup and conjunctions containing
`{"key": "...", "equals": "..."}` or `{"key": "...", "exists": true}` (including
`exists: false`). Values use exact, case-sensitive string equality. Every call
uses one namespace and one source revision. Historical reads mean the latest
admitted fact at or before that revision; source timestamps do not reorder
corrections. No retraction/delete API or general relational join language is
implemented.

`max_reads` counts distinct authoritative key probes, including absence checks.
Repeated keys reuse a probe. An unread key is unresolved, not absent. Verification
returns true only after all predicates hold, false after an authoritative
counterexample, and unresolved when the budget prevents a decision. The empty
conjunction is true. These statements concern recorded claims, not extraction
accuracy or external truth.

## Build and reproduce

From this directory, with standard TeX Live packages:

```sh
pdflatex -interaction=nonstopmode -halt-on-error memory_foundations.tex
bibtex memory_foundations
pdflatex -interaction=nonstopmode -halt-on-error memory_foundations.tex
pdflatex -interaction=nonstopmode -halt-on-error memory_foundations.tex
```

The generated result section comes from the retained study described under
[`benchmarks/`](../benchmarks/); it must correspond to an actual run, not manually
invented numbers. The root [validation record](../VALIDATION.md) identifies the
verified build and execution scope. `MANIFEST.json` records published file sizes
and SHA-256 digests.

`plot_memory_families.py` reproduces the analytical temporal-kernel figure using
NumPy and Matplotlib. `figures/memory_families.json` records its quadrature inputs
and errors. That figure is not an agent benchmark or an e-means speedup result.

## Scientific status

The contribution is a specification, a restricted implementation, and a limited
controlled evaluation. The entropy identity and verification/probe propositions
are applications of established principles, not verified novelty claims.
Synthetic results establish behavior only under the declared fixtures and work
model. They do not establish better Codex task completion, natural-language
recall, or a reproduction of modern memory-system benchmarks.

The broader posterior and read-plan models in the appendix assume soundness or
known losses that the runtime does not learn. Floating-point moment values alone
do not establish a conservative aggregate-error certificate. The source archive
and index are counted persistent state; the archive is not bounded by the
per-query read budget.

The next scientific result should be an implementable maintenance/refinement
policy with a meaningful cost bound or a controlled improvement in the measured
accuracy–cost frontier. See the [theory-to-code mapping](../docs/THEORY.md) and
[root README](../README.md) for implementation details and usage.
