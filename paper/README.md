# Causal Memory Under Future Tasks

Theory v0.8 is the edition used by the TaskMem scoped interpreter. Pages 5–6 develop the example of reading a user instruction in one repository and deciding what carries over to another. [Current paper](Causal_Memory_Theory_v0_8.pdf) · [Standalone LaTeX](Causal_Memory_Theory_v0_8.tex) · [Paper-to-code mapping](../docs/THEORY.md)

## Historical foundations draft v0.3

This is a theory-centered manuscript. Version 0.3 adds a classification of temporal and content memory families, e-means-inspired prototype statistics, conditional task guarantees, and source-backed routing.

The core deliverable is `memory_foundations.pdf`. The editable manuscript is `memory_foundations.tex`, including `emeans_extension.tex` and `prototype_evidence_design.tex`; references are in `references.bib`.

The document develops:

- A causal memory mechanism with separately accounted storage, context, write, and read resources.
- Three exact task quotients: current answers, future updates, and independent chunk composition.
- Minimality proofs and examples separating those requirements.
- Task-relative Bayes distortion and universal recall lower bounds.
- Compositional operator errors, contraction, conditional forgetting, and optimal capacity allocation under an explicit rate–error model.
- Refinement, certificates, and nonmyopic evidence acquisition with complementary evidence.
- A proposed typed memory graph and a finite joint storage/retrieval optimization.
- Conditional decision bounds and a research hypothesis set.
- A Hankel-rank classification of exact finite-dimensional linear retention and an inverse-age impossibility result within that model.
- Prototype query-error certificates, exact moment accounting, split/merge reallocation, and a drift/noise/quantization decomposition.
- A distinction between optimization-assignment decay and chronological retention.
- Source-backed retrieval and deterministic radius-based nearest-neighbor certificates.

This package contains mathematical derivations and a proposed mechanism, not empirical evidence of improved language-model performance. It makes no claim that the classical constructions are new. The initial repositories are motivations only; implementation audits and the old synthetic tree-selector experiment are not part of this revision.

## Build

With a normal TeX Live installation containing the listed standard packages:

```sh
pdflatex memory_foundations.tex
bibtex memory_foundations
pdflatex memory_foundations.tex
pdflatex memory_foundations.tex
```

The supplied PDF was compiled and visually checked. `MANIFEST.json` records file sizes and SHA-256 digests. The bibliography has primary-source links where available.

`plot_memory_families.py` reproduces the analytical figure using NumPy and Matplotlib. `figures/memory_families.json` contains all quadrature nodes, weights, and selected errors. The figure is an illustration of mathematical kernels; it is not an agent-memory benchmark or evidence of an e-means speedup.

## Scientific status

Exact results use explicitly stated task semantics. Probabilistic results use a declared model. Optimal-decoder statements do not claim optimal behavior by an arbitrary deployed language model. The exact quotients can be infinite or expensive, certificates require genuine soundness, and the finite optimization is exact only within its candidate catalogue. Approximating these objects efficiently and measuring the resulting resource–distortion frontier is the next research step.

## This repository

The executable prototype lives in the repository root. Read the [root README](../README.md)
for installation and the [theory mapping](../docs/THEORY.md) for implementation scope.
This manuscript is a research draft; the prototype tests do not establish improved
agent recall. Code and paper are maintained together so assumptions can be checked
against implementation behavior.
