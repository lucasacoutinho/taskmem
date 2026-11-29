# Causal Memory Under Future Tasks

Single unified manuscript combining the retrospective capacity, demand-learning, migration, and scoped-interpretation theory with the executable revision-consistent keyed contract, prototype quantization bounds, and controlled synthetic evaluation.

- [Compiled manuscript (PDF)](causal_memory.pdf)
- Source: [`causal_memory.tex`](causal_memory.tex)
- Bibliography: [`references.bib`](references.bib) (58 references)
- Analytical temporal-kernel figure: [`figures/memory_families.pdf`](figures/memory_families.pdf) (reproduced by [`plot_memory_families.py`](plot_memory_families.py))
- Paper-to-code mapping: [`../../docs/theory.md`](../../docs/theory.md)
- Lean proofs, axiom audits and executables: the enclosing Lake project, described in [`../README.md`](../README.md)
- [TaskMem 1.0.0 finite theory API and Rust checks](../../docs/operations.md)

## Build

From this directory, with standard TeX Live packages:

```sh
pdflatex -interaction=nonstopmode -halt-on-error causal_memory.tex
bibtex causal_memory
pdflatex -interaction=nonstopmode -halt-on-error causal_memory.tex
pdflatex -interaction=nonstopmode -halt-on-error causal_memory.tex
pdflatex -interaction=nonstopmode -halt-on-error causal_memory.tex
```

`plot_memory_families.py` reproduces `figures/memory_families.{pdf,png,json}` using NumPy and Matplotlib. That figure illustrates Gauss--Legendre quadrature of $1/(a+1)$ and is not an empirical agent benchmark.

## Scope and verification

- **Lean-verified results:** Binary retrospective capacity for $\rho\le 1/2$ (fine error, clocked periodic sampler, and clockless stride-two), migration fiber bounds, scoped instruction interpretation, and fixed-time selection bounds cite their formal Lean declarations under `CausalMemory`.
- The manuscript extension proves that six states are necessary and sufficient at horizon two, decay 1/4 and tolerance 13/32. It also proves overlapping-regime capacity bounds, all-time demand selection under bounded adapted losses, and the rational simplex mass-error bound. The inventory links each mathematical result to its assumptions, Lean declarations and executable evidence. [Proof coverage](../../docs/theory.md#manuscript-proof-coverage)
- The archived diagnostic contains 138 records and 134 grounded queries. Across eight budgets the four sound policies produced 2,438 correct Boolean answers, 1,850 abstentions and zero wrong answers. The fixture exercises append-only admissions. Section 7 gives a separate example of an expired revision after redaction. [Workload and results](../../docs/evaluation.md)
- The centered-moment bound assumes outward enclosures throughout a merge. Section 8 documents the original subnormal-input failure and its version-two regression check.
- Section 8.1 measures metric recall on two 100,000-row fixtures and six-bit register throughput over 10,000 updates. The measurements are historical. The Rust checkout includes tests for metric ranking and model recovery. [Method](../../docs/evaluation.md#binary-storage-measurements)
- `MANIFEST.json` records file sizes and SHA-256 digests for this directory.
