# Causal Memory Under Future Tasks

Unified manuscript covering retrospective capacity, demand-learning, migration, scoped interpretation, revision-consistent keyed evidence, prototype quantization bounds, and controlled synthetic evaluation.

- [Compiled manuscript (PDF)](causal_memory.pdf)
- Source: [`causal_memory.tex`](causal_memory.tex)
- Bibliography: [`references.bib`](references.bib)
- Analytical temporal-kernel figure: [`figures/memory_families.pdf`](figures/memory_families.pdf) (reproduced by [`plot_memory_families.py`](plot_memory_families.py))
- Paper-to-code mapping and Rust verification stack (Anneal, Verus, Ephyra, Tear): [`../../docs/theory.md`](../../docs/theory.md)
- Finite theory API and Rust checks: [`../../docs/operations.md`](../../docs/operations.md)

## Build

From this directory, with standard TeX Live packages:

```sh
pdflatex -interaction=nonstopmode -halt-on-error causal_memory.tex
bibtex causal_memory
pdflatex -interaction=nonstopmode -halt-on-error causal_memory.tex
pdflatex -interaction=nonstopmode -halt-on-error causal_memory.tex
pdflatex -interaction=nonstopmode -halt-on-error causal_memory.tex
```

`plot_memory_families.py` reproduces `figures/memory_families.{pdf,png,json}` using NumPy and Matplotlib. That figure illustrates Gauss-Legendre quadrature of $1/(a+1)$ and is not an empirical agent benchmark.

## Verification and scope

- **Rust formal verification:** TaskMem 2.0.0 verifies its core implementation directly in Rust using Google Anneal (`crates/taskmem-scalar/`, `proofs/anneal/`), Verus (`crates/taskmem-core/` including evidence, dyadic summaries, register arenas, scoped profiles, demand/Smith probe ordering, `BitShiftRegister`, folded clockless registers, and the stride-two pair codec), Ephyra (`crates/taskmem-ephyra/`), and Tear (`crates/taskmem-tear-host/`).
- **Correspondence fixtures:** Checked-in arithmetic, six-state, and packed-register reference fixtures run on every `cargo test` invocation via `tests/proof_correspondence.rs`, `tests/register_refinement.rs`, and `tests/theory_extensions.rs`.
- **Synthetic diagnostics:** The archived keyed-evidence diagnostic contains 138 records and 134 grounded queries (2,438 correct Boolean answers, 1,850 abstentions, and zero wrong answers across eight read caps). Grounding and configuration pilots are documented in [`../../docs/evaluation.md`](../../docs/evaluation.md).
- `MANIFEST.json` records file sizes and SHA-256 digests for this directory.
