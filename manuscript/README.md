# TaskMem manuscript and proofs

This directory is one Lake project. It holds the paper *Causal Memory Under Future Tasks*, every Lean proof behind it, and the Lean executables that TaskMem can build. It combines the Python reference's `paper/` directory with its four Lean trees: `taskmem/formal/`, `taskmem/lean/`, `taskmem/bounded/` and `taskmem/manuscript/`. [ATTRIBUTION.md](ATTRIBUTION.md) maps each file to its origin.

## Contents

| Path | Contents |
| --- | --- |
| [`paper/`](paper/README.md) | The LaTeX source, bibliography, figure script, compiled PDF, validation record and file manifest. |
| `CausalMemory.lean`, `CausalMemory/` | Library `CausalMemory`: retrospective capacity, demand learning, migration, evidence, scoped interpretation, profile reduction and task status. |
| `TaskMemManuscript.lean`, `TaskMemManuscript/` | Library `TaskMemManuscript`: the manuscript extension, including the exact pair-band minimum at all positive even horizons, overlapping capacity, anytime demand and simplex quantization. |
| `WordPacking.lean`, `Bounded.lean`, `PaperRefinement.lean` | Library `TaskMemBounded`: the packed register kernel and its refinement to the paper's register (namespace `TaskMemBounded`). |
| `ScopedMemoryCLI.lean` | Root of the `interpret` executable. |
| `ProfileBridge.lean` | Root of the `profile` executable, built by `taskmem build-profile`. |
| `Bounded.lean` | Also the root of the `bounded` executable, the packed register engine built by `taskmem build-register`. |
| `scripts/` | Three axiom audits, the WSL check, a packing replay, an integer cover search for four clockless minima and the optional SAT replay. |
| `examples/` | Executable examples that the conformance scripts run and compare with the implementation. |

## Build

The toolchain is pinned in [`lean-toolchain`](lean-toolchain) (Lean 4.34.1). [`lake-manifest.json`](lake-manifest.json) pins mathlib at `v4.34.1` (commit `d13f23b723b8a846827a245b89c10fc7d3f11612`) and its dependencies. Do not run `lake update`.

To build offline, place the pinned, precompiled packages in `.lake/packages/` (for example, copy them from another checkout with the same manifest, or run `lake exe cache get` once while online). Then run:

```sh
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/AuditManuscript.lean
lake env lean scripts/AuditRefinement.lean
```

`lake build` compiles all three libraries, including every `CausalMemory` submodule, and the executables `interpret`, `profile` and `bounded`. Each audit fails if a declaration in its namespace is unsafe or uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`:

- `Audit.lean` checks the modules under `CausalMemory` that the `CausalMemory` root imports.
- `AuditManuscript.lean` checks the modules under `TaskMemManuscript`.
- `AuditRefinement.lean` checks the theorems in namespace `TaskMemBounded`. It is the audit that `scripts/check-register-wsl` ran in the Python reference.

On WSL, `scripts/check-wsl` checks the `CausalMemory` modules one at a time inside a memory-limited user service.

The Python reference builds `bounded` and `profile` from small standalone projects that need no mathlib. In this project they share the lakefile, so `lake build bounded` and `lake build profile` require the mathlib packages too.

## Clockless minima and live comparison

The [folded sampler](TaskMemManuscript/FoldedSampler.lean) proves a finite decoding criterion for every positive stride throughout its separated tolerance band. For any positive horizon D with `1 - (1-rho)*rho^(D-1) <= 2*epsilon < 1`, its exact clockless minimum is 2(D+1) states.

[Theorem 4.13](paper/causal_memory.pdf#page=18) proves the exact clockless minimum `2^(m+2) - 2` throughout `1 - (1-rho)*rho <= 2*epsilon < 1 - 2*rho^2` at every positive even horizon `D = 2m`.

The Lean theorem [`TagBand.exact_pairs`](TaskMemManuscript/PairCapacity.lean) proves existence and minimality. Its lower bound `TagBand.pair_lower` starts from the real-valued accuracy requirement on every history and admissible age. The proof restricts to reachable states and counts conflicts that survive a common continuation. [PairPacking](TaskMemManuscript/PairPacking.lean) gives the shared counting lemmas.

| Adjacent opposite forced bits | Proof of the lower bound |
| --- | --- |
| Possible in both directions | [PairPositive](TaskMemManuscript/PairPositive.lean) separates the two families even when a run has odd length. |
| Possible in neither direction | [PairGaps](TaskMemManuscript/PairGaps.lean) counts the classes with an unforced age. [PairProjection](TaskMemManuscript/PairProjection.lean) proves the additional counts for even and odd projections. |
| Possible in one direction | [PairShort](TaskMemManuscript/PairShort.lean) and [PairMixed](TaskMemManuscript/PairMixed.lean) combine the two arguments and cover the short runs. |

The executable [packed register](TaskMemManuscript/FoldedPacking.lean) maps sample words and countdowns to a dense range of integers. `payload_bijective` proves this correspondence, `advance_payload` proves the update for arbitrary chronological batches and `packed_accurate` bounds the error of the actual two-value decoder. `pair_code_iff` gives the unique stride-two representation from the output bit contract. [Implementation checks](../docs/theory.md#how-the-packed-register-implements-the-sampler) describe the separate Rust proofs and their limits.

After building, the manuscript audit above also checks existence at 126 states and impossibility at 125 for horizon ten, decay 1/4 and tolerance 13/32. To replay the sampler, codec and seven capacity modules through the Lean kernel, run from this directory.

```sh
lake env leanchecker -v TaskMemManuscript.FoldedPacking TaskMemManuscript.FoldedSampler \
  TaskMemManuscript.PairCapacity TaskMemManuscript.PairGaps \
  TaskMemManuscript.PairMixed TaskMemManuscript.PairPacking TaskMemManuscript.PairPositive \
  TaskMemManuscript.PairProjection TaskMemManuscript.PairShort
```

For finite cross-checks use Python 3.10 or later.

```sh
python3 -B scripts/check_pair_packing.py
python3 -B scripts/check_pair_covers.py --tables
```

The packing replay checks 2,436 cases over even horizons 4 through 16. For each pattern it checks that the assumed runs and the input pairs justify the required bits or gap. It checks incompatibility across each family and traverses every reachable pair of folded state and suffix.

The cover replay follows Appendix D. The first matrix counts covers by longest forced run after a switch. The second handles the case where both run lengths vanish. It checks horizons 2 through 8 and compares the pruning rule with direct enumeration of 511 small families.

A separate optional SAT computation cross-checks horizons two and four with a pinned solver.

```sh
uv run --no-project --with python-sat==1.9.dev27 python scripts/check_pair_minimum.py
```

The script constructs the clauses, validates the refutation by reverse unit propagation, and checks the matching folded sampler by exhaustive traversal. The encoding and Python checker are outside the Lean audit. The Rust comparison with live Lean tables runs from the repository root after `lake build`.

```sh
RUSTUP_TOOLCHAIN=1.100.1 cargo verus verify -p taskmem-core
TASKMEM_LEAN_PROJECT="$PWD/manuscript" cargo test --offline --locked --test theory_extensions -- --include-ignored --nocapture
```

The same test prints the table inputs and exact rational outputs for [selection under drift](TaskMemManuscript/SelectionCertificate.lean). [The finite API](../docs/operations.md#observed-gap-certificate) details the weight and spending assumptions.

## Paper

```sh
cd paper
latexmk -pdf -halt-on-error causal_memory.tex
```

[`paper/MANIFEST.json`](paper/MANIFEST.json) lists the size and SHA-256 digest of each paper file. [`paper/VALIDATION.json`](paper/VALIDATION.json) records the source checks and the build.

## Integrity

[`SHA256SUMS`](SHA256SUMS) lists every tracked file in this directory except itself. Build products under `.lake/` and LaTeX by-products are excluded. Check it with:

```sh
sha256sum -c SHA256SUMS
```
