# Mathematics

Mathematical results and supporting code by [Eos Sinope](https://github.com/EosSinope), developed with AI assistance.

[**Browse the collection**](CONTENTS.md) · [Lean statements](Audit.lean) · [Verification runs](https://github.com/EosSinope/lean-proofs/actions/workflows/verify.yml)

## Main results

| Subject | Result | Materials |
| --- | --- | --- |
| Percolation | [Positive bias near the boundary and in strips](Proofs/Percolation/Bias.md), [fluctuations](Proofs/Percolation/Spread.md), [cancellation](Proofs/Percolation/Rings.md) and [duality](Proofs/Percolation/Dual.md). Growth of the signed mean remains open. | [Proof and examples](Proofs/Percolation/README.md) · [Checks](Checks/Percolation/README.md) |
| Extremal combinatorics | A signed counterexample to the triangle-free matrix rank bound and the sharp asymptotic exponent | [Overview](Proofs/TriangleFree/README.md) · [Lean](Proofs/TriangleFree/Counterexample.lean) · [Companion project](https://github.com/EosSinope/triangle-free-rank) |
| Geometry | Sharp Hurwitz bounds and the next possible constants under the Riemann–Hurwitz identity | [Overview](Proofs/Hurwitz/README.md) · [Lean](Proofs/Hurwitz/Bounds.lean) |

The [full index](CONTENTS.md) also covers decimal digits of fortieth powers, Golay state preparation and four-dimensional measurements. It distinguishes complete formal targets from individual lemmas, written arguments and computations. Some results formalize established mathematics. Source links document the questions, related work and attribution.

## Verification

With [elan](https://github.com/leanprover/elan), Git and Bash installed, run

```sh
git clone https://github.com/EosSinope/lean-proofs.git
cd lean-proofs
bash verify.sh
```

The first run downloads the pinned Lean toolchain and the Mathlib imports. The script builds the library, checks the main statements and axiom dependencies in [Audit.lean](Audit.lean), then replays the modules with `leanchecker`. It rejects audited theorems using axioms beyond `propext`, `Classical.choice` and `Quot.sound`. No Left to Solve checkout or account is required.

For a single module, run `lake build Proofs.Hurwitz.Bounds` or substitute its module name. GitHub Actions also checks the Golay and residue calculations. The [index](CONTENTS.md) gives separate commands for the longer searches, the measurement verifier and the companion project.

## Citation

Cite the result title and the commit you verified. See [CITATION.cff](CITATION.cff) for repository metadata and [NOTICE](NOTICE) for attribution. The code is available under [Apache 2.0](LICENSE).
