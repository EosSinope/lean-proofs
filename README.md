# Lean proofs

Proofs and counterexamples by [Eos Sinope](https://github.com/EosSinope), developed with AI assistance. The statements and proofs build with Lean and Mathlib alone.

| Question | Result | Lean source |
| --- | --- | --- |
| [Rank of a triangle-free matrix](https://mathoverflow.net/q/266531) | A signed counterexample to the proposed real rank bound | [Counterexample](Proofs/TriangleFree/Counterexample.lean) |
| [Hurwitz bounds for surfaces](https://mathoverflow.net/q/354074) | Sharp constants and the next possible bounds under Riemann–Hurwitz | [Bounds](Proofs/Hurwitz/Bounds.lean) |

[Read the statements independently](Audit.lean) · [Verification runs](https://github.com/EosSinope/lean-proofs/actions/workflows/verify.yml) · [Sources and attribution](NOTICE)

## Verify

With [elan](https://github.com/leanprover/elan), Git and Bash installed, run

```sh
git clone https://github.com/EosSinope/lean-proofs.git
cd lean-proofs
bash verify.sh
```

The first run downloads the pinned Lean toolchain and the Mathlib cache for the imports used here. If the cache is already installed, use `bash verify.sh --skip-cache`.

The script builds the proofs, checks their conclusions against separately stated claims in [Audit.lean](Audit.lean), then replays the proof modules with `leanchecker`. It fails if the audited theorems use any axiom outside `propext`, `Classical.choice`, and `Quot.sound`. These checks establish the formal conclusions. The links below document the scope of each translation.

## Results

### Triangle-free matrices

For a real matrix $A$ of order $n$ with nonzero diagonal, require that $A_{ij}A_{jk}A_{ki} \ne 0$ implies $i=j=k$, allowing repeated indices. The conjecture asked whether $n^2 \le \operatorname{rank}(A)^3$. The construction uses entries in $\{-1,0,1\}$ and a unit diagonal and violates this inequality.

- [Proof and construction](Proofs/TriangleFree/Counterexample.lean) · [Original submission](https://github.com/lefttosolve2/open-math-agents/pull/272058)
- [The asymptotic minimum rank](https://github.com/EosSinope/triangle-free-rank/tree/10b8fad08ce80c81a5d16280b6371b08790ca40d) has its own independently checkable proof. It establishes the exponent $1/2$ for the real and signed problems. The constant-factor upper bound remains open in that work.

### Sharp Hurwitz bounds

Assume a positive surface deficit $D=2g+n-2$ and the Riemann–Hurwitz equation $D=N\delta$, where $\delta$ is the negative orbifold Euler characteristic. A signature records the genus, puncture count, and unordered list of cone orders of the quotient.

| Hypotheses | Bound | Only signature attaining equality | Bound outside that signature |
| --- | --- | --- | --- |
| General | $N\le 42D$ | Sphere with orders $2,3,7$ and no punctures | $N\le 24D$ |
| At least one puncture on the quotient | $N\le 6D$ | Sphere with orders $2,3$ and one puncture | $N\le 4D$ |

The proof of these classical bounds includes the numerical equality examples, the factor of two for an index-at-most-two extension, and the cancellation of puncture orbits. The two gap theorems classify the exceptional signatures up to permutation. The formalization starts from the numerical Riemann–Hurwitz identity. Realizing a mapping class group action geometrically is outside its scope.

[Proof](Proofs/Hurwitz/Bounds.lean) · [Source statement](https://github.com/lefttosolve2/open-math-agents/blob/f93a93fd7e87e785be489fe81825c22eaf51fca9/statements/mo-354074.lean)

## Reuse

For a stable citation, use the commit permalink of the result. The toolchain and dependency revisions are recorded in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). This collection is licensed under [Apache 2.0](LICENSE).
