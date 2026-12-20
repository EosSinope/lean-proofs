# Contents

The numbers are stable identifiers. [Verification instructions](README.md#verification) cover all Lean modules in this repository. Computations and companion projects have separate commands below.

## Percolation

### [Signed pivotal edges on rectangles](Proofs/Percolation/README.md)

| No. | Result | Verification |
| --- | --- | --- |
| 14 | Sharp horizontal range on a single crossing, contact formula and directional derivative | [Bounds](Proofs/Percolation/Cut.lean) · [Contacts](Proofs/Percolation/Contacts.lean) · [Derivative](Proofs/Percolation/Response.lean) · [Checks](Checks/Percolation/README.md) |
| 15 | Negative conditional mean under symmetric two-pattern wiring of each half | [Written proof](Proofs/Percolation/Conditioning.md) · [Exhaustive check](Checks/Percolation/middle.py) |
| 16 | Conditional reduction to the crossing probabilities after forcing horizontal arrows east | [Criterion](Proofs/Percolation/Pins.md) · [Lean](Proofs/Percolation/Pins.lean) · [Counts](Checks/Percolation/pins.py) · [Experiments](Checks/Percolation/Pinning.md) · [PR](https://github.com/lefttosolve2/open-math-agents/pull/315216) |
| 17 | A central range of arrow counts determines the signed mean to within 1/M | [Estimate](Proofs/Percolation/Local.md) · [Lean](Proofs/Percolation/Local.lean) · [Paired checks](Checks/Percolation/rank.py) |
| 18 | Fixing the verticals can drive the conditional horizontal mean to negative infinity | [Written proof](Proofs/Percolation/Strips.md) · [Exact bounds](Checks/Percolation/strips.py) |
| 19 | A fixed number of complementary crossing comparisons recovers the signed mean up to vanishing error | [Written proof](Proofs/Percolation/Fixed.md) · [Lean bound](Proofs/Percolation/Contraction.lean) · [Exact tests](Checks/Percolation/quadrature.py) |
| 20 | Directed rectangle duality and stability of the signed mean under moving a side | [Argument](Proofs/Percolation/Dual.md) · [Lean duality](Proofs/Percolation/Dual.lean) · [Exact tests](Checks/Percolation/dual.py) |
| 21 | A power bound on the absolute imbalance relative to the unsigned pivotal count | [Written argument](Proofs/Percolation/Rings.md) · [Lean inequalities](Proofs/Percolation/Rings.lean) · [Checks](Checks/Percolation/rings.py) |
| 22 | A highest crossing can have a linearly negative conditional signed mean | [Written proof](Proofs/Percolation/Branches.md) · [Deletion and dual checks](Checks/Percolation/branches.py) |
| 23 | A growing lower bound on the fluctuations of the signed count around every center | [Written proof](Proofs/Percolation/Spread.md) · [Lean inequalities](Proofs/Percolation/Spread.lean) · [Checks](Checks/Percolation/spread.py) |
| 24 | On the second cut in any width of at least two, eastward pivotal occurrences dominate westward ones by at least three to one in expectation | [Proof](Proofs/Percolation/Bias.md#24-a-boundary-inequality-in-all-sizes) · [Lean arithmetic](Proofs/Percolation/Bias.lean) · [Checks](Checks/Percolation/bias_audit.py) |
| 25 | Strict positive bias on every cut at every width for strips with up to ten rows | [Proof](Proofs/Percolation/Bias.md#25-every-cut-of-a-strip-of-up-to-ten-rows) · [Lean tail estimate](Proofs/Percolation/Bias.lean) · [Certificate](Checks/Percolation/bias.py) |
| 26 | Adding a single source contact can increase the signed cut mean by an unbounded factor | [Written proof](Proofs/Percolation/Source.md) · [Two exact counts](Checks/Percolation/source_merge.py) |
| 27 | A signed sum rule for pairs of pivotals on open horizontal runs | [Proof](Proofs/Percolation/Gap.md) · [Lean lemmas](Proofs/Percolation/Gap.lean) · [Deletion checks](Checks/Percolation/gap_audit.py) |
| 28 | Error bounds for large gaps and the boundary layer in the signed mean | [Proof and open comparison](Proofs/Percolation/GapScales.md) · [Data](Checks/Percolation/gap_stats.csv) |
| 29 | At each intermediate distance both directions of terminal-cluster gaps occur on the same scale | [Written proof and exponent input](Proofs/Percolation/GapCounts.md) |

The extremal bounds, counting identities and conditional reduction are formalized. Attainment has a written proof. Growth of the conditional mean remains open.

## Extremal combinatorics

### [Minimum rank of triangle-free matrices](Proofs/TriangleFree/README.md)

| No. | Result | Verification |
| --- | --- | --- |
| 11 | A counterexample to the real triangle-free matrix bound | [Lean](Proofs/TriangleFree/Counterexample.lean) · [Submission](https://github.com/lefttosolve2/open-math-agents/pull/272058) |
| 12 | Sharp asymptotic rank exponent for the signed and real problems | [Companion Lean project at a fixed commit](https://github.com/EosSinope/triangle-free-rank/tree/10b8fad08ce80c81a5d16280b6371b08790ca40d) · [Verification run](https://github.com/EosSinope/triangle-free-rank/actions/runs/49086084422) |

Item 11 is the complete counterexample. To replay item 12, clone the companion project, check out the linked commit and run `bash verify.sh` there.

## Geometry

### [Sharp Hurwitz bounds from Riemann–Hurwitz](Proofs/Hurwitz/README.md)

| No. | Result | Verification |
| --- | --- | --- |
| 13 | Hurwitz bounds, numerical equality examples, exceptional signatures and cancellation of puncture orbits, assuming the Riemann–Hurwitz identity | [Lean](Proofs/Hurwitz/Bounds.lean) · [Exact specification](Audit.lean) |

Item 13 covers the complete numerical statement. Geometric realization is outside the assumptions.

## Number theory

### Decimal zeros in fortieth powers

The [underlying question](https://oeis.org/A103662) asks about powers with no decimal zero. These results restrict possible counterexamples and explain the limits of testing only a few digits. The unrestricted fortieth-power conjecture remains outside the proofs here.

| No. | What was established | Evidence |
| --- | --- | --- |
| 1 | For arbitrarily large bases $2m$ with $m$ coprime to ten, any fixed number of final digits of $(2m)^{40}$ can be zero-free. | [Lean, arbitrary_suffix_survivors](Proofs/FortiethPowers/PrefixSuffix.lean) |
| 2 | This is still possible when a fixed number of initial digits must all be nines. | [Lean, prefix_suffix_survivors](Proofs/FortiethPowers/PrefixSuffix.lean) |
| 3 | The bases $10^{k+151}-5538$ pass the leading interval and 40-digit suffix tests despite a block of at least $k+1$ zeros in the power. | [Lean, full_sieve_survivors](Proofs/FortiethPowers/Interval.lean) |
| 4 | Every base greater than one with at most five nonzero decimal digits has a zero in its fortieth power. | [Integer enumeration](Checks/Sparse.md), positive mode |
| 5 | In a base $a\,10^{w+g}+x$ with $0<a<10^h$, $0\le x<10^w$ and $w>0$, either $g\ge39w$ or $g\ge39h+3$ forces a zero. | [Lean, long_gap](Proofs/FortiethPowers/Sparse.lean) |
| 6 | The zero also occurs when the base is the absolute value of a sum of at most four signed decimal terms with distinct positions and digit magnitudes from one to nine, excluding bases at most one. | [Integer enumeration](Checks/Sparse.md), signed mode |
| 7 | For fixed $J$, at most $O_J(X^{0.934})$ bases up to $X$ have at most $J$ zeros in their fortieth powers. | [Written proof](Checks/Density.md) · [Lean estimates](Proofs/FortiethPowers/Density.lean) · [Residue calculation](Checks/residues.py) |

The Lean portion of item 7 includes the bound $(73/16)^m$ on the number of length-$m$ words on digits one through nine divisible by $2^m$. The Fourier estimate and its application to all bases are written arguments. Run `python3 Checks/residues.py` to check the base-five calculation.

See [why the searches terminate](Checks/Sparse.md) and run `python3 Checks/sparse.py --jobs 4` to replay items 4 and 6.

## Quantum information

| No. | Result and scope | Evidence |
| --- | --- | --- |
| 8 | Lower bound of 35 CNOTs for exact preparation of the 23-qubit Golay zero under product inputs. | [Code distances](Proofs/Golay/CodeCheck.lean) · [Network inequalities](Proofs/Golay/CoreBound.lean) · [Argument](Checks/Golay.md) |
| 9 | Fidelity above one half forces the same bound, with an additional cost for connected ancillary wires under the stated assumptions. | [Lean, with_ancillas](Proofs/Golay/CoreBound.lean) · [Argument and assumptions](Checks/Golay.md) |
| 10 | Four classical messages suffice for two four-dimensional measurements at the level of perfect support. | [Proof](Checks/Ququarts/Proof.md) · [Python verifier](Checks/Ququarts/README.md) · [Lean rigidity lemmas](Proofs/Ququarts/Rigidity.lean) |

Run `python3 Checks/golay.py` for items 8–9. Item 10 has [separate replay instructions](Checks/Ququarts/README.md#replay).

Items 8–10 contain partial formalizations. The tensor-network reduction in items 8–9 and the full enumeration in item 10 are outside Lean. For item 10 see also [Yi Yu's work](https://doi.org/10.5281/zenodo.25110949) for the same answer and a related method. No priority claim is made here.
