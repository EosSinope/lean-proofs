# Checks for the signed pivotal count

[Theorems, proofs and diagrams](../../Proofs/Percolation/README.md) · [Problem](https://lefttosolve.com/p/mo-109537) · [Aggregate data](measurements.csv)

## Reproduction

Run these commands from the repository root with Python 3.10 or later. The contact sampler also uses a C11 compiler on Linux. It builds a temporary shared library. Set the CC environment variable to a compiler path if needed.

```sh
cd Checks/Percolation
python3 extrema.py
python3 direct.py
python3 pins.py --full
python3 rank.py --full
python3 rank.py
python3 strips.py
python3 quadrature.py --full
python3 dual.py --full
python3 rings.py
python3 branches.py
python3 spread.py
python3 bias.py 10
python3 bias_audit.py
python3 source_merge.py
python3 gap_audit.py
cc -std=c11 -O3 -fPIC -shared gap.c -o gap.so
python3 gap_stats.py
python3 transfer.py 8
python3 repeat.py
python3 repeat.py --repeat
```

- **extrema.py** builds and checks both extremal examples by actual edge deletion for widths 2–18 and heights 1–18. Run `python3 draw.py` to regenerate the figure.
- [**Sparse pinning experiments**](Pinning.md) report 14 paired estimates up to 1024 × 512 and an exact check of the correlated counterexample.
- **gap_audit.py** counts [signed gaps and pivotal pairs](../../Proofs/Percolation/Gap.md) by endpoint, length and direction on all 25 shapes in the indicated enumeration. Boundary vertical bonds are suppressed.
- **gap_stats.py** reproduces [the scale checks](gap_stats.csv) with fixed seeds. The two G columns are sums over all trials, counting zero on crossings. For each trial d is twice the signed count through distance r minus the count through twice that distance. The last two columns give the estimate and standard error for the mean of d divided by 2r. Scales from the same rectangle use the same samples. The code uses full rows before trimming.
- **source_merge.py** compares primal and dual counts for [the extra source example](../../Proofs/Percolation/Source.md).
- **bias.py** certifies the strict minimum over live partitions for every remaining length, with up to ten rows. The last two sizes account for most of the runtime. Run without Python optimization since the inequalities use assertions. See [the tail proof](../../Proofs/Percolation/Bias.md).
- **bias_audit.py** checks small wirings by deletion, then compares the sum over cuts with the full transfer.
- **spread.py** checks [fluctuations of the signed count](../../Proofs/Percolation/Spread.md) by deleting bonds in 252 configurations and counting outcomes in 8,384 shifted walks.
- **branches.py** checks the [highest-path construction](../../Proofs/Percolation/Branches.md) on 45 square layouts and 123,008 lower configurations.
- **rings.py** checks [signed cancellation](../../Proofs/Percolation/Rings.md) on a four-port annulus and computes absolute imbalances by deletion on seven rectangles.
- **dual.py** tests [directed rectangle duality](../../Proofs/Percolation/Dual.md) with a path search, a rank transfer and an undirected pivotal count. The full run checks 64 rectangles.
- **quadrature.py** tests the [fixed comparison rule](../../Proofs/Percolation/Fixed.md) with one, two and three pairs against independent counts. The full run checks 45 grids. The default checks 21.
- **strips.py** checks the [fixed-vertical counterexample](../../Proofs/Percolation/Strips.md) by exhaustive enumeration on three small geometries and rational bounds on six larger ones.
- **rank.py** checks [the paired-rank formula](../../Proofs/Percolation/Local.md) with exact fractions or reads 14 recorded histograms. See the linked proof for C simulation and replay commands.
- **pins.py** checks [the pinning criterion](../../Proofs/Percolation/Pins.md) with exact fractions on 75 rectangles or 101 with `--full`. Requires Python 3.10 or later.
- **direct.py** enumerates open edges in Gray code order and removes each open bond to determine whether it is pivotal. It checks ten small rectangles against the transfer method. For the larger cases it omits vertical edges on the left and right sides. These edges can be removed without changing a crossing or its pivotal bonds.
- **transfer.py** uses arbitrary-precision integers. It reports width, height, crossing count, rightward and leftward pivotal counts, conditional signed mean and elapsed seconds. The counts omit the two sides' vertical bonds. Multiply the first three counts by $4^h$ to restore them. The ratio is unchanged.
- **repeat.py** checks the C contact counter exhaustively on six small grids. By default it then reads the recorded integer aggregates to print the estimates. With `--repeat` it reruns all fifteen sampled cases and requires an exact match of every aggregate. This can take several minutes.

The underlying Lean proofs are checked by the [repository verification procedure](../../README.md#verification). The numerical programs and the general construction of the extremizers are separate checks.

## Exact transfer

A state records the connected components on the active column, with label zero reserved for the wired left side. For an unmarked state there is one additional operation when a horizontal edge is closed. Mark its two endpoint components in order. Discard a marked state when the components merge or an unconnected mark disappears behind the frontier.

At the last column a marked configuration contributes if one mark reaches the left side, the other reaches the right, and the two sides are disconnected. The order distinguishes the two signs. Inserting the marked bond is the inverse of deleting the corresponding pivotal. This counts occurrences, so a crossing configuration with several pivotals contributes several times.

| Square side | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Exact ratio, rounded | 0.66667 | 1.13953 | 1.52248 | 1.84962 | 2.13938 | 2.40232 | 2.64495 | 2.87157 |

A useful regression case is the full 3 by 2 grid. It has 65,536 crossings, 122,624 rightward and 32 leftward horizontal pivotal occurrences, and 11,328 vertical pivotals of each sign. The conditional signed mean is $3831/2048$.

## Sampling larger rectangles

The simulator labels the two boundary clusters in each noncrossing sample. It counts contacts from left to right and from right to left along horizontal edges. Reflection cancels vertical terms in expectation. For each independent sample write $X$ for the signed contact count, zero on a crossing, and $Y$ for the crossing indicator. The target is $E[X]/E[Y]$. The estimate $r=\sum X/\sum Y$ has approximate standard error $\sqrt{\sum X^2+r^2\sum Y}/\sum Y$ by the delta method, since $XY=0$. The finite-sample ratio may be biased. No extrapolation error is included.

| Height | Square, estimate ± SE | Twice as wide, estimate ± SE |
| ---: | ---: | ---: |
| 8 | 2.872 ± 0.005 | 6.594 ± 0.014 |
| 16 | 4.359 ± 0.008 | 10.049 ± 0.023 |
| 32 | 6.487 ± 0.012 | 14.993 ± 0.035 |
| 64 | 9.631 ± 0.018 | 22.268 ± 0.087 |
| 128 | 14.335 ± 0.048 | 33.197 ± 0.263 |
| 256 | 21.187 ± 0.142 | 49.293 ± 0.789 |
| 512 | 30.055 ± 0.406 | 73.142 ± 2.364 |

The integer data include sums of signed and unsigned squares and the number of samples having a negative horizontal contact score. Each size uses 32 deterministic SplitMix64 streams. Repetition checks reproducibility.

## Why test a power of 9/16?

[Couvreur, Jacobsen and Vasseur, p. 27](https://arxiv.org/pdf/1704.02186#page=27) predict dimension $23/16$ for an antisymmetric two-cluster observable. See also [Tan et al.](https://arxiv.org/abs/1809.06650). Our observable involves a local pair and two macroscopic sides. If the bulk contribution per bond were of order $n^{-23/16}$ with a positive integrated amplitude and no dominant boundary term, summing over order $n^2$ bonds would give $n^{9/16}$. The final column of the sampling output divides the estimate by this trial power.

The geometry and boundary conditions differ from the cited papers. The transfer of that exponent, the sign of the integrated amplitude and control of the boundary are all unresolved. The data cannot establish the conjecture.
