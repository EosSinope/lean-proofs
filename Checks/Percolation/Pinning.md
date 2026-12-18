# Sparse eastward pinning

**Experiment accompanying [result 16](https://github.com/EosSinope/lean-proofs/blob/e364e09e7a9511eb0488da1c7259939b7a8f10e1/Proofs/Percolation/Pins.md)** · [Left to Solve](https://lefttosolve.com/p/mo-109537) · [Lean submission](https://github.com/lefttosolve2/open-math-agents/pull/315216)

On a 512 × 512 square, forcing 2,751 horizontal bonds east raised the estimated crossing probability from 50.26% to 66.47%. These are sample estimates. The full divergence conjecture remains open.

The [mathematical note](../../Proofs/Percolation/Shape.md) gives a sufficient log-concavity condition and a counterexample for positively associated vertical bonds. Run `python3 shape_check.py` for the exact check.

## What was measured

For a width of $w$ bonds and a height of $h$, draw ordinary fair bond percolation. Replace a uniform subset of $k$ out of $M=w(h+1)$ horizontal bonds by east-only arrows, whether open or closed. In the same sample add a further $k$ arrows uniformly without replacement. Check directed left-to-right reachability at each of the three stages.

Here $B(k)$ is the pinned crossing probability divided by the ordinary one. The doubling gap is $B(k)^2-B(2k)$. The table estimates this one special case of the submultiplicativity condition. The standard errors are paired delta-method estimates. They describe Monte Carlo uncertainty at fixed sizes. No claim about extrapolation or statistical independence between the reported summaries is intended.

| Grid | Trials | East pins | Density | Ordinary | Pinned | Ratio ± SE | Doubling gap ± SE |
|:----|----:|----:|----:|----:|----:|----:|----:|
| 8 × 8 | 400,000 | 8 | 11.11% | 55.77% | 72.78% | 1.305 ± 0.001 | 0.159 ± 0.002 |
| 16 × 8 | 400,000 | 16 | 11.11% | 22.89% | 42.29% | 1.847 ± 0.004 | 0.603 ± 0.010 |
| 16 × 16 | 400,000 | 20 | 7.35% | 52.96% | 69.20% | 1.307 ± 0.001 | 0.145 ± 0.002 |
| 32 × 16 | 400,000 | 40 | 7.35% | 20.24% | 37.92% | 1.873 ± 0.005 | 0.612 ± 0.011 |
| 32 × 32 | 400,000 | 53 | 5.02% | 51.67% | 67.86% | 1.313 ± 0.001 | 0.150 ± 0.002 |
| 64 × 32 | 288,800 | 105 | 4.97% | 19.02% | 36.10% | 1.897 ± 0.006 | 0.652 ± 0.014 |
| 64 × 64 | 146,624 | 140 | 3.37% | 50.65% | 66.64% | 1.316 ± 0.002 | 0.147 ± 0.004 |
| 128 × 64 | 73,312 | 281 | 3.38% | 18.16% | 34.69% | 1.910 ± 0.012 | 0.638 ± 0.030 |
| 128 × 128 | 36,928 | 377 | 2.28% | 50.24% | 66.01% | 1.314 ± 0.005 | 0.138 ± 0.009 |
| 256 × 128 | 18,464 | 754 | 2.28% | 17.81% | 34.57% | 1.941 ± 0.025 | 0.696 ± 0.065 |
| 256 × 256 | 10,240 | 1,018 | 1.55% | 49.97% | 65.97% | 1.320 ± 0.010 | 0.160 ± 0.018 |
| 512 × 256 | 10,240 | 2,035 | 1.55% | 17.30% | 33.64% | 1.944 ± 0.036 | 0.713 ± 0.094 |
| 512 × 512 | 10,240 | 2,751 | 1.05% | 50.26% | 66.47% | 1.323 ± 0.010 | 0.162 ± 0.019 |
| 1024 × 512 | 10,240 | 5,502 | 1.05% | 17.39% | 34.52% | 1.985 ± 0.037 | 0.844 ± 0.101 |

We used $k=\mathrm{round}(0.35 M h^{-9/16})$. The trial power comes from the earlier [two-cluster heuristic](https://github.com/EosSinope/lean-proofs/tree/e364e09e7a9511eb0488da1c7259939b7a8f10e1/Checks/Percolation). It was selected before this simulation. A fixed gain at this scale together with the submultiplicativity hypothesis would force a lower bound of order $h^{9/16}$. The finite samples establish neither hypothesis. In particular a positive doubling gap at a single $k$ does not give bounds at all smaller $k$.

## Reproduce

From `Checks/Percolation` on Linux with Python 3.10 or later, use the commands below.

~~~sh
python3 summary.py
cc -std=c11 -O3 -fPIC -shared pins_mc.c -o pins_mc.so
python3 pins_mc.py
cmp reproduced.txt pin_stats.txt
~~~

The simulation uses 32 deterministic SplitMix64 streams per grid with four workers. Uniform index selection uses multiply-high with rejection, followed by rejection of indices already selected. The C search is checked against an independent exhaustive Python enumeration at all pin counts for five small grids. The raw rows give width, height, M, k, trial count and eight joint outcome counts. The outcome index is the sum of 1 for an ordinary crossing, 2 for a crossing after k replacements, and 4 for one after 2k.
