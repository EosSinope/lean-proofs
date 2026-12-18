# Can a sparse set of eastward arrows raise the crossing probability?

**16 · Conditional reduction.** [Lean proof](Pins.lean) · [Independent check](../../Audit.lean) · [Exact counts](../../Checks/Percolation/pins.py) · [Original question](https://mathoverflow.net/q/109537)

The signed mean is exactly the proportional gain from forcing one uniformly chosen horizontal bond to point east, multiplied by the number of horizontal bonds. This gives a way to study divergence through two inequalities about crossing probabilities. **Both inequalities remain open in general.**

[Left to Solve PR #315216](https://github.com/lefttosolve2/open-math-agents/pull/315216) · [Shape criterion and correlated counterexample](Shape.md) · [Larger-grid experiments](../../Checks/Percolation/Pinning.md)

## One replacement

In the [original experiment](README.md), choose a uniform $k$-subset of the $M=w(h+1)$ horizontal bonds independently of the sample. Replace each chosen bond, open or closed, by an eastward arrow. All other bonds keep their original states. Write $P_k$ for the resulting crossing probability and $B(k)=P_k/P_0$.

For a fixed bond, a loss occurs precisely when it was open and pivotal westward. A gain occurs precisely when it was closed and opening it makes it pivotal eastward. Flipping the bond pairs these gains with the eastward open pivotals, with equal probability. Summing over choices, then cancelling vertical pivotals by horizontal reflection, gives

$$
\mathbb E[\mathrm{signedCount}\mid\mathrm{crossing}]=M(B(1)-1).
$$

The formal result `EastPins.single_pin` assumes a positive number of choices and a nonempty crossing event. The reflection proof adapts [TheBeems, reduction 1](https://github.com/lefttosolve2/open-math-agents/pull/285706).

## Many replacements

If $B(i+j)\le B(i)B(j)$ whenever $i,j>0$ and $i+j\le k$, then $B(k)\le B(1)^k$. Therefore

$$
 B(k)\ge e^c\quad\Longrightarrow\quad
 \mathbb E[\mathrm{signedCount}\mid\mathrm{crossing}]\ge c M/k.
$$

This is `EastPins.finite_bound`. The last step uses $1+x\le e^x$. In particular, the following two properties together suffice for the original limit. Fix any aspect ratio $a\ge 1$ and set $w=\lfloor an\rfloor$, $h=n$.

1. For all sufficiently large $n$, $B(i+j)\le B(i)B(j)$ for all positive $i,j$ with $i+j\le M$.
2. Some $c>0$ works for every $\varepsilon>0$. For all sufficiently large $n$ there is an integer $1\le k\le M$ with $k\le\varepsilon M$ and $B(k)\ge e^c$.

The order of quantifiers matters. The gain may depend on $a$, but it must stay bounded away from zero as the pin density decreases. The proof of `EastPins.sparse_limit` chooses $\varepsilon=c/\max(b,1)$ for any desired lower bound $b$.

## Exact checks

Run `python3 Checks/Percolation/pins.py --full` with Python 3.10 or later. Omit the flag for the first 75 rectangles. All probability comparisons use integers or exact fractions. Printed decimal bounds are rounded.

| Square side | Horizontal bonds | Fewest pins for 20% gain | Bound $M\log(1.2)/k$ | Signed mean |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 2 | 1 | 0.365 | 0.667 |
| 2 | 6 | 2 | 0.547 | 1.140 |
| 3 | 12 | 2 | 1.094 | 1.522 |
| 4 | 20 | 3 | 1.215 | 1.850 |
| 5 | 30 | 3 | 1.823 | 2.139 |
| 6 | 42 | 4 | 1.914 | 2.402 |
| 7 | 56 | 5 | 2.042 | 2.645 |

For heights 1 through 5 the widths range from 1 to $4h+3$. For heights 6 and 7 they range from 1 to $2h$. All 101 sequences $B$ were nondecreasing and log-concave. Since $B(0)=1$, multiplying the nonincreasing successive ratios proves property 1 on each tested rectangle. No finite list proves property 2.

### How to count all pin densities in one pass

Replace each unpinned horizontal bond by an independent fair arrow. This preserves $P_k$. In an exploration from the left, an edge only needs to be queried from an already reached endpoint to an unreached endpoint. Once queried, its opposite direction cannot enlarge the reached set. Both models give the same conditional probability for that query. See also [Grimmett, Proposition 2.1](https://www.statslab.cam.ac.uk/~grg1000/papers/rol.pdf#page=4).

Count crossing samples by the number $r$ of eastward arrows, writing $C_r$ for the counts with vertical bonds on the outer sides suppressed. A sample with $r$ eastward arrows is compatible with $\binom{r}{k}$ choices of the pinned set. Each compatible choice doubles its weight for every fixed arrow. Thus

$$
 B(k)=\frac{2^k\sum_{r=k}^M\binom rk C_r}{\binom Mk\sum_{r=0}^M C_r}.
$$

The transfer stores the directed reachability relation on the active column, marking vertices already reached from the left. When a horizontal arrow replaces a vertex, the new vertex inherits its incoming connections for an eastward arrow or outgoing connections for a westward arrow. A vertical connection joins both reachable sets and updates every row reaching either endpoint. Once the left side reaches no active vertex the state can be discarded. Polynomial coefficients are packed into integer blocks wider than the total number of random bits, so carries cannot cross blocks.

The checks compare the total and the first moment with the separate [undirected transfer](../../Checks/Percolation/transfer.py) on 35 rectangles. Five tiny grids also undergo direct enumeration of every absent, ordinary and east-only horizontal state at every pin count. The counts and the exploration argument in this section are outside Lean.
