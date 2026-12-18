# A small range of arrow counts determines the signed mean

**17 · Unconditional estimate and a sufficient condition for divergence.** [Lean](Local.lean) · [Independent statement](../../Audit.lean) · [Exact checks](../../Checks/Percolation/rank.py) · [Original problem](https://lefttosolve.com/p/mo-109537)

The signed mean can be recovered to error at most $1/M$ using a vanishing fraction of the $M+1$ possible horizontal arrow counts. The discarded terms can have either sign. **The growth of the remaining sum is open.**

## The exact statistic

Keep vertical bonds undirected and independently open with probability $1/2$. Point exactly $r$ out of $M=w(h+1)$ horizontal bonds east, uniformly at random. Point all the rest west. Let $p_r$ be the chance of a directed left-to-right crossing. With $P$ the ordinary undirected critical crossing probability, put

$$
q_r=p_r/P,\qquad z_r=2r-M,\qquad D_r=\tfrac12 z_r(q_r-q_{M-r}).
$$

Thus $D_{M-r}=D_r$. The factor $1/2$ prevents double counting. For $X$ binomial with parameters $M,1/2$, the original conditional mean $S$ satisfies

$$
S=\mathbb E[(2X-M)q_X]=\mathbb E[D_X].
$$

**Proof.** With all other bonds fixed, compare four choices for a bond. The crossing indicators for open and closed sum to those for the two directions. If the rest of the graph already crosses, all four indicators are one. Otherwise, an undirected edge can help only by going from a reachable endpoint to an unreachable one, so exactly one direction helps whenever opening helps. Repeating gives $\mathbb E[q_X]=1$. This local identity is proved in [Arrow.lean](Arrow.lean). See also [Grimmett, Proposition 2.1](https://www.statslab.cam.ac.uk/~grg1000/papers/rol.pdf#page=4).

Force one uniformly chosen horizontal bond to point east. At rank $r$ this reweights the fair sample by $2r/M$. Its crossing probability divided by $P$ is therefore $\mathbb E[2Xq_X/M]$. Apply the [one-bond identity](Pins.md) $S=M(B(1)-1)$ and pair complementary ranks. In Lean, `smooth f M 0` computes the binomial expectation by repeated two-point averaging. See `score_eq` and `pair_formula`.

## How many ranks matter?

Let

$$
R=\sqrt{2M\log(1+M^2 q_M)},\qquad S_R=\mathbb E[D_X\,\mathbf{1}_{|2X-M|\le R}].
$$

For every positive width,

$$
|S-S_R|\le 1/M.
$$

Indeed $p_M=1$, so $|D_r|\le M q_M/2$. The exponential moment of $2X-M$ is $(\cosh t)^M\le e^{Mt^2/2}$. Apply this bound with $t=R/M$ in both directions. The error is at most $Mq_M\exp(-R^2/(2M))\le 1/M$. The proof in `tail` works for every nonnegative cutoff.

For $1\le w$ and $h\le w$, `cutoff_size` gives $R^2(h+1)\le12M^2$. The only crossing lower bound used is $P\ge 2^{-w}$ from opening the bottom row. Thus at most $R+1$ ranks remain, a fraction tending to zero. The equivalence of the two limits is `central_iff`. This bound can include every rank on a small grid.

## The outstanding comparison

Put $L=\max(R,3\sqrt M)$. Suppose $D_r\ge -C$ for $|z_r|\le L$ and $D_r\ge G-C$ when $\sqrt M/2\le |z_r|\le3\sqrt M$, with $G,C\ge0$. Then `band_estimate` proves

$$
S\ge G/5-C-1/M.
$$

To see where the constant comes from, put $Y=(2X-M)^2/M$. The polynomial $(Y-1/4)(9-Y)/20$ lies below the indicator of $1/4\le Y\le9$. Its expectation is $(4+2/M)/20$, using $\mathbb E[Y]=1$ and $\mathbb E[Y^2]=3-2/M$. This accounts for at least one fifth of the binomial mass. The tail bound handles everything beyond $L$.

It would suffice to prove the following for each fixed aspect ratio and every $b>0$, eventually in the height. On the band require $D_r\ge b$. In the rest of $|z_r|\le L$ allow $D_r\ge-b/10$. The implication is `local_limit`. There is no assumption of global monotonicity or log-concavity in this argument.

For a concrete obstacle, take a $3\times2$ grid. From left to right the sets of east-pointing rows on the three cuts are $\{0\},\{0,2\},\{2\}$. Open only the vertical bonds between rows 0 and 1 at column 2 and rows 1 and 2 at column 1. The unique passage goes east twice, up, west, up and east twice. Turning its west arrow east destroys the crossing. An argument for the comparison must control such losses on average.

[Result 18](Strips.md) gives a stronger obstruction. For a particular family of fixed vertical configurations, averaging all horizontal arrows gives a score tending to negative infinity uniformly on this band.

## A separate route via log-concavity

[Window.lean](Window.lean) also completes the transfer from two conjectural estimates on $q$ to the [sparse pinning criterion](Pins.md). For each fixed aspect ratio assume the following.

1. Eventually $q_i q_{i+2}\le q_{i+1}^2$ for all physical triples $0\le i\le M-2$.
2. There is a $c>0$ such that for every $\delta>0$ and all sufficiently large heights, some $0\le r\le M$ satisfies $2r\le(1+\delta)M$ and $q_r\ge1+c$.

No separate monotonicity assumption is needed. A successful orientation gives a successful witness at every larger rank by adding east arrows and opening all verticals. Reuse the first east step across each successive cut and move vertically to the entry point of the next. This proves interval support. Under log-concavity a strict drop would then propagate to the last rank, contradicting maximality of $q_M$.

With $k$ forced east arrows, the east count is $k+\mathrm{Bin}(M-k,1/2)$. The exact transform is `transform`. For a nondecreasing rank curve and $0\le d\le M+k-2r$, `rank_bound` gives

$$
d^2 B(k)\ge q_r\bigl(d^2-(M-k)\bigr).
$$

This follows by a second-moment bound. Take $k=\lceil 2\delta M\rceil$ and $d=\delta M$ for small fixed $\delta$. Then $B(k)\ge 1+c/2$ for large $M$. Log-concavity passes to $B$ by [two-point averaging](Rank.lean), which yields the required submultiplicativity. Both hypotheses of `ratio_limit` are open.

## Numerical checks

[Exact transfer and sampler](../../Checks/Percolation/rank.py) · [C reachability](../../Checks/Percolation/rank.c) · [Recorded joint counts](../../Checks/Percolation/rank_samples.txt)

The exact calculation checks every paired rank on 101 rectangles of heights 1 through 7. On the tested rectangles with $w\ge h$, every off-center pair score is positive. For $w=1,h=2$, ranks 1 and 2 both cross with certainty, so strict positivity fails for this wider class of shapes. On 35 grids a separate undirected transfer checks the crossing count and signed mean.

For larger grids, the table estimates **one pair score** at $r=M/2+g$ with $g$ the nearest integer to $\sqrt M/2$. This is a point in the required band. It cannot certify the minimum over the band or the signed mean.

| Grid | Trials | $g$ | Lower-rank crossing | Higher-rank crossing | Pair score | Paired SE |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 32 × 32 | 200000 | 16 | 0.4114 | 0.6186 | 6.42 | 0.04 |
| 64 × 64 | 88928 | 32 | 0.4327 | 0.5853 | 9.57 | 0.09 |
| 128 × 128 | 22400 | 64 | 0.4482 | 0.5618 | 14.39 | 0.33 |
| 256 × 256 | 10240 | 128 | 0.4575 | 0.5472 | 23.08 | 0.93 |
| 512 × 512 | 10240 | 256 | 0.4720 | 0.5296 | 29.55 | 1.58 |
| 1024 × 512 | 10240 | 362 | 0.1596 | 0.1961 | 74.39 | 5.17 |

In each trial sample independent fair arrows and vertical bonds. Add uniformly selected east arrows or remove uniformly selected ones until the lower rank is reached. Then add east arrows until reaching the center and finally the higher rank. Every intermediate subset is uniform at its rank by permutation symmetry. Record the four crossing indicators jointly, using the same verticals throughout. The standard error is the first-order ratio estimate from those joint frequencies. In the 512 × 512 sample, about 0.92% of all trials crossed at the center and failed at the higher rank.

To reproduce from the repository root on Linux with Python 3.10+ and a C11 compiler, use

```sh
cd Checks/Percolation
python3 rank.py --full
python3 rank.py
cc -std=c11 -O3 -fPIC -shared rank.c -o rank.so
python3 rank.py --simulate
cmp rank_samples.txt rank_repeat.txt
```

The simulation first checks every configuration on six tiny grids against the exact directed transfer. Each data row records width, height, gap, trials and 16 counts indexed by a bit mask. Bits 0 to 3 indicate crossings at the unrestricted fair, lower, middle and higher ranks, respectively. Fixed seeds permit replay. All numerical checks are outside the Lean proof.
