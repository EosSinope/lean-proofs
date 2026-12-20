# Reducing the signed mean to small interior gaps

**28 · Uniform error bounds.** [Gap identity and notation](Gap.md) · [Lean scale arithmetic](Gap.lean) · [Data](../../Checks/Percolation/gap_stats.csv)

Take $w=\lfloor an\rfloor$ with $a\ge1$ fixed. The following gives a sufficient condition for divergence. The estimates controlling its errors are unconditional. **The interior comparison remains open.**

For a gap of length $k$, retain it only if its left endpoint is farther than $n^{1/4} k^{3/4}$ from every side. Put a star on the retained totals $H_k^*,G^*(r),D^*(r)$. These are unconditioned averages. In particular

$$
2rD^*(r)=\sum_{k\le r}H_k^*-\sum_{r<k\le2r}H_k^*.
$$

There exists an absolute $\delta>0$ such that for any dyadic $R=2^J\le n$,

$$
\left|P S-\sum_{j=0}^{J-1}D^*(2^j)\right|
 \le C_a\left(\frac nR\right)^{1-\delta}.
\tag{1}
$$

With $R$ the largest power of two at most $n/\log n$, the right side is $o(\log n)$. Thus **positive lower limit of the arithmetic average** of these $J$ signed contrasts suffices for at least logarithmic growth of $S$. Some contrasts may be negative. With $R$ comparable to $n$ the error is bounded, so divergence of the sum is equivalent to the original question.

The comparison uses disjoint length ranges at each individual test. In particular it asks about the excess of short over longer oriented transitions, including transitions with a neutral interior. [Result 27](Gap.md) explains why one cannot demand this sign up to the final doubling in all rectangles.

## 1. Counting short transitions without a sign assumption

Let $U(r)$ denote the expected **unsigned** number of transitions at distances at most $r$. We prove

$$
U(r)\le C_a r(n/r)^{1-\delta}\qquad(1\le r\le n).
\tag{2}
$$

Here is a block version of an exploration and covariance argument. A related single-edge exploration is used in [Left to Solve PR 160349](https://github.com/lefttosolve2/open-math-agents/pull/160349). The increasing tests here are open circuits in disjoint annuli, and the objects being counted are gaps in the terminal clusters.

Count gaps of lengths $t\le k<2t$ with $t$ a power of two. Tile by squares of side $t$ and assign a gap to its left endpoint's square. A square gets at most $C t$ such gaps deterministically. On each row the intervals between successive marks have disjoint interiors. Both ends lie in a concentric box of radius $4t$. For $t$ comparable to $n$ the deterministic count suffices. Assume $t<n/100$.

We use the following elementary consequence of [RSW box crossing](https://arxiv.org/abs/2011.04618). The probability of an open connection from a box of radius $O(t)$ out to distance $d$ is at most $C(t/d)^\alpha$ for some absolute $0<\alpha<1$. In disjoint annuli with a fixed large scale ratio a dual circuit has probability bounded below and prevents such a connection. Multiplying the failure probabilities gives the bound. Near a side one can extend to the full lattice for this upper estimate.

There are $O_a(n/t)$ squares within $16t$ of a side. For one of them to contain a gap start, one endpoint has to reach a side at distance at least $c n$. Hence the expected number of contributing boundary squares is at most $C_a(n/t)^{1-\alpha}$.

For the other squares take a bounded coloring so the radius-$12t$ boxes for a color are disjoint, including their bonds. Work with one color. For each square $i$ let $B_i$ be the event of an open circuit around its radius-$4t$ box in the annulus of radii $5t$ and $10t$. Write $p_i=\Pr(B_i)\ge c>0$. Let $T_i$ be the event that **both** terminal sides have paths into the radius-$4t$ box. Define $F=\mathbf1_A$. The event $A\cup T_i$ is increasing, and on $B_i$ it equals $A$ since both paths meet the circuit. Harris association gives

$$
\mathbb E[F(\mathbf1_{B_i}-p_i)]
=p_i\big(\Pr(A\mid B_i)-P\big)
\ge p_i\Pr(T_i\setminus A).
\tag{3}
$$

The event on the right is necessary for the presence of a gap. To bound the sum on the left, explore the open cluster from the entire left boundary. When any bond of a test annulus is first requested, reveal **all** its bonds as one independent unit. Outside the test annuli use individual bonds. Additional revealed bonds need only be read into the exploration queue when reached. Stop on reaching the right or exhausting the cluster.

Let $Z$ be the sum of $\mathbf1_{B_i}-p_i$ over queried annuli. Unqueried annuli have zero contribution to the correlation with $F$, since the algorithm determines $F$ without inspecting them. Each newly queried annulus has conditional mean zero for its centered test. Hence the cross terms vanish in the second moment and

$$
\sum_i\mathbb E[F(\mathbf1_{B_i}-p_i)]
=\mathbb E[(F-P)Z]\le\sqrt{\mathbb E Z^2},\qquad
\mathbb E Z^2 \le \sum_i\Pr(i\text{ queried}).
$$

A first query at distance $x$ from the left side requires an open arm from the enlarged box to that side. For the $O(n/t)$ squares in column $j$ this costs at most $C(1+j)^{-\alpha}$, absorbing the first few columns into the constant. Summation gives $C_a (n/t)^{2-\alpha}$. Apply (3), take the square root, sum over colors, and restore the factor $Ct$ per square. This proves the claimed bound for one length bin with $\delta=\alpha/2$. Summing over the bins through $r$ costs a geometric factor since $t(n/t)^{1-\delta}=n^{1-\delta}t^\delta$.

## 2. Removing a growing boundary layer

Write $V_t$ for the expected number of discarded transitions in the bin $[t,2t)$. We claim

$$
V_t \le C_a t (t/n)^{1/4}\big(1+\log(n/t)\big).
\tag{4}
$$

Use the same tiling and put $b=10 n^{1/4} t^{3/4}$. It suffices to inspect centers within $2b$ of the boundary. If $b$ is within a fixed factor of $n$ or larger, use the deterministic bound and increase the constant. In what follows constant factors in the radii leave empty space between annuli.

On a failure there is a simple dual top-bottom barrier. It must intersect the segment between differently marked endpoints. Otherwise that segment and the two terminal paths would join opposite sides without intersecting the barrier. A simple primal path between the terminal sides in this union would contradict planar separation. Thus two primal arms and two dual arms start within $O(t)$ of the square and continue towards their respective sides. They are disjoint away from the segment. This argument uses a dual barrier in the actual configuration, without opening the segment.

Near a flat side, up to scale comparable to the distance $d$ along the side from the nearer corner, at least three arms run in a half-plane. At a vertical side these are two dual arms and the opposite primal arm, with the primal between the dual arms. At a horizontal side interchange the colors. The order follows from the sides reached by the paths, or by cutting the annulus at the flat boundary and using planarity. At larger radii up to a small fixed multiple of $n$, at least one primal and one dual arm remain in that half-plane. Indeed two adjacent far sides are at distance at least a constant times $n$. The same two-arm condition alone applies near a corner. These conditions concern only random edges in the rectangle. Take simple paths stopped at their first visits to their designated sides, allowing a bounded lattice offset in the half-plane.

Use the half-plane three- and two-arm estimates of [Duminil-Copin, Manolescu and Tassion, Proposition 6.6](https://arxiv.org/pdf/2007.14707#page=26) for $q=1$. For a dyadic range of $d$ from a sufficiently large multiple of $b$ up to $n$, the probability bound for an individual square is

$$
C(b/d)^2(d/n).
$$

Indeed use the three-arm test from a large multiple of $b$ to a small multiple of $d$, and a disjoint two-arm test from a large multiple of $d$ to a small multiple of $n$. Omit tests of bounded ratio, adjusting constants. Cap $d$ at $n$ for long sides. There are $O_a(bd/t^2)$ squares in each such group. Near corners use $O((b/t)^2)$ squares and probability $Cb/n$. Multiplying by $Ct$ transitions per square gives $O_a(b^3/(tn))$ per group. Summation proves (4).

Consequently the error from replacing $D$ by $D^*$ in the partial sum is at most

$$
C\sum_{\substack{t\le R\\ t\ \mathrm{dyadic}}}V_t/t
 \le C_a (R/n)^{1/4}\big(1+\log(n/R)\big).
$$

A transition of length $k$ enters the contrasts only at $r\ge k/2$, and the absolute coefficients sum to at most $C/k$. In particular this boundary error vanishes whenever $R=o(n)$. Already at $k=1$ the width of the discarded strip tends to infinity.

## 3. What remains

The exact telescoping formula is

$$
PS=\sum_{j<J} D(2^j) + G(R)/R.
$$

Bound the last term in absolute value by (2) divided by $R$, and apply (4) to obtain (1). The finite telescope lower bound is formalized in `PivotalGaps.scale` and `PivotalGaps.lower`. The geometry, probability estimates and passage to the limit are written arguments for review.

The [sampling check](../../Checks/Percolation/gap_stats.py) estimates the full contrasts before boundary trimming. On squares the estimated $D(1)$ for sides 16, 32, 64, 128 and 256 was 0.696, 1.022, 1.540, 2.300 and 3.392, respectively. On the rectangle of width 256 and height 64, $D(128)$ was about $-0.0484$ with estimated standard error $0.0037$. The data are checks of scale and sign conventions. Neither the circuit bound nor these samples gives the needed lower bound on the signed interior contrasts.
