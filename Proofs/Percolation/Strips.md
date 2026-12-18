# Why averaging only horizontal bonds fails

**18 · Counterexample to a conditional comparison.** [Exact checks](../../Checks/Percolation/strips.py) · [Paired arrow counts](Local.md) · [Original question](https://mathoverflow.net/q/109537)

Fixing all vertical bonds can reverse the sign even after averaging **all** the horizontal bonds independently at probability $1/2$. There are squares of side $n=2^{k+1}$ with a prescribed vertical configuration $V_k$ for which

$$
\mathbb E[H\mid A,V_k]=-\frac{k}{\sqrt e-1}+o(1).
$$

Here $A$ is a left-to-right crossing and $H$ is its number of eastward minus westward horizontal pivotal bonds. The crossing probability tends to $1-e^{-1/2}$. The comparison at complementary arrow counts also has the wrong sign throughout the central band of [result 17](Local.md).

This is a written proof. It concerns a possible intermediate inequality. The original model averages the verticals too, and each specific $V_k$ has probability $2^{-n(n+1)}$ if all verticals are specified. The two boundary columns of verticals are immaterial. The example alone gives no obstruction to the conjectured divergence under the original law.

## The construction

Let $d=2^{k-1}$, $n=4d$, $L=d$, $R=d+k$, with $k\ge 3$. The grid has coordinates from 0 to $n$ on both axes. Group the rows into three bands.

| Rows | Vertical connections |
| --- | --- |
| Top, $2d$ to $n$ | Join the entire band in each column $L$ through $n-1$. |
| Middle, $d$ to $2d-1$ | At $L$ join all these rows to each other and to the top band. At $R$ join them to each other and to the bottom band. |
| Bottom, $0$ to $d-1$ | Join the entire band in each column 1 through $R$. |

Each join opens the successive vertical edges in that column. Close every unspecified vertical edge.

Replace each horizontal bond by an independent fair arrow. This preserves $P(A\mid V_k)$. In this experiment let $Z$ be the number of east arrows minus the number of west arrows. Write $A'$ for a directed crossing. Then

$$
\mathbb E[H\mid A,V_k]=
\frac{\mathbb E[Z\,\mathbf{1}_{A'}\mid V_k]}{P(A'\mid V_k)} .
$$

Indeed for a particular horizontal bond, the difference between the crossing probabilities when forced east and forced west is unchanged by replacing the other fair horizontal bonds by fair arrows. This follows by the [one-edge switching identity](Arrow.lean). With the other bonds undirected the difference equals the probability of being pivotal in the east direction minus that for the west direction, testing the edge as open. Both the signed arrow expectation and the open pivotal expectation include a factor $1/2$. Summing proves the formula. Vertical pivotals are excluded here. Reflection cancels them in the original law, which need not hold for a fixed choice of verticals.

## A westward passage controls the crossing

Let $F$ be the event that at least one middle row has all its $k$ arrows between $L$ and $R$ pointing west. Except on the union of the following four events, $A'$ equals $F$.

1. Some cut from column 0 to column $R$ has no east arrow in the bottom band.
2. Some cut from column $L$ to column $n$ has no east arrow in the top band.
3. Some middle or top row has a straight east path from 0 to $L$.
4. Some middle or bottom row has a straight east path from $R$ to $n$.

In the absence of the first two exceptions, a crossing can reach the bottom of column $R$ and leave from the top of column $L$. A row realizing $F$ connects these two points. Conversely take a simple crossing. Without the third and fourth exceptions it must enter through the bottom band and leave through the top. Its first visit to the top must come from the middle at $L$. The middle has no internal vertical connections except at $L$ and $R$. Entry from the left is excluded, so a middle row must carry the path westward from $R$ to $L$.

There are at most $4n+2$ individual tests, each requiring $d$ or more specified horizontal arrows. Hence $P(A'\triangle F)\le (4n+2)2^{-d}=:\epsilon$. The error in the signed numerator is at most $M\epsilon$ for $M=n(n+1)$.

Put $p=2^{-k}=1/(2d)$. The events for distinct middle rows use disjoint sets of arrows, giving

$$
P(F)=1-(1-p)^d,\qquad
\mathbb E[Z\,\mathbf{1}_F]=-kdp(1-p)^{d-1}.
$$

For the second identity, a row contributes only when every other row fails. It then contributes $-k$ if all its arrows are west. Arrows outside these segments have zero contribution. Since $dp=1/2$, $(1-p)^d=e^{-1/2}+O(1/d)$, and $k/d+M\epsilon\to0$, division gives the claimed asymptotic including the additive $o(1)$.

## Failure on the entire band

Under a uniform choice of $i$ east arrows, let $f_i=P_i(F)$, $a_i=P_i(A')$ and $N$ be the number of successful middle rows. Turn a uniformly chosen west arrow east. The new set is uniform at rank $i+1$. The last successful row is destroyed precisely when $N=1$ and one of its $k$ arrows is turned. Thus

$$
f_i-f_{i+1}=\frac{k}{M-i}P_i(N=1).
$$

For $|2i-M|\le3\sqrt M$ put $v=1/2+3/(2n)$ and $u=1-v-k/M$. Sampling without replacement gives each single row probability at least $u^k$ and each pair probability at most $v^{2k}$. In particular

$$
P_i(N=1)\ge\mathbb E_i[N-N(N-1)]\ge d u^k-d(d-1)v^{2k}=:c_k\longrightarrow 1/4 .
$$

The same sampling bound gives $|f_i-a_i|\le (4n+2)v^d=:\eta$ throughout that range. Take $z=2r-M$ with $\sqrt M/2\le z\le3\sqrt M$. Telescope from $M-r$ through $r$, using $M-i\le M$. For $c_k>0$ this yields

$$
\frac{z}{2}(a_r-a_{M-r})\le
-\frac{k c_k z^2}{2M}+z\eta
\le -\frac{k c_k}{8}+3(n+1)\eta .
$$

The right side tends to negative infinity. Dividing by the positive baseline crossing probability preserves the sign. By symmetry this applies on both sides of the band. An argument for the original problem must exploit the distribution of vertical configurations or a different comparison.

## Checks

Run `python3 Checks/Percolation/strips.py` with Python 3.10 or later. Exact rational arithmetic gives the following upper bounds, rounded upward. The pair column is before dividing by the baseline probability.

| Side | Pair score upper bound | Conditional horizontal mean upper bound |
| ---: | ---: | ---: |
| 128 | −0.083 | −4.646 |
| 256 | −0.148 | −5.410 |
| 512 | −0.204 | −6.174 |
| 1024 | −0.252 | −6.941 |
| 2048 | −0.294 | −7.710 |
| 4096 | −0.332 | −8.479 |

For three smaller geometries the script enumerates 2,101,248 horizontal assignments in total. It checks the crossing equivalence off the four exceptional events by direct graph search, and the rank difference identity at every rank by an independent inclusion-exclusion count. Those smaller geometries test the combinatorial argument only.
