# An exact dual rectangle and the cost of moving a side

**20 · Duality and stability.** [Lean proof of the finite duality](Dual.lean) · [Independent checks](../../Checks/Percolation/dual.py) · [Original question](https://lefttosolve.com/p/mo-109537)

The square in the question has one fewer column of horizontal bonds than the rectangle with exact dual symmetry. The difference between their signed means tends to **zero in absolute value**. This permits testing the square problem against a crossing probability of exactly one half. There is also a duality between long and tall rectangles.

## Statement

Use $R=(w,k)$ for a rectangle with $w$ horizontal steps and $k$ **rows of vertices**. Its height in the original problem is $k-1$. Put $M=wk$ and $R^*=(k,w)$. Let $P_R$ be the ordinary critical crossing probability and $S_R$ the conditional signed mean. As in [result 17](Local.md), $p_R(r)$ is the crossing probability with exactly $r$ uniformly chosen east arrows, all other horizontal arrows west and independent fair vertical bonds. For a fixed $s>0$ put

$$
r_R(s)=\left\lfloor (M+s\sqrt M)/2+1/2\right\rfloor,\qquad
C_R(s)=\sqrt M\big(p_R(r_R(s))-P_R\big).
$$

**Finite duality.** For positive $w,k$ and every rank $0\le r\le M$,

$$
p_R(r)+p_{R^*}(M-r)=1,\qquad
P_R+P_{R^*}=1,\qquad P_R S_R=P_{R^*} S_{R^*}. \tag{1}
$$

**Stability.** Fix $0<c<C<\infty$ and let $cn\le w,k\le Cn$. There is an absolute $\eta>0$ such that changing either dimension by one changes each of $S_R$ and $C_R(s)$ by $O_{c,C,s}(n^{-\eta})$. Thus moving either side by $o(n^\eta)$ grid units changes each quantity by $o(1)$. This also removes the effect of bounded rounding errors.

**Square consequence.** For the fixed nodes and positive weights of [result 19](Fixed.md), put $m=n+1$. Then

$$
S_{(n,n+1)}
 =2m\sum_j\frac{\lambda_j}{s_j}
 \left(p_{(m,m)}\left(\left\lfloor(m^2+s_j m)/2+1/2\right\rfloor\right)-\frac12\right)+o(1). \tag{2}
$$

In fact $P_{(m,m)}=1/2$ and $p_{(m,m)}(m^2-r)=1-p_{(m,m)}(r)$. Apply result 19 to the self-dual rectangle, then use stability. The proof of result 19 works uniformly with both dimensions comparable to $n$. Its exploration bounds use only this comparability and a uniform crossing lower bound from RSW. For any such $R$ the corresponding formula is

$$
S_R = \frac{1}{2P_R}\sum_j\frac{\lambda_j}{s_j}
 \big(C_R(s_j)+C_{R^*}(s_j)\big)+o(1). \tag{3}
$$

This follows by substituting (1) in the paired rule. It only uses counts above the middle in the two rectangles. In particular for the square it suffices to beat $1/2$ at $s=1$ by an amount whose product with $m$ tends to infinity, while losing at most $O(1/m)$ at the other selected nodes. We do not know that estimate.

## Finite proof

Use a $w$ by $k$ array $A$ of horizontal bits and a second array $V$ for vertical bonds. $A(i,j)=1$ means east from $(i,j)$, and $V(i,j)=1$ opens the vertical bond from $(i,j-1)$ to $(i,j)$. Only $1\le i<w$ and $1\le j<k$ matter for $V$. A path may start anywhere on the left and stop at its first visit to the right. Unused vertical bits simply multiply all counts by $2^{w+k-1}$.

Transpose and complement both arrays. **Exactly one board crosses.** Here is the integer argument formalized in `ArrowDual.crossing_iff`.

1. Absence of a crossing is equivalent to an integer potential $b$ equal to zero on the left and one on the right, weakly decreasing along every allowed step. Use the indicator of the unreachable set.
2. A path across the original board produces such a potential $d$ on the dual. At $(j,i)$ take the net number of rightward steps across cut $i$ at rows strictly below $j$. It starts at zero and ends at one. Its increments obey the reversed arrow constraint. At a closed primal vertical edge the adjacent cut counts below that height agree, since the path cannot leave that column segment vertically through the closed edge. This argument also works for walks with repeated vertices.
3. Two obstructing potentials cannot coexist. Let $B_i(j)=b(i+1,j)-b(i,j)$. Along one row,

$
\sum_{i=0}^{w-1} B_i(j)\, d(j+1,i) \le \sum_{i=0}^{w-1} B_i(j)\,d(j,i)
$

because the two increments have opposite weak signs. Between rows one can replace $B_i(j)$ on the left by $B_i(j+1)$ under the sum. Summation by parts gives zero difference. The boundary terms vanish since $b$ is fixed on each side, and the interior terms vanish since either the vertical change in $b$ or the corresponding change in $d$ is zero. Iteration would give $1\le0$.

The transformation is a bijection from rank $r$ to rank $M-r$. Thus the two success counts sum to $\binom{M}{r}2^M$. Summing with fair binomial weights gives the first two probability identities in (1). For $Z=2r-M$ the transformation sends $Z$ to $-Z$ and the crossing indicator $F$ to $1-F$. Since $\mathbb EZ=0$, the unnormalized first moments agree. Apply the [signed mean identity](Local.md) to conclude (1).

## Why a layer rarely matters

First couple the two nested rectangles in ordinary independent percolation. The probability $\delta$ that the indicators disagree is

$$
\delta=O\left(\frac{\log n}{n}\right). \tag{4}
$$

To see this, extend width $w$ to $w+1$ at the right edge. A crossing to column $w$ which does not extend to $w+1$ reaches some $u=(w,y)$ from the left. The edge $e$ joining $u$ to the new side is closed. Opening it alone would give a crossing. Hence every closed dual top-bottom crossing in the larger rectangle must use the dual edge through $e$. Such a crossing exists by ordinary planar duality. Take a simple one.

Write $d=1+\min(y,k-1-y)$. Near $e$ we have an open arm from $u$ to the left and disjoint closed dual arms to the top and bottom. They give three alternating half-plane arms from constant scale to distance comparable to $d$, capping the distance at a small fixed multiple of $n$ if needed. The half-plane is bounded by the line of the rightmost dual vertices. Centering on a dual endpoint, the dual arms are the two exterior arms, separated by the open arm. At larger scales the open arm and the longer dual arm give two half-plane arms out to distance comparable to $n$.

[Proposition 6.6, equations (6.7) and (6.8), of Duminil-Copin, Manolescu and Tassion](https://arxiv.org/pdf/2007.14707#page=26) bounds these probabilities by $O(d^{-2})$ and $O(d/n)$ respectively. Use $q=1$, and view the critical dual lattice as primal for the three-arm estimate. For precision, the two annuli can end at $d/8$ and start at $4d$, with outer radius a sufficiently small fixed multiple of $n$. Round radii and drop the inner test for bounded $d$, or the outer test when $4d$ exceeds that radius. In those cases the corresponding bound follows by increasing its constant. Extra half-plane edges outside the rectangle may be sampled independently. The tested annuli use disjoint edges, so the probability for this $u$ is $O(1/(nd))$. Summing over $y$ proves (4). A height change follows by the second identity of (1) and monotonicity in height.

Now couple the **directed** experiments by restricting one fair board to the smaller rectangle. The indicators remain ordered. A path to the farther side first hits the nearer side, and adding rows preserves a path. Thus the probability of disagreement is exactly the same $\delta$, because the marginal crossing probabilities are the ordinary ones. We only used arm estimates in ordinary percolation.

## Why this also controls the signed mean

Let $F,G$ be the two crossing indicators, with $F$ for the larger board. Read both on the same board of $M$ horizontal arrows. For $G$ the extra arrows are unused and contribute zero to its unnormalized first moment on average.

The [short exploration bound](Fixed.md#3-a-short-exploration-with-high-probability) applies to both rectangles. Run both searches, reusing already queried bits and padding early exits with fresh bits. For some absolute $0<\beta<1/2$, we can use a common budget $t=O(n^{2-\beta})$ with probability of a timeout smaller than every inverse polynomial. For example take twice the larger individual budget. A timeout is a measurable outcome after $t$ reads. The combined process uses the same fair input that each separate algorithm would see.

Let $H$ be the sum of the $t$ east-minus-west answers. Apart from an event of superpolynomially small probability both decisions are known and $|H|\le \sqrt{t}\log n=:B$, by the fair sign tail bound. Call these transcripts good. Conditional on such a transcript, $\mathbb E[Z\mid\text{transcript}]=H$. Elsewhere use $|Z|\le M$. Hence

$$
|\mathbb E[Z(F-G)]| \le B\delta+o(n^{-2}),
\qquad |\mathbb E[ZG]|\le B+o(n^{-2}).
$$

Both crossing probabilities are bounded below by RSW, and their difference is at most $\delta$. Dividing the two first moments by their respective crossing probabilities costs $O(B\delta)$ in total, so the change in $S$ is $O(n^{-\beta/2}\log^2 n)$.

## Fixed ranks and the unused arrows

The natural ranks on the two boards are different. We give the comparison explicitly because the trivial conditioning cost would lose a factor of order $n$.

For a board with $m$ horizontal arrows let $z=2r-m$ with $r=r_R(s)$ for that board. Write $\rho_l(u)$ for the mass at $u$ of a sum of $l$ fair signs. Relative to the unconditioned experiment the likelihood of any $t$-read transcript under this rank condition is multiplied by

$$
L_m(H)=\frac{\rho_{m-t}(z-H)}{\rho_m(z)}.
$$

This holds in adaptive order because the unused signs are independent given the transcript. Vertical bits carry no likelihood factor. Uniformly $L_m=O_s(1)$ for $m$ comparable to $n^2$ in our application, since the numerator is at most the maximum binomial mass and $z=s\sqrt m+O(1)$. On good transcripts Stirling's formula gives

$$
\log L_m(H)=-\frac12\log(1-t/m)
 -\frac{(z-H)^2}{2(m-t)}+\frac{z^2}{2m}+O_s(n^{-2}). \tag{5}
$$

Here signs have the correct parity, and both arguments of the masses are $O_s(n)$. The usual central expansion follows by expanding the factorial logarithms about half the number of trials. Its error for $l$ signs and $|u|=O(\sqrt l)$ is $O(1/l+u^2/l^2+u^4/l^3)$. In particular $L_m-1=O_s(n^{-\beta/2}\log n)$ on good transcripts.

First condition both decisions on the **larger** board's rank. The difference between their centered crossing probabilities is $\mathbb E[(F-G)(L_M-1)]$ on the good transcripts, up to a superpolynomially small error. On timeouts this follows even with the crude conditioning cost $1/\rho_M(z)=O_s(n)$. After multiplying by $\sqrt M$ the resulting bound is $O_s(n^{-\beta/2}\log^2 n)$ by (4).

Next compare the two rank conditions on $G$ alone. Run only the smaller search, padding to the very same $t$ with arrows in the smaller rectangle. This choice is possible for all sufficiently large $n$. Let $m$ be its number of arrows, so $M-m=O(n)$. For these transcripts either likelihood can be used, depending on whether the extra arrows are counted. The two imbalances $z$ differ by $O_s(1)$ including rounding. Rewrite the quadratic terms of (5) as

$$
\frac{zH}{m-t}-\frac{H^2}{2(m-t)}-\frac{t z^2}{2m(m-t)}.
$$

The first term changes by $O_s(B/n^2)$, the second by $O(B^2/n^3)$, and the third and the logarithmic term each by $O_s(t/n^3)$. Thus $|L_M-L_m|=O_s(n^{-1-\beta/2}\log^2 n)$ on good transcripts. This absorbs the factor $\sqrt M$. Finally $\sqrt M-\sqrt m=O(1)$ multiplies a centered crossing probability of size $O_s(n^{-\beta/2}\log n)$ by (5). This proves the claimed stability with, for instance, $\eta=\beta/4$.

## Checks and scope

`Dual.lean` proves the deterministic crossing alternative, the exact rank count with dummy bits, the half-count at an exactly balanced self-dual rank, and equality of signed first-moment sums in the two finite experiments. The argument translating the arrays to the earlier pivotal observable and the asymptotic stability proof are written mathematics. The Lean module uses its own integer-coordinate path definition. The rank statistic in [result 19](Contraction.lean) uses a separate graph representation.

Run `python3 Checks/Percolation/dual.py --full` from the repository root. Direct path search over 314,276 boards checks the crossing alternative and exact counts wherever $wk\le8$ and $w,k\le8$. The two transfer algorithms check 64 rectangles and 1,360 rank identities. The small samples below illustrate the difference. The stability proof gives a rate for the magnitude of the difference. Its sign is unknown in general.

| Height | Square mean | Self-dual mean | Self-dual minus square |
| ---: | ---: | ---: | ---: |
| 1 | 0.666667 | 1.500000 | 0.833333 |
| 3 | 1.522482 | 2.178612 | 0.656130 |
| 5 | 2.139377 | 2.696189 | 0.556811 |
| 7 | 2.644950 | 3.138398 | 0.493448 |
