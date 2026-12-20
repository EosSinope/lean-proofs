# Signed gaps between the two terminal clusters

**27 · A sum rule at every distance.** [Original problem](https://lefttosolve.com/p/mo-109537) · [Lean lemmas](Gap.lean) · [Deletion checks](../../Checks/Percolation/gap_audit.py) · [Scale estimates](GapScales.md)

Use independent fair bond percolation on $[0,w]\times[0,n]$, $w\ge1$. Let $A$ denote horizontal crossing, $P=\Pr(A)$, $m=n+1$ and $S$ the conditional signed mean in the question. By horizontal midline reflection only horizontal bonds matter.

## An exact interpolation

In a noncrossing sample mark each vertex L or R if it reaches the corresponding vertical side. Leave other vertices blank. Read each row from left to right, skipping blanks. For each pair of successive marks of **different** type record their horizontal distance $k$ and give it sign $+1$ for LR or $-1$ for RL. Score crossings zero. Let $H_k$ be the **unconditioned** expected signed total at distance $k$ and $G(r)=\sum_{k\le r}H_k$.

$$
G(1)=P S,\qquad G(w)=m(1-P).
$$

The first equality is the [oriented contact identity](Contacts.lean), obtained by opening a closed contact. The second holds row by row because the indicator of L drops from 1 to 0. No independence is needed for this telescoping step.

There is an alternative formula entirely on crossing samples. In each horizontal run of open edges take all pairs of open pivotals, allowing the same edge twice and counting each unordered pair once. Write $N_k^+$ and $N_k^-$ for the numbers of east and west pairs whose inclusive span is $k$ edges. A pair with distinct endpoints always has a common direction. In fact deleting either pivotal separates the two sides. The rest of the run on either side of the deletion stays connected to the corresponding endpoint, so two such separations must be ordered consistently.

$$
\boxed{H_k=2^{\max(k-2,0)}\,\mathbb E[N_k^+-N_k^-].}
$$

In particular, pairs of consecutive pivotals give $G(2)-G(1)$ without any correction factor. Summing the boxed formula gives an exact signed, exponentially weighted pair sum of $m(1-P)$. The factor compensates for insisting that the **whole** intervening run be open. It would be wrong to omit that condition.

### Counting the preimages

Fix a segment of length $k\ge2$ and all bonds off it. Denote the endpoints by $u,v$ and the inner neighbors by $p,q$, with $p=q$ allowed. An LR gap requires the two end bonds to be closed. The $k-1$ interior sites are neutral. Opening any bond between neutral sites preserves both terminal clusters, since a path from a terminal cannot make first use of such a bond. Removing one preserves them as well. Hence every one of the $2^{k-2}$ interior assignments works if any does.

Fill the interior and open the two end bonds. This joins the sides. Deleting the first bond leaves the left cluster unchanged from the noncrossing sample, and deleting the last leaves the right cluster unchanged. Both are eastward pivotals.

Conversely, start with the entire segment open and both end bonds eastward pivotal. Close both. The left connection to $u$ survives, since after closing the first edge the other end edge lies in the right cluster. The right connection to $v$ survives by the reversed argument. The interior sites are joined and cannot reach either terminal. A left connection to them would bypass the first pivotal and a right connection would bypass the last. This recovers exactly the wired interior representative of the gap. Reverse the segment for RL. For $k=1$ use the single-contact bijection.

[Lean](Gap.lean) proves the two-end equivalence on the grid with an arbitrary connected middle, invariance under a neutral insertion, the finite count given constant membership, and the row telescoping and half-width bounds. The assembly over horizontal segments is a written argument. The separate [audit](../../Checks/Percolation/gap_audit.py) compares both counts at each position, span and sign on 832,538 configurations across 25 rectangles with redundant boundary verticals removed.

## A positive mean on the half-width scale

For $r=\lfloor w/2\rfloor$, every noncrossing row contributes between 0 and 2. At most one gap longer than $r$ can be omitted from its total of one. In particular signs cannot cancel a lower bound obtained on any favorable event.

Fix $w=\lfloor an\rfloor$ with $a\ge1$. For sufficiently large $n$ there is $c_a>0$ with

$$
G(\lfloor w/2\rfloor)\ge c_a n.
$$

Require an open top-bottom crossing in the strip with horizontal coordinates between $0.55w$ and $0.65w$, connected to the left by an open horizontal crossing of the rectangle up to $0.65w$. In the disjoint strip between $0.75w$ and $0.9w$ require a top-bottom closed-dual barrier. Rounding coordinates costs bounded lattice offsets. The probability is bounded below by [box crossing](https://arxiv.org/abs/2011.04618), positive association for the two open crossings and independence from the dual test. In each row there is an L mark strictly past halfway and all R marks are farther right than this mark. Every transition between different labels then has distance at most half the width. The row contributes one.

## Why monotonicity at every scale fails

For $r\ge1$ put

$$
D(r)=\frac{G(r)}r-\frac{G(2r)}{2r}
=\frac{\sum_{k\le r} H_k-\sum_{r<k\le2r}H_k}{2r}.
$$

One might hope $D(r)\ge0$ at every doubling. For even widths with $w/n$ a sufficiently large fixed constant, $D(w/2)<0$ for all large $n$. Indeed the chance that the L or R cluster penetrates a quarter of the width is at most $C\exp(-c w/n)$ by testing disjoint vertical dual barriers in successive square strips. Use a slightly smaller penetration distance, say $w/5$, to avoid equality. If neither cluster penetrates that far then there is no transition of length at most half the width. Otherwise each row contributes at most two at that cutoff. Since $P$ is also exponentially small in aspect ratio, $2G(w/2)<m(1-P)=G(w)$ once the ratio is large enough.

The [next result](GapScales.md) bounds what these large scales can cost. The sign still needed for the original question concerns the small scales in the interior.
