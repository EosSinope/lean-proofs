# A highest crossing can have a linearly negative conditional score

**22 · Obstruction to conditioning on one extremal path.** [Exact checks](../../Checks/Percolation/branches.py) · [Problem](https://lefttosolve.com/p/mo-109537)

Let $S$ be the original signed count of open pivotal edges, using the direction from the left side to the right. On every sufficiently large $n$ by $n$ square there exists a simple path $\gamma_n$ with positive probability of being the highest open crossing and an absolute $c>0$ such that

$$
\mathbb E[S\mid \gamma_n\text{ is highest}]\le -cn,\qquad
\Pr(S\le -cn\mid\gamma_n\text{ is highest})\longrightarrow 1.
$$

Every bond strictly below the path remains independent and fair. The conditioning is very rare. This rules out a nonnegative estimate uniform in the revealed highest path. **The unconditional problem is open.** This is a written proof.

## Conditioning and the dual graph below the path

Contract each vertical terminal side to a vertex and omit loops there. This preserves crossing and pivotality. Use simple crossing paths from the left terminal to the right terminal. A path is highest if no open crossing makes an excursion strictly above it. For the paths below, all vertices except the endpoints are strictly between the two terminal sides. Bottom and top contacts are allowed. One may draw the exterior arcs a little outside the grid to distinguish the two sides at such contacts.

The event that a specified path $\gamma$ is highest requires exactly that its edges are open and there is no open **upper shortcut**. A shortcut joins different vertices of $\gamma$ by upper edges, with its interior off $\gamma$. Indeed it can be spliced in, using the undirected edges in the order of its endpoints on $\gamma$. Conversely any simple crossing leaving the lower closed region has such an excursion between consecutive visits to $\gamma$, including visits to the terminals. This characterization uses only the path and upper edges. The event has positive probability, since closing every upper edge suffices.

Only edges of $\gamma$ can be pivotal, and when they are, their direction is their traversal along $\gamma$. For a path edge $e$, consider the adjacent face on the right when walking along $\gamma$ from left to right. This is the lower side. Then

$$
e\text{ is pivotal}\quad\Longleftrightarrow\quad
\text{its lower face has a closed dual path to the bottom below }\gamma .
$$

Here a closed dual path traverses dual edges of closed primal bonds. For a path edge on the bottom the condition is automatic. To prove the equivalence, temporarily close all lower edges. Deleting $e$ now blocks the crossing by absence of an upper shortcut. A dual top-bottom barrier passes through $e^*$ and supplies a closed connection from the upper face to the top, unaffected on restoring lower edges. Its upper segment stays above $\gamma$ because no other edge of the path can be crossed. After restoration, closing $e$ blocks the crossing exactly if the lower segment exists, by the same planar duality. In the lower graph the dual edges are independent with parameter $1/2$. Bottom boundary bonds give individual edges to a common bottom vertex.

## A three-cell branch

Coordinates of cells refer to their lower left corners. Start with a rectangular core of cells $s\le x<s+m$, $0\le y<n$. On its left side add the cells $a=(s-1,y)$, $b=(s-2,y)$ and $d=(s-2,y+1)$ for $y=1,4,7,\ldots$ with $y+2\le n$. Each branch touches its core at $v=(s,y)$ by a single dual edge. Here is a branch in the graph below the path.

```text
                 core
       d    ·    │ ●   ●
       │         │
       b ── a ──── v   ●
       ·    ·    │ ●   ●
```

The dots to the left of the core denote absent cells. The three edges from $v$ through $a,b,d$ form a chain. A path following the left wall upwards detours at height $y$ through these vertices of the primal grid, in order,

$$
(s,y),(s-2,y),(s-2,y+2),(s-1,y+2),(s-1,y+1),(s,y+1).
$$

Each segment is traversed by unit steps. Its two west steps have lower faces $a,b$ and its two east steps have lower faces $d,a$. The terms at $a$ cancel in every configuration. If $p_y$ is the probability that $v$ reaches the bottom in the core alone, the branch has mean horizontal contribution

$$
\Pr(d\leftrightarrow\text{bottom})-\Pr(b\leftrightarrow\text{bottom})
=2^{-3}p_y-2^{-2}p_y=-p_y/8.
$$

Indeed the branch is a pendant chain, so it cannot change connectivity in the core. The core includes the fair edges from its bottom row to the bottom vertex.

## Choosing the width

There is a universal $c_0>0$ such that, if $n\ge m$ and $m$ is sufficiently large,

$$
\sum_{y=1,4,7,\ldots,\ y+2\le n} p_y \ \ge\ c_0\log m.
$$

Here is a proof needing only [RSW box crossing at criticality](https://arxiv.org/pdf/math/0410359#page=8) and positive association. Take $r$ a power of four, $8\le r\le m/4$. In the first $r+1$ columns of the core require a horizontal crossing of the square between heights $r$ and $2r$, and a vertical crossing from the bottom vertex to height $2r$. For the latter, use a $1$ by approximately $2$ aspect rectangle with an extra row below row zero and stop the reversed path at the first contact with that row. Thus its bottom edges have exactly the required law. The two increasing events together have probability at least an absolute constant, and the paths meet. Consequently the sum of the probabilities for side vertices at heights $[r,2r]$ to reach the bottom is at least that constant.

For each such height $j$, the next selected height $y\ge j$ differs by at most two. Requiring in addition the intervening edges along the wall costs a factor of at most four by positive association, so $p_y\ge p_j/4$. Each $y$ receives at most three terms, and the intervals $[r,2r+2]$ are disjoint across the chosen scales. This proves the bound.

Fix $m$ so large that the mean loss from the branches is at least six per core. All constants henceforth may depend on this single fixed $m$. No practical size threshold is claimed.

## A square and its reflection

Set $t=\lfloor(n-2)/(2(m+3))\rfloor$. From the left, make $t$ blocks each of width $m+3$. In block $j=0,\ldots,t-1$ take $s=3+j(m+3)$. Starting at the bottom, run three steps east along the bottom to $(s,0)$, ascend the left wall taking all the branch detours, run $m$ steps east at the top and descend the right wall straight to the bottom. Join this half to its mirror image across the vertical midline by $g=n-2t(m+3)$ bottom steps, where $2\le g<2m+8$. Traverse the mirrored half in reverse order. The three-column gaps leave room for every detour, while successive branches have at least one empty row between them. The resulting path is simple and meets the left and right sides only at its endpoints.

Reflection in the vertical midline preserves the highest-path event. When restoring left-to-right traversal after reflection, every vertical pivotal reverses sign and the horizontal signs are unchanged. The mean vertical contribution therefore vanishes.

In each core the expected contribution of the roof is at most $m(1-2^{-m})^{n-1}$. A bottom connection must pass all $n-1$ row cuts, each of which can be blocked by the simultaneous failure of its $m$ vertical dual bonds. The pendant branches cannot bypass such a cut. The cuts in the core are independent. There are also three bottom steps per block with unit contribution. Writing $E_n$ for the event that the specified crossing is highest, we get for all sufficiently large $n$

$$
\mathbb E[S\mid E_n]\le g+2t\left(3+m(1-2^{-m})^{n-1}-6\right)
\le g-4t .
$$

Since $t$ grows linearly with $n$, this proves the first assertion.

The full signed contributions of different cores, including vertical steps, are independent under $E_n$. Their dual tests use disjoint bonds and only share the bottom terminal, where a connection can stop. If $Y$ is the greatest height reached in a core from the bottom, with $Y=-1$ if nothing is reached, then $\Pr(Y\ge j)\le(1-2^{-m})^j$ for $j\ge0$. Every reachable branch cell is at most one row higher than its attachment. Counting adjacent path edges bounds the absolute contribution of each core by $C_m(2+Y)$. Thus each second moment is uniformly bounded in $n$. The variance of $S$ given $E_n$ is $O_m(n)$. Chebyshev's inequality gives the second assertion after reducing $c$.

The prescribed path has length at least $4tn$ just from ascending and descending the cores. Consequently $\Pr(E_n)\le 2^{-4tn}$. This example does not predict the sign for a typical highest path. It shows why proving positivity separately for every path cannot work, even after integrating out the entire lower graph.

## Independent finite checks

Run `python3 Checks/Percolation/branches.py`. The program checks 45 square layouts and five small graphs. For each of the 123,008 lower configurations in these five graphs it checks pivotality by deleting bonds in the primal graph and verifies the horizontal decisions independently by dual reachability. It checks the resulting means against the exact branch formula and the vertical cancellation on both reflected examples.

The small examples check local identities only. For instance, with one unreflected core of width one and height four, the horizontal mean is $129/32$. The proof uses a much wider core and ultimately a much taller core. No negative sample at a small size is needed.
