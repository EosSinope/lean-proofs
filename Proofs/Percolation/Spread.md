# A growing lower bound on fluctuations of the signed pivotal count

**23 · Spread about every center.** [Lean estimates](Spread.lean) · [Exact checks](../../Checks/Percolation/spread.py) · [Original question](https://lefttosolve.com/p/mo-109537)

Fix $a\ge1$. On the square-lattice rectangle of width $\lfloor an\rfloor$ and height $n$, take independent fair bonds. Condition on a left-right crossing $A$. Let $N$ be the number of open pivotal bonds, and $S$ their signed count, positive for a step east or north and negative for a step west or south in the direction of the crossing. Put $M_n=\mathbb E[N\mid A]$.

**Theorem.** For some $c_a>0$, all sufficiently large $n$, and every real number $b$,

$$
\Pr\big(|S-b|\ge c_a\sqrt{M_n}\mid A\big)\ \ge\ c_a . \tag{1}
$$

The same estimate holds for just the horizontal score. In particular

$$
\inf_{b\in\mathbb R}\mathbb E[|S-b|\mid A]\ \ge\ c_a^2\sqrt{M_n},
\qquad \operatorname{Var}(S\mid A)\ \ge\ c_a^3 M_n .
$$

Since $M_n\ge c'_a n^\kappa$ for some absolute $\kappa>0$, **the expected absolute signed count tends to infinity**. Together with [result 21](Rings.md), this places the absolute moment between a growing lower bound and a vanishing fraction of the mean total count. The lower bound here is independent of the direction-swapping argument in result 21.

The question asks for the **signed mean** to go to positive infinity. A mean of zero is compatible with (1). The missing quantity is identified in Section 4.

This is a written proof using standard estimates on alternating arms. Lean checks the finite probability inequalities for an arbitrary mixture of shifted walks. The identification of this mixture on the grid and the estimates on its length are written arguments.

## 1. Two local choices with the same exterior connections

Place a square box of side four in the bulk. In coordinates relative to the box its vertices are $\{0,\ldots,4\}^2$. The box owns all 40 bonds with both endpoints there. Use two prescribed states.

- **Single.** Open the four horizontal bonds from $(0,2)$ to $(4,2)$. Close all other bonds of the box.
- **Parallel.** In addition open the detour $(1,2)\to(1,3)\to(3,3)\to(3,2)$, with the length-two segment split into unit bonds. Keep everything else closed.

```text
single                 parallel

                          o──o──o
                          │     │
o──o──o──o──o          o──o──o──o──o
```

The same two boundary vertices are connected in both states. All other boundary vertices are isolated within the box. In particular the detour never touches the boundary. The two states have equal probability.

Use a regularly spaced collection of these boxes in the central half of the rectangle, with centers at least 20 lattice units apart. Call a box active if it has one of the two states. Reveal all bonds outside the boxes. Reveal which boxes are active and all individual bonds of inactive boxes. Conditional on what has been revealed, each active box independently chooses between its two states with probability $1/2$ each.

Replace each active box by a single abstract link between its two ports. Crossing, pivotality and orientation for every bond outside the active boxes are determined by this reduced graph. This follows by performing the same replacement after deleting any one such bond. Crossing therefore does not bias the remaining choices.

Call an active box relevant if its link is an open pivotal for the reduced crossing. Let $K$ count these links, setting $K=0$ off $A$. An irrelevant box contributes nothing, because the crossing can avoid its entire interior. In a relevant box let $\sigma=1$ for traversal to the east and $\sigma=-1$ to the west. The single route contributes $4\sigma$. The parallel route contributes $2\sigma$ because the two bonds at the ends remain pivotal and the two middle routes can bypass one another. There is no vertical pivotal in either state.

Consequently, conditional on the revealed information $\mathcal F$ on $A$,

$$
S = B + \sum_{j=1}^K \xi_j,\qquad
B=S_{\rm outside}+3\sum_{j=1}^K\sigma_j, \tag{2}
$$

where the $\xi_j$ are independent fair signs. Any factors $\sigma_j$ may be absorbed into the fair signs. The same formula works if the outside score counts only horizontal bonds. The offset and number of steps can be strongly dependent.

## 2. Enough relevant boxes

Use $\pi_4(r,R)$ for the probability of four alternating open and closed dual arms in a square annulus. Write $\pi_4(R)$ for a fixed microscopic inner scale. We use RSW, quasi-multiplicativity, prescribed landing intervals, the half-plane two-arm estimate and the strict four-arm lower bound. See [Duminil-Copin, Manolescu and Tassion, Propositions 6.3, 6.5, 6.6 and 6.8](https://arxiv.org/pdf/2007.14707#page=25) for $q=1$. From these inputs, [the strip estimate in Section 1 of result 21](Rings.md#1-ingredients-from-critical-percolation) gives

$$
M_n\asymp_a n^2\pi_4(n),\qquad
r^2\pi_4(r)\le C(r/n)^\kappa n^2\pi_4(n)\quad(1\le r\le n).
$$

We claim

$$
\mathbb E[K\mid A]\ge c M_n,\qquad
\mathbb E[K^2\mid A]\le C M_n^2 . \tag{3}
$$

Constants in (3) can depend on $a$. The microscopic costs may be very small, but they are fixed.

**First moment.** For each box prescribe the single state. Outside a larger fixed square, require four alternating arms with open arms to left and right, closed dual arms to top and bottom, landing in four prescribed separated intervals. The probability is at least $c_a\pi_4(n)$ by arm localization and RSW. To see the fixed-size hookup, continue the horizontal open arms to the left and right ports in row two and the two dual arms to the faces immediately above and below the bond from $(2,2)$ to $(3,2)$. In the single state the dual segments above and below meet no obstructing open bond. One may require straight approaches in separate small corridors in the larger square, leaving only this final prescribed pattern in its center. The separated clockwise order permits disjoint routing. Only a fixed number of additional bonds need be specified. Closing the chosen horizontal bond gives a dual top-bottom crossing. This event certifies a relevant link and an actual crossing, irrespective of how other boxes are classified. Summing over order $n^2$ boxes gives the first assertion.

**Second moment.** Relevance forces a pivotal at the first port bond in either state. Its probability is at most $C_a\pi_4(n)$. For two boxes at distance of order $r$ in the bulk, the joint event requires four arms around each to a small fraction of $r$ and four arms from a constant multiple of $r$ to a constant fraction of $n$ around the pair. These tests use disjoint annuli. If $r$ is comparable to or larger than $n$, use the two separate tests to scale comparable to $n$ only. For bounded $r$ absorb the microscopic scales in a constant. This yields for dyadic $r\le n$

$$
\Pr(\text{both relevant})\le C_a\pi_4(r)^2\pi_4(r,n)
\le C'_a\pi_4(r)\pi_4(n).
$$

Per first box there are at most $C r^2$ choices at this scale. The dyadic sum of $r^2\pi_4(r)$ up to $n$ is at most $C n^2\pi_4(n)$ by the strict exponent bound. Pairs farther than $n$ contribute at most $C_a n^4\pi_4(n)^2$ in total, and the diagonal adds only $O_a(n^2\pi_4(n))$. Division by $\Pr(A)$ costs a bounded factor by RSW, proving (3).

## 3. A shifted walk cannot concentrate

For independent fair signs and fixed real $x$ put $Y=x+\sum_{j=1}^k\xi_j$. Then

$$
\mathbb E Y^2=x^2+k,\qquad
\mathbb E Y^4=x^4+6kx^2+3k^2-2k\le3(\mathbb E Y^2)^2.
$$

For $k>0$, the second moment inequality applied to $Y^2$ gives $\Pr(2Y^2\ge k)\ge1/12$ uniformly in the offset. Indeed the event $Y^2\ge \mathbb EY^2/2$ accounts for at least half the second moment, and Cauchy–Schwarz bounds its contribution by the square root of the fourth moment times the square root of its probability.

More generally if $\mathbb E K\ge L>0$ and $\mathbb E K^2\le C$, the same argument gives $\Pr(2K\ge L)\ge L^2/(4C)$. Apply this in the conditional crossing law and take $x=B-b$ in (2). The offset and length are already known given $\mathcal F$. Thus

$$
\Pr\big(2(S-b)^2\ge K,\ 2K\ge L\mid A\big)\ge L^2/(48C).
$$

On this event $|S-b|\ge\sqrt L/2$. Apply (3) and reduce $c_a$ if necessary to obtain (1). In [Spread.lean](Spread.lean) the finite inequality is `PivotalSpread.mixture`, with `second`, `fourth` and `spread` covering the shifted walk. The Lean proof uses pointwise quadratic bounds that give the same constants.

## 4. Where the sign resides

Taking conditional expectations in (2) gives the exact identities

$$
\mathbb E[S\mid A]=\mathbb E[B\mid A],\qquad
\operatorname{Var}(S\mid A)=\operatorname{Var}(B\mid A)+\mathbb E[K\mid A].
$$

The independent steps contribute a diverging variance but exactly zero drift. A lower bound on the signed mean requires information about the orientation of pivotal links and the score in the rest of the graph. Equation (1) alone does not distinguish positive drift from negative drift.

## Finite checks

Run `python3 Checks/Percolation/spread.py`. The program checks 252 actual grid configurations by deleting their open bonds, including a bypass making the first patch irrelevant. It also checks the moment formulas and the shifted tail bound in exact integer arithmetic for 8,384 length and offset pairs. These examples test the finite identities. The growth estimate uses the arm bounds in the written argument.
