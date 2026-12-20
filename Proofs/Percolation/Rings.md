# Cancellation between the two directions of pivotal edges

**21 · A power bound on the absolute imbalance.** [Finite inequalities in Lean](Rings.lean) · [Exact checks](../../Checks/Percolation/rings.py) · [Question](https://lefttosolve.com/p/mo-109537)

Consider independent bond percolation at $1/2$ on the square lattice in a rectangle of width $\lfloor an\rfloor$ and height $n$, with $a\ge1$ fixed. Let $A$ be a left-to-right crossing. Write $N$ for the number of open pivotal edges on $A$ and set $N=0$ off $A$. Orient each pivotal from the left component to the right component after deletion. Denote by $D_e$ its sign relative to a fixed reference orientation of bond $e$, and put $D_e=0$ when it is absent or not pivotal.

**Claim.** There is an absolute $\delta>0$ such that for any deterministic real weights $|v_e|\le1$, even ones varying with $n$,

$$
H=\sum_e v_eD_e,\qquad
\mathbb E[|H|\mid A]\le C_a n^{-\delta}\mathbb E[N\mid A]. \tag{1}
$$

The reference orientations can be east and north. Taking every weight equal to one gives the score in the question. Taking unit horizontal weights and zero vertical weights gives the horizontal score.

The absolute value comes **before** averaging. Under the law biased by $N$, the expected fraction $|H|/N$ therefore tends to zero at a power rate. This does not assert a rate for $|H|/N$ under ordinary conditioning on $N>0$. It also leaves open whether $\mathbb E[H\mid A]$ tends to positive infinity. A small fraction of a growing total may still diverge.

**Scope.** This is a written percolation argument for review. Lean verifies the finite contraction over randomly located exceptions, the sum over the two matchings, and the passage from exterior tests to absolute imbalance, including the original grid convention. The planar geometry, probability estimates and asymptotic conclusion are outside the formalization.

## 1. Ingredients from critical percolation

Use square annuli centered at an endpoint of a bond. Write $\pi_j(r,R)$ for the probability of $j$ disjoint alternating primal-open and dual-open arms from radius $r$ to $R$ for even $j$. A dual-open edge crosses a closed primal bond. Use a fixed sufficiently large microscopic inner radius in $\pi_4(R)$ and absorb bounded scales into constants.

We use these results.

- RSW gives a positive lower bound for crossing any fixed-aspect rectangle of either color. Bounded chains of overlapping rectangles give crossings of prescribed tubes of positive relative width. The same-color events are positively associated. Tubes of different colors can be kept disjoint.
- [Duminil-Copin, Manolescu and Tassion, Section 6](https://arxiv.org/pdf/2007.14707#page=25), at $q=1$, gives quasi-multiplicativity and prescribed landing intervals for four arms (Propositions 6.3 and 6.5), the half-plane two-arm bound $C r/R$ (Proposition 6.6), and for some $0<\kappa<1$,

$
\pi_6(r,R)\le C(r/R)^{2+\kappa},\qquad
\pi_4(r,R)\ge c(r/R)^{2-\kappa}
$

by Corollary 6.7 and Proposition 6.8. Decreasing $\kappa$ if necessary is harmless.
- Use the medial interface exploration of [Duminil-Copin and Manolescu, Section 3.1 and Lemma 3.2](https://arxiv.org/pdf/2011.15090#page=23). When all interfaces from one circle of a ratio-two square annulus are followed to their return or their first hit on the other circle, the probability of producing a flower with two endpoints closer than $\eta$ times the target radius is arbitrarily small for sufficiently small $\eta$. Both directions of exploration are allowed.

All cuts can be made along the medial lattice, with primal and dual radii displaced by a bounded number of lattice units. We leave fixed-factor gaps when using independence. Changing radii by bounded factors costs constants by the crossing estimates and quasi-multiplicativity. Below, constants in comparisons of arm probabilities are uniform in the large ratio $L$ used for a collar.

Here are two useful consequences. Set $d_e$ equal to one plus the distance to the closest side, capped at $n/10$ and bounded below by one. Then, up to constants depending on $a$,

$$
\Pr(D_e\ne0)\le C_a\pi_4(d_e)d_e/n,\qquad
\mathbb E N\asymp_a n^2\pi_4(n)\ge c_a n^\kappa . \tag{2}
$$

Indeed, opening a pivotal joins two primal arms to the left and right sides. In the closed state a simple dual top-bottom path must pass through its dual, supplying two dual arms. Four alternating arms are necessary up to a constant fraction of $d_e$. At least one primal arm and one dual arm go to distance comparable to $n$. Outside a square of radius $4d_e$ they give a half-plane two-arm event based on the nearest side, using the half-plane containing the rectangle. Shift the center onto the side and adjust radii by constants. For $d_e$ comparable to $n$ the last factor is unnecessary. The two tests have disjoint edge sets.

For the upper sum, a dyadic strip $s\le d_e<2s$ contains $O_a(ns)$ bonds. Its contribution is at most $C_a s^2\pi_4(s)\le C_a(s/n)^\kappa n^2\pi_4(n)$ by quasi-multiplicativity and the four-arm lower bound. Sum the geometric series. For the lower sum take a central rectangle containing order $n^2$ bonds. Prescribe four landing intervals around each bond, extend the arms to the corresponding sides by RSW, and join the inner ends to the bond and its dual in a fixed box. Opening the bond costs another fixed factor. This gives probability at least $c_a\pi_4(n)$ per bond.

## 2. A ring that can interchange the two sides

The motivating idea is to study which arms exchange places as they wind around the bond. [Yao](https://arxiv.org/abs/1310.1244) studies the winding angle of alternating arms. A central limit theorem for a rescaled angle alone would leave its parity unresolved, so we compare the two orders directly.

Fix a large integer $L$ and a small $\eta>0$. A test uses the shell between radii $r$ and $4L^2r$. From radius $r$ explore **outwards** to $Lr$, and from $4L^2r$ explore **inwards** to $4Lr$. In each collar follow all medial interfaces starting on the starting circle. Stop each when it returns there or hits the target circle. A through interface is one which hits the target. Leave the region between the two resulting boundaries unexamined.

Call the test good if each collar gives exactly four through interfaces and their tips on each target circle are pairwise at least $\eta$ times that radius apart. Each exposed boundary then has two open primal arcs alternating with two open dual arcs, called petals. The unexplored gap contains the full sharp annulus between the two target circles. We use two facts about this construction.

**Transmission.** With the four petals on either side fixed, there are two cyclic color-preserving ways to join all four through the gap. These differ by a half-turn, interchanging both primal connections and both dual connections. Each occurs with conditional probability at least $c(\eta)>0$, uniformly for all sufficiently large $r$.

For detail, label petals cyclically and route four disjoint tubes, one for each pair, in the sharp annulus. Interpolate the cyclic boundary positions in a square radial parametrization after lifting the angular coordinate to the real line. Use the same cyclic order at both ends, with the lift shifted by two slots for the second matching. The separations stay bounded below in this interpolation. The tubes have width a fixed fraction of the scale depending only on $\eta$. They can be approximated by a bounded number of overlapping boxes with a transverse crossing at every joint.

At either end use the customary petal attachment. Choose the tip preceding each petal and use a separate small neighborhood of that tip. The tube enters the collar in the interval belonging to its petal and bends back across the tip to the neighboring interval, staying on the collar side of the sharp circle during the bend. The arc of the petal and the sharp interval between its endpoints bound the pocket entered from that interval. A crossing of the bend must hit the petal before it can exit via the neighboring interval. This is a planar separation statement. If it hits the petal earlier, truncate there. On the lattice one uses the primal or dual bank of the interface according to the color, with the bend at positive macroscopic distance from the tip. Equivalently, fill beyond the stopping boundary with fresh auxiliary bits for this tube test and keep only the path up to first contact. The entry and exit subintervals and the bend can have widths proportional to $\eta$ times the radius, also at a corner by using the two sides of the square. No other petal is needed for this attachment. This is the exposed-path gluing construction used, for example, in [Gassmann, Manolescu and Mohanarangan, Section 5.3](https://arxiv.org/pdf/2611.26458#page=20).

All unqueried bits in the gap are independent fair bits. Apply RSW in the tubes and their bends. The two dual joins separate the two primal joins, and conversely. This proves the claimed lower bound for each matching.

**Effect on an open pivotal.** Outside a good gap keep the entire configuration fixed, including $e$. If $e$ can be pivotal, the connections on its two sides and those from the four rectangle sides must pass through the four petals. In the medial representation this follows by cutting the four strands around $e$ and using alternating boundary conditions on the rectangle (the two primal terminal sides and the two dual sides). Pivotality requires four distinct strands continuing between the cut and the four corners. Each crosses each collar, exhausting the four through interfaces. A return pairing in the gap would prevent this. Conversely, when the pieces on both sides continue to their four respective terminals, either transmitting matching completes the four arms. The cyclic order forces exactly the two matchings described above.

The two matchings give **opposite signs** at $e$. Moreover the directions and pivotal statuses of all bonds exterior to the shell are unchanged between transmitting configurations in which $e$ is pivotal. To see the latter, contract open components on the inside. Only the two primal petals of the outer boundary can communicate with that inside, since the intervening dual arcs are closed to primal passage. With $e$ open the two primal petals are joined. Thus the same two exterior contact sets are identified for either matching. This preserves exterior connectivity even after deleting any one exterior bond, including which endpoint remains connected to the left when that bond is pivotal. One may take an extra factor of two in the exterior radius to avoid bonds on the cuts.

For several disjoint good shells the same reasoning applies in succession. Conditional on the explorations and everything except the good gaps, either pivotality is impossible or it requires just transmission in each gap. In the latter case the choices are independent given transmission, and the sign is a fixed initial sign times $(-1)$ for each exchanged pair. Each conditional order probability is at least $c(\eta)$, since conditioning on transmission only divides by a number at most one. A function of the far exterior pivotal signs is constant in this averaging.

## 3. Controlling failures without assuming independence after conditioning

Let $U$ be the event that the shell carries four alternating arms and let $B$ mean the test is bad. We first show that for every $\epsilon>0$ the two constants $L,\eta$ can be chosen so that

$$
\Pr(U\cap B)\le \epsilon\,\pi_4(r,4L^2r). \tag{3}
$$

On $U$ at least four distinct interfaces cross either collar. For the standard medial cut, alternating crossing clusters give intervening through interfaces, and conversely the banks of consecutive through interfaces give alternating arms. One way to see the count is to cut along the crossing interfaces. Between two consecutive ones the banks facing the strip have the same color. Each interface separates a primal bank from a dual bank. Selecting one crossing bank in each strip gives the disjoint alternating arms. Conversely, in each strip between consecutive opposite-color arms an interface separates them from end to end. Thus more than four through interfaces implies six alternating arms, since the number is even. Microscopic endpoint conventions can be handled by dropping fixed factors at the two ends of the arm tests.

A collar with six arms costs at most $C L^{-(2+\kappa)}$ while its four-arm probability is at least $cL^{-(2-\kappa)}$. In the other collar still require four arms, independently. Quasi-multiplicativity across both collars and the fixed-ratio intervening region therefore bounds the relative cost of either excess by $C L^{-2\kappa}$.

For the other failure, a tip arriving across a long collar also arrives across its last factor-two subannulus. Follow the same strand from its last visit to the starting circle of that subannulus. Therefore any two close tips are among the tips of the ratio-two exploration there. Lemma 3.2 cited above makes this probability smaller than any prescribed $\epsilon'$ before conditioning. Require four arms independently across the other collar. The resulting relative cost is at most $C\epsilon' L^{2-\kappa}$. First choose $L$, then $\epsilon'$ and $\eta$, then the minimum starting radius. This proves (3).

Fix $R\le d_e/8$. Take $m$ such tests inside radius $R$, starting at a fixed large radius and multiplying the starting radius by $16L^2$ each time. Use only tests ending by $R/2$. For large $R$, $m\ge c_L\log R-O_L(1)$. Write $B_i$ for their bad events. For every set $J$ of test indices,

$$
\Pr(D_e\ne0,\ B_i\text{ for all } i\in J)
\le C_a\pi_4(d_e)\frac{d_e}{n}\,u^{|J|},\qquad u<1. \tag{4}
$$

To prove this, impose (3) on the shells in $J$ only. Between successive selected shells impose four arms on the whole intervening annulus, including any unselected shells there. Do the same up to the first and beyond the last, and use the distant two-arm test of (2). Shrink intervening annuli by fixed factors if needed to give disjoint edge sets. All these events are necessary for the left side. Multiply their probabilities by independence. Joining the four-arm factors costs at most $C_0 C_1^{|J|}$ by quasi-multiplicativity, where $C_1$ is independent of $L,\eta$. There are at most two joins per selected shell and fixed-ratio buffers at the cuts. Thus choose $\epsilon$ in (3) so that $u=C_1\epsilon<1$. The cost depends only on the number of **selected** shells. The empty set is (2).

Now let $f$ be any real function of the signed pivotal indicators of bonds outside radius $R$, bounded in absolute value by one. Reveal the collar explorations, all failed shells and everything outside the remaining gaps. By Section 2, the conditional signed expectation on transmitting states acquires a factor of absolute value at most $1-b$ per good shell, with $0<b\le1$ independent of $R,n$. Here one can take $b=2c(\eta)$ after decreasing $c(\eta)$ if necessary. Therefore

$$
\begin{aligned}
|\mathbb E[D_e f]|
 &\le \mathbb E\left[|D_e|\prod_{i=1}^{m}(1-b+b\mathbf1_{B_i})\right]\\
 &\le C_a\pi_4(d_e)\frac{d_e}{n}(1-b+bu)^m\\
 &\le C'_a\pi_4(d_e)\frac{d_e}{n} R^{-\rho}
\end{aligned} \tag{5}
$$

for some absolute $\rho>0$. The second inequality expands the product and uses (4) term by term. A larger constant covers small $R$. The finite algebra, including summation over the exchanged pairs, is in `PivotalRings.signed_orders`.

## 4. Passing to the absolute imbalance

Bounded exterior tests in (5) let us handle an absolute value. This step avoids any second-moment hypothesis on the total number of pivotals.

Choose $R=n^{\kappa/8}$ and $T=n^{\kappa/2}$. Let $g(x)=\max(-1,\min(1,x/T))$. We have $|x|\le T+xg(x)$ and $g$ is $1/T$-Lipschitz. For each bond $e$ let $H_e$ be the contribution to $H$ from bonds outside radius $R$ about $e$, with their pivotal statuses computed in the **original** configuration. Deterministically $|H-H_e|\le C R^2$ by counting bonds. Thus

$$
\mathbb E|H| \le T+
\sum_e |\mathbb E[D_e g(H_e)]|
+ C\frac{R^2}{T}\mathbb E N . \tag{6}
$$

Indeed, expand $Hg(H)$ bond by bond and replace $g(H)$ by $g(H_e)$ in the term of bond $e$. The replacement costs at most $C R^2|D_e|/T$. See `exterior` and `absolute_grid` for the finite inequality.

For $d_e\ge 8R$, apply (5) and sum the dyadic bound from (2). For $d_e<8R$ simply bound by the expected number of pivotals in those strips. By (2) this gives

$$
\frac{\mathbb E|H|}{\mathbb E N}
 \le C_a\left(n^{-\kappa/2}+R^{-\rho}
       +(R/n)^\kappa+R^2/T\right).
$$

All four terms decay as powers of $n$. Conditioning on a crossing divides both expectations by the same probability. This proves (1).

## 5. Checks and limitations

Run `python3 Checks/Percolation/rings.py`. The first experiment uses two four-cycles joined by four spokes, with two antipodal ports on each cycle. Out of 4,096 bond configurations, 320 connect the two pairs straight through and 2 connect them in exchanged order, with the two components separate. The program checks the sign of a central test bond by deletion and verifies unchanged exterior signs with 16 different choices of exterior wiring. It also checks the product formula for up to nine independent copies of this example. Equal probabilities of the two orders would give an incorrect result here.

The second experiment enumerates seven ordinary rectangles. It computes the original radial score by deletion, checks its signed mean against a different horizontal transfer calculation, and checks (6) in integers. For example, on the $3$ by $3$ square the three conditional means are

| Signed | Absolute signed | Unsigned |
| ---: | ---: | ---: |
| $125792/82623$ | $126206/82623$ | $153674/82623$ |

These tests check conventions and finite identities. They cannot establish a power law. In particular (1) does not give a usable numerical exponent or a threshold for small rectangles. An argument for positive divergence still has to control the small residual bias of the transmitting orders and how it aligns across many scales.
