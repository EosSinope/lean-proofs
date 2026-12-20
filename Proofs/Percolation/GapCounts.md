# How much directional bias would suffice?

**29 · Counting both signs at a specified scale.** [Gap definition](Gap.md) · [Contrast and boundary estimates](GapScales.md) · [Problem](https://lefttosolve.com/p/mo-109537)

This is a written argument. The estimate in terms of four arms uses box crossing and separation. The numerical exponent below additionally uses OpenAI's square-lattice preprint. The sign of the interior contrast is still unknown.

## Abundance of both signs

Fix the aspect ratio. Write $\pi_4(t,n)$ for the probability of four alternating arms in a full-plane annulus with radii $t,n$. Let $B_t^+$ and $B_t^-$ count LR and RL gaps respectively, of lengths $t<k\le2t$, with count zero on crossing. For $t$ above a fixed lattice constant and $n/t$ sufficiently large,

$$
\mathbb E B_t^+\ \asymp_a\ \mathbb E B_t^-\ \asymp_a\
 \frac{n^2}{t}\,\pi_4(t,n). \tag{1}
$$

The same estimates hold after retaining only those gaps whose starting vertex is farther than $n^{1/4} k^{3/4}$ from all four sides.

**Upper bound.** Assign the start of each gap to a square of side $t$. As in [result 28](GapScales.md), at most $O(t)$ starts in a square qualify. Both terminal paths and the two pieces of the dual barrier meeting the segment give four alternating arms from a box of radius $O(t)$ out to a constant fraction of the distance $d$ to the nearest side. For the alternating order, truncate the terminal paths and the barrier at the enlarged box. Outside the box the two portions of the barrier still separate the terminal paths, and they go to the top and bottom respectively. The four exterior endpoints thus have the cyclic order of the sides. Paths can be taken up to their first hits of their own sides, using the last visits to the enlarged box before those hits. The bound also follows by restricting this ordered family to a concentric annulus.

Group distances dyadically, rounding up to order $t$ and capping at order $n$. Outside a larger box of radius $O(d)$, a primal and a dual arm must still extend to order $n$ in a half-plane along the nearest side. Their half-plane probability is $O(d/n)$. Use disjoint annuli as in result 28. With at most $C_a nd/t^2$ squares the cost of a group is at most

$$
 C_a\frac{d^2}{t}\pi_4(t,d)
 \le C'_a\frac{n^2}{t}\pi_4(t,n)(d/n)^\kappa.
$$

Here we used quasi-multiplicativity and $\pi_4(d,n)\ge c(d/n)^{2-\kappa}$ for an absolute $\kappa>0$. Tests across bounded ratios can be dropped, at a constant cost. Sum the geometric series. The inputs are [Duminil-Copin, Manolescu and Tassion, Propositions 6.3, 6.5, 6.6 and 6.8](https://arxiv.org/pdf/2007.14707#page=25).

**Lower bound.** Place order $(n/t)^2$ centers in a central rectangle a fixed fraction of $n$ from every side, with spacing $100t$. At one center work in coordinates in units of $t$. The following uses boxes and tubes with widths fixed in those units. We can make order $t$ different rows have qualifying gaps at this center with probability at least $c_a\pi_4(t,n)$.

* Arrange an open vertical crossing at each of the two lateral positions $[-0.90,-0.80]$ and $[0.80,0.90]$, covering heights $[-0.25,0.25]$. Attach these crossings to outgoing primal arms on their respective sides.
* Surround $[-0.60,0.60]\times[-0.15,0.15]$ with a closed-dual circuit inside $[-0.72,0.72]\times[-0.40,0.40]$. Attach the top and bottom of the circuit to outgoing dual arms. One can require open-dual crossings of four overlapping strips forming the frame, with the two outgoing paths extended into the enclosed box so they must hit the circuit. The primal attachments approach from outside the frame and cross their designated vertical strips.
* Continue the four arms to the four sides, with the two primal arms connected to the left and right sides and the two dual arms to the top and bottom. For the opposite sign, turn **all four** by a half turn in an intermediate annulus before continuing them, preserving their cyclic order.

For precision about the cost, take four separated landing intervals in the cardinal directions on each rim of the annulus from radius $20t$ to a small fixed fraction of $n$. Use four alternating arms landing there with short crossing extensions in disjoint end boxes. This has probability at least $c_a\pi_4(t,n)$ by arm separation and quasi-multiplicativity. In the fixed-ratio inner region use four disjoint corridors between radii 2 and 20. For the turned choice they follow the same radial interpolation of angle from zero to $\pi$ with starting angles a quarter turn apart. They have positive mutual clearance, so a fixed finite collection of overlapping boxes and transverse crossings suffices. At the outer rim continue in separated corridors to the four rectangle sides. The crossing extensions permit gluing by same-color crossings in their landing boxes. The two colors use disjoint tubes, and fixed-aspect crossing costs are bounded below uniformly. This construction needs no asymptotic formula for an angular Fourier coefficient.

The dual arms joined through the circuit prevent a crossing. No terminal can enter the central box. In each row with height in $[-0.10,0.10]$ there is a terminal mark on each vertical primal crossing. A mark of the other type cannot intervene between a primal crossing and the frame on that side. To make this last point explicit, take a simple top-bottom dual barrier using the **opposite** flank of the circuit and the two dual arms. Keep its outgoing arms outside the central height band until they are beyond the lateral strips, by the choice of the initial tubes. The horizontal segment from the primal crossing up to the near flank lies on that crossing's side of this barrier. For the other primal crossing use the other choice of flank. Equivalently, the dual frame with its two outgoing arms separates the two outside portions of that row in the complement of the enclosed region. Additional terminal contacts on a flank can only move the last mark toward the frame. The two marks adjacent to the neutral interval are therefore of opposite prescribed types, at distance between $1.20t-O(1)$ and $1.80t+O(1)$. The slack covers lattice rounding. All these starts pass the interior filter for $n/t$ large. Different centers count distinct gaps. Linearity of expectation finishes the lower bound without independence between centers.

## A numerical target for the remaining sign

Let $U^*(r)$ count in expectation all retained transitions of distance at most $r$. Set

$$
\theta(r)=
 \frac{\sum_{k\le r} H_k^*-\sum_{r<k\le2r} H_k^*}{U^*(2r)}.
$$

This lies in $[-1,1]$ when defined. The exact contribution at this scale is $D^*(r)=\theta(r) U^*(2r)/(2r)$. The numerator rewards short LR and longer RL transitions and penalizes their reversals. Thus $\theta$ measures a **difference between two distance ranges**.

Taking the four-arm estimate of [OpenAI, *Square-lattice FK interfaces and nested loops*, Sections 16.2–16.3](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Square-lattice-FK-interfaces-and-nested-loops-for-1-leq-q-lt-4-September-23-2026/paper.pdf) as input gives

$$
\frac{U^*(2r)}{2r}=(n/r)^{3/4+o(1)}
\quad\text{as }n/r\to\infty,\quad r\to\infty . \tag{2}
$$

To see the uniformity, first fix a large annulus ratio $M$. The preprint's fixed-ratio envelopes and quasi-multiplicativity give $M^{-5/4\pm\varepsilon}$ bounds for all sufficiently large inner radii, with multiplicative gluing costs absorbed by enlarging $M$. Iterate as in Section 16.3. Inner radii below the fixed threshold cost a bounded factor. Thus for each $\varepsilon>0$ the four-arm probabilities are bounded above and below by constants times $(t/n)^{5/4\mp\varepsilon}$. Apply (1) at $t=r$ for the lower bound, and sum the upper bound for $t=r,r/2,\ldots$ down to the lattice scale. The smallest lengths need only the upper bound, whose argument starts from a fixed microscopic radius. The series converges geometrically for $\varepsilon<1/4$.

For example, choose $r$ the largest power of two at most $\sqrt n$. If $\theta(r)\ge (r/n)^\beta$ for any fixed $\beta<3/4$, then this one scale contributes at least $n^{(3/4-\beta)/2-o(1)}$. If the sum of the **remaining** retained dyadic contrasts through cutoff $R\asymp n$ is bounded below by a constant independent of $n$, [result 28](GapScales.md) gives divergence of the original signed mean. Both sign conditions are open. Neither a four-arm exponent nor a crossing formula alone distinguishes the two orders around an annulus.
