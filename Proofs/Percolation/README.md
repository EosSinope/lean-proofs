# How large can the signed pivotal count be?

**14 · Finite rectangles.** We determine the sharp horizontal range, give a boundary cluster formula and compute a directional derivative. The question about divergence of the conditional mean remains open.

[Original question by DmitryZ](https://mathoverflow.net/q/109537) · [Left to Solve](https://lefttosolve.com/p/mo-109537) · [Independent specifications](../../Audit.lean) · [Reproduce the counts](../../Checks/Percolation/README.md)

## The observable

Take the rectangle of lattice vertices $[0,w] \times [0,h]$ with unit nearest-neighbour bonds. Open each bond independently with probability $1/2$. Condition on a crossing from the left side to the right. A pivotal bond is one whose removal destroys every such crossing. Every simple crossing uses it in the same direction.

Let $H$ count the horizontal pivotal bonds traversed rightward minus those traversed leftward. The [original score](Grid.lean) also counts vertical pivotals with sign given by the change of distance from the origin. Reflection across the horizontal midline reverses the vertical part and preserves the crossing event. The two conditional means therefore agree. This cancellation is already formalized in [the project's first reduction](https://github.com/lefttosolve2/open-math-agents/pull/285706).

## Sharp horizontal range

For every crossing configuration with $w\ge 2$ and $h\ge 1$,

$$
-(w-2)\left\lfloor\frac{h-1}{3}\right\rfloor
\le H \le
w+(w-2)\left\lfloor\frac{h}{3}\right\rfloor.
$$

Both endpoints are attainable at every such size. The lower endpoint on squares is asymptotic to $-n^2/3$. Consequently no subquadratic error can bound the negative part on every configuration.

![Two extremal crossings. The 8 by 8 minimum has twelve horizontal pivotals directed left. The maximum has twenty directed right.](extrema.svg)

The arrows mark horizontal pivotal bonds. Grey segments are the remaining open bonds. A crossing may start or end anywhere on the shaded sides. The bottom row is row zero.

### Proof of the bounds

[Cut.lean](Cut.lean) proves both inequalities. The proof uses a two-unit integral flow and allows all left-side vertices as sources and all right-side vertices as sinks.

1. Send one unit along a crossing. For the second unit, allow every open direction except those carrying the first unit forward. Allow a second use of a forward direction when it is the unique exit of a separating cut. Backward traversal can cancel a first traversal.
2. If the second unit cannot reach the right side, let $C$ be the vertices reachable from the left under these rules. Every open edge leaving $C$ already carries one unit outward. The net flow across $C$ is one, so there is exactly one exit. The rule permits that exit, a contradiction. This is the residual path argument in [CutFlow.residual](Cut.lean).
3. An oriented bond is a unique exit of a separating cut precisely when it is pivotal in that direction. Deleting a pivotal gives such a cut by taking everything still reachable from the left. Conversely every crossing must use a unique exit. Hence the combined net flow has magnitude two exactly on pivotals.
4. For a bond between columns $i$ and $i+1$, write $f$ for the rightward net flow and $s$ for its signed pivotal contribution. Then $|3s-f|\le 1$ for each of the five possibilities $f=-2,-1,0,1,2$. Summing over the $h+1$ bonds gives $|3H_i-2|\le h+1$, since the net flux is two. Integrality gives the two rounded interior bounds.
5. On each outer cut every pivotal is rightward and there can be at most one. For example, take any simple crossing that starts at its last visit to the left side and stops at its first visit to the right. It crosses each outer cut exactly once. Adding the two outer contributions and the $w-2$ interior bounds gives the claim.

### Proof of attainment

The following construction is a written proof. The [witness generator](../../Checks/Percolation/extrema.py) checks examples by deleting edges. The general construction has not been formalized in Lean.

For $w=2$, one complete row gives the maximum and two complete rows give the minimum. Now let $w>2$. A single run is one horizontal row. A paired run consists of two consecutive horizontal rows connected vertically at each interior end. The two choices of row let a crossing avoid any individual horizontal edge of a paired run. Stack the runs from bottom to top, connecting the exit of each run to the entry of the next by a single vertical edge. Interior runs occupy columns $1$ through $w-1$. Extend the first run to the left boundary and the last to the right boundary. For a pair, extend both rows. Close every unspecified bond.

- **Minimum.** Start with a paired run to the right. Repeat a single run to the left and a paired run to the right $k=\lfloor(h-1)/3\rfloor$ times. This consumes $3k+2$ rows. Exactly the $k$ leftward single runs contribute, giving $-k(w-2)$.
- **Maximum.** Start with a single run to the right. Repeat a paired run to the left and a single run to the right $k=\lfloor h/3\rfloor$ times. This consumes $3k+1$ rows. The $k+1$ rightward single runs contribute $(k+1)(w-2)+2$.

Only the first and last runs meet the corresponding sides. Between runs there is exactly one connection, so no crossing can bypass a single run or reverse its traversal direction. Unused rows need no open edges.

## Two exact identities for the mean

**Boundary contacts.** In a configuration without a crossing let $L$ be the vertices reachable from the left and $R$ those reachable from the right. Define $N(u,v)$ to count configurations without a crossing where adjacent vertices $u,v$ satisfy $u\in L$ and $v\in R$. Let $A$ count configurations with a crossing. Then

$$
\mathbb E[H\mid \mathrm{crossing}] =
\frac{1}{A}\sum_{u\to v} (N(u,v)-N(v,u)),
$$

where the sum uses each horizontal bond once, pointing right. Deleting the oriented pivotal gives precisely the corresponding contact. Inserting that edge reverses the map. All configurations have equal weight, so no factor of two appears. [Contacts.lean](Contacts.lean) proves the weighted identity for arbitrary ordered-pair weights and the exact radial formula.

**Directional response.** With the original open bonds still traversable both ways, independently add each possible outward arc with probability $t$. Let $P_+(t)$ be the resulting crossing probability. Define $P_-(t)$ using inward arcs and write $P_0$ for the unmodified probability. Outward means increasing squared distance from the origin. Then

$$
\left.\frac{d}{dt}\frac{P_+(t)-P_-(t)}{P_0}\right|_{t=0}
=\mathbb E[H\mid \mathrm{crossing}].
$$

[Response.lean](Response.lean) represents the numerator by the difference in newly gained crossings. It uses actual directed reachability and differentiates the finite Bernoulli polynomial. Only singleton additions contribute at zero. A singleton creates a crossing precisely at a contact. The derivative uses the polynomial extension to real $t$.

The signed response idea also appears in [the project's discussion](https://lefttosolve.com/api/desk/board?problem=mo-109537) in a December 7 note by @alecdibble. That note varies orientation probabilities. Here the perturbation adds one-way arcs to an undirected sample.

## Fluctuations

[Result 29](GapCounts.md) estimates how many transitions point each way in a specified distance range and gives a quantitative target for the remaining bias. Only the numerical exponent uses the square-lattice interface preprint.

[Result 27](Gap.md) counts the signed transitions between the two terminal clusters along each row. Including all distances gives an exact signed sum over pairs of pivotal edges. [Result 28](GapScales.md) bounds contributions from large distances and from a growing boundary layer. A lower bound for the average interior comparison remains open.

[Result 26](Source.md) shows that the conditional signed mean on the next cut can increase by an unbounded factor when just one row is connected to the source. It also gives an exact example on a square of side ten.

[Results 24 and 25](Bias.md) prove a directional bias on the second cut in every rectangle of width at least two, and on every cut at all widths for strips with up to ten rows of vertices. For those strips the fully wired source minimizes the conditional mean on the next cut. The bounds for strips use a finite integer calculation and a geometric tail estimate.

[Result 23](Spread.md) gives a growing lower bound on the expected absolute signed count. It also gives a fixed positive probability of deviation from every deterministic center on the scale of the square root of the expected number of pivotals. The proof uses local parallel routes and standard percolation estimates. Lean checks the finite probability inequalities.

## Cancellation within crossings

[Result 21](Rings.md) gives a written argument that the mean absolute signed count is smaller than the mean unsigned count by a power of the side length. It uses two possible ways to connect alternating arms through a ring. The finite inequalities are checked in Lean. The power bound is an upper estimate, leaving the direction of the residual bias open.

## What remains

[Result 22](Branches.md) rules out a nonnegative estimate uniform in the highest crossing. Small three-cell branches can force a linearly negative mean even when all bonds below that path remain independent and fair.

[Result 20](Dual.md) proves an exact duality in Lean. A written argument shows that adding one column changes the signed mean by a quantity tending to zero. This lets us move the square problem to a rectangle with crossing probability exactly one half. The required advantage above one half remains open.

[Result 19](Fixed.md) recovers the signed mean to vanishing error from a fixed number of paired crossing comparisons. The proof uses a short exploration and positive weights. The finite estimate is verified in Lean. Growth would follow from a large enough advantage at one pair and bounded losses at the remaining pairs.

[Result 18](Strips.md) rules out proving the comparison one vertical configuration at a time. For a rare family of such configurations, the conditional horizontal mean tends to negative infinity.

[Result 17](Local.md) bounds the error from discarding all but a shrinking fraction of the arrow counts by $1/M$, where $M$ is the number of horizontal bonds. The unconditional estimate and its application to paired crossing probabilities are verified in Lean. The local comparison that would imply divergence remains open.

[Result 16](Pins.md) reduces divergence to two estimates on forcing a random subset of horizontal edges to point east. The one-edge identity and the conditional implication are proved in Lean. The two estimates remain open.

[Result 15](Conditioning.md) also rules out proving positivity by averaging middle bonds using reflection symmetry and independence between the two halves alone.

For every fixed $a\ge 1$, does the signed mean tend to $+\infty$ when $w=\lfloor an\rfloor$ and $h=n$? The extremal examples show why a proof needs information about probabilities. The formulas identify exactly which imbalance to estimate. The [finite data](../../Checks/Percolation/README.md) are evidence about this imbalance. They do not prove eventual positivity or divergence.

The grid definitions adapt [@romechenko's formal statement](https://github.com/lefttosolve2/open-math-agents/pull/138814). The Lean modules here contain no assumed version of the open conjecture.
