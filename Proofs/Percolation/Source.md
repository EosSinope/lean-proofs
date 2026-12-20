# Adding one source contact can increase the signed mean

**26 · Comparison obstruction.** [Exact checks](../../Checks/Percolation/source_merge.py) · [Cut bounds](Bias.md) · [Original question](https://lefttosolve.com/p/mo-109537)

Fix a prefix of a square and consider the first cut after it. Let $S$ be the rows connected to the left terminal on the prefix frontier. All other slots are separate singletons. Write $R(S)$ for the expected signed pivotal count **on that cut**, conditional on a crossing, with the remaining bonds independent and fair. Every pivotal on the cut points east. Indeed, a crossing cannot use a singleton dead end, and returning to the source cannot be essential.

Even in this setting, adding a single row to $S$ can **increase** $R(S)$. The increase can have an unbounded multiplicative factor. This rules out proving a fully wired minimum by successive monotone attachments to the source. It leaves the direct comparison with the fully wired state open beyond [ten rows](Bias.md).

## Exact example

On a square of side 10, freeze three horizontal steps from the left. To realize the prefix, open exactly the three-step horizontal lines in the selected rows, closing the other prefix bonds. Leave the last seven steps independent, with eleven rows numbered 0 through 10. Let $S=\{0,1,2,3\}$. With a common denominator of $2^{137}$ before conditioning, the counts are

| Source rows | Crossing count | Pivotal occurrences on cut 4 | Conditional mean |
| --- | ---: | ---: | ---: |
| $S$ | 76122108186625038296865940965216461255680 | 38026309292104686716072989694139048403712 | 0.49954356 |
| $S\cup\{10\}$ | 88452876181594145967998616847470415191808 | 44350467650844398473679191433325655709440 | 0.50140221 |

Twice the pivotal count is strictly below the crossing count in the first case and strictly above it in the second.

Two integer algorithms reproduce both columns. The first uses ordinary bond duality. Inactive slots may be forced closed as their bonds lead to dead ends. In the transposed dual they become forced-open bonds on the bottom row. Count dual crossings $F(S)$, retaining a factor two for each redundant bit. The pivotal count is

$$
\sum_{y\in S}\big[F(S\setminus\{y\})-F(S)\big],
$$

since deactivating a row loses exactly the crossings using its cut bond pivotally. The second method scans primal rows with two terminals, discards crossings, and on failures sums the number of closed active source bonds minus the number open. Pairing assignments differing at a bond cancels every pair except the failures that become crossings. The code also compares all 186 source-set and shape combinations for one to five rows and two to four remaining steps.

## An unbounded factor

Consider a square of side $8n$ with the first $2n$ steps frozen as above. Translate the front to $x=0$, so $6n$ horizontal steps remain. Put

$$
S_n=[n,3n]\cap\mathbb Z,\qquad T_n=S_n\cup\{7n\}.
$$

There are absolute constants $c,C,\eta>0$ such that, for large $n$,

$$
0<R(S_n)\le C\frac{\log n}{n},\qquad R(T_n)\ge c n^{-1/2+\eta}.
$$

**Upper bound.** The crossing probability from $S_n$ is bounded below by the box-crossing estimate in the band of those rows. For a slot $y\in S_n$, let $d=1+\min(y-n,3n-y)$. The probability that its source bond is open pivotal is at most $C/(nd)$.

To see this, force unused slots closed, and close the tested pivotal. A simple dual top-to-bottom blocking path must use the dual of the tested bond. On the right of that bond there is still an open path from $(1,y)$ to the sink. Near the bond we therefore have three half-plane arms, dual, primal, dual, up to scale proportional to $d$. At least one of the dual arms stays on random bonds out to distance proportional to $n$. Indeed the simple dual path visits the left boundary in top-to-bottom order. Two consecutive boundary excursions with interlaced endpoints would intersect, or the path could not reach the bottom without revisiting the part above it. Equivalently, two disjoint arcs joining the top and bottom respectively to two left boundary contacts cannot have alternating endpoints. Thus the upper arm cannot use forced bonds below the segment, and the lower cannot use forced bonds above it. Choose the arm toward the farther end. Together with the primal arm this gives two half-plane arms at larger scales.

Use disjoint annuli, for instance out to $d/8$ and from $2d$ to $n/4$, omitting a vacuous test at bounded $d$ or at $d$ comparable to $n$. The corresponding upper bounds are $C/d^2$ and $Cd/n$. Bounded lattice offsets at the flat boundary are harmless by enlarging to a half-plane containing both lattices and trimming the radii by constant factors. These are [Duminil-Copin, Manolescu and Tassion, Proposition 6.6](https://arxiv.org/pdf/2007.14707#page=26) at $q=1$, using duality for the three-arm colors. Independence gives the product. Sum over the slots and divide by the crossing probability. A single open line also gives strict positivity.

**Lower bound.** In the band $6n\le y\le8n$, ask for the extra source bond to be open and its right endpoint to reach the sink inside the band. This costs at least $c n^{-1/2+\eta}$ by [equation (6.22) of the same paper](https://arxiv.org/pdf/2007.14707#page=31) for a free half-plane at $q=1$. In detail, take a half-plane arm from a fixed microscopic radius to $n/2$ at $(1,7n)$. Connect its start to the point by opening a bounded box. An open half-circuit between radii $n/8$ and $n/4$ joins this arm to a horizontal crossing of the band starting at $x=1$ within distance $n/16$ of row $7n$ and staying in that thinner strip. These extra events have probabilities bounded below by box crossing and combine by positive association.

Independently block the old sources below this band. Ask for a dual path from the bottom across the height of the strip $2n\le x\le3n$ up to level $5n$, and a dual horizontal crossing from the left dual boundary to $x=4n$ in the band $4n\le y\le5n$, rounding to dual coordinates. These two paths meet. Their union reaches the forced-closed part of the source boundary above $S_n$. With the extra slot switched off, this extends to a dual top-to-bottom barrier. The cost is bounded below by [box crossing](https://arxiv.org/abs/2011.04618) and positive association of closed bonds. Only random bonds disjoint from the top band are needed for this test.

Hence the extra bond is open pivotal with probability at least $c n^{-1/2+\eta}$. No negative occurrences can cancel it. Dividing by the crossing probability only increases the bound. The ratio $R(T_n)/R(S_n)$ therefore grows at least as fast as a positive constant times $n^{1/2+\eta}/\log n$.

The asymptotic argument is a written proof for review. These are fixed prefix wirings. Their probabilities in the original sample can be very small, and neither the example nor the bound decides the unconditional growth problem.
