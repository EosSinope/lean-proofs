# A negative mean after symmetric conditioning

**15 · Counterexample to a proposed comparison.** The unconditioned problem in [result 14](README.md) remains open. This example rules out a way of trying to prove positivity by averaging only the middle bonds and appealing to the symmetry and independence of the halves.

On an 11 by 10 grid, condition each half independently on the same pair of reflected wiring patterns described below. Keep all middle bonds independent and fair. Among the 8,192 equally likely outcomes, 5,890 admit a crossing. They have 1,260 rightward and 1,922 leftward horizontal pivotal occurrences. The conditional mean given a crossing is therefore

$$
(1260-1922)/5890=-331/2945.
$$

Reflection in the horizontal midline preserves the conditioned law and changes the sign of the vertical contribution. The original signed score has the same negative mean under this conditioning.

## The family

Let the width be $2m+1$ and the height $2m$, for $m\ge 2$. The middle bonds join the two columns $m$ and $m+1$. Choose a low or high pattern by an independent fair coin on each side.

- A low pattern marks rows $0$ through $m-1$. A high pattern marks rows $m+1$ through $2m$.
- On the column next to the middle cut, join consecutive marked vertices vertically and consecutive unmarked vertices vertically. Leave the bond between the groups closed.
- On that side, open a straight horizontal corridor from every marked vertex to its outer boundary. Close every other bond of that half.

Equivalently, start with independent fair bonds and condition on the event that the wiring of each half is one of its two specified patterns. The patterns have equal probability. The middle bonds retain their original law. The halves are independent of one another, but individual bonds **within** a half are now dependent. This distinction is essential.

Inside either half, all marked vertices belong to one connected component and all unmarked vertices to another on the central column. No corridor bond is pivotal for a left-right crossing, since there are at least two corridors to the same marked component.

## Counting

Put $k=2^m-1$, the number of nonempty subsets of an $m$-bond bundle.

**Matching patterns.** Only the $m$ middle bonds joining the two marked groups can provide the crossing. A nonempty bundle suffices. A singleton gives one rightward pivotal. The other $m+1$ middle bonds are unrestricted. For each of the two matching choices there are $k2^{m+1}$ crossings and $m2^{m+1}$ rightward pivotal occurrences.

**Opposite patterns.** The contracted graph is a chain of three links. In order from the left terminal they are a rightward bundle of $m$ bonds, the single middle-row bond traversed leftward, and another rightward bundle of $m$ bonds. A crossing needs both bundles nonempty and the middle-row bond open. Each opposite choice therefore gives $k^2$ crossings, $2mk$ rightward pivotal occurrences and $k^2$ leftward ones.

Summing the four cases, the mean given a crossing is

$$
\frac{2m2^{m+1}+4mk-2k^2}{2k2^{m+1}+2k^2}
=\frac{4mk+2m-k^2}{3k^2+2k}
\longrightarrow -\frac13.
$$

In fact the mean is negative for every $m\ge5$. At $m=5$ we have $k>4m+1$ and this persists since $k$ changes to $2k+1$ at the next size. Then $k^2-4mk>k>2m$.

## Reproduction

Run `python3 Checks/Percolation/middle.py` from the repository root. The [script](../../Checks/Percolation/middle.py) constructs actual lattice graphs, tests each open horizontal bond by deletion and checks all counts for $m=2,3,4,5$. The argument for all sizes is written mathematics. This example has no Lean formalization.

Symmetry and independence between halves alone cannot force a nonnegative middle-cut mean. A proof for the unconditioned distribution must use more information, for instance the probabilities of the different boundary partitions under independent percolation.
