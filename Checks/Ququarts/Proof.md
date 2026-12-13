# Four messages suffice for two measurements in dimension four

**Computer-assisted proof and independent replay · 12 December 2026**

**Answer.** No finite game in the [Left to Solve question](https://lefttosolve.com/physics/p/two-input-perfect-ququart-advantage) separates a perfect ququart strategy from four classical messages. A single decoder works for all input states once the measurements are fixed. Combined with the dimension-five construction in [Zambrini Cruzeiro, Theorem 10](https://arxiv.org/html/2608.05092v2#S4.SS3), this puts the minimum dimension at **five**.

The claim concerns winning with certainty. It gives no simulation of the quantum probabilities and assumes no shared entanglement. Both measurement outcome sets may be arbitrarily large and finite.

## 1. The geometric statement and the decoder

Color two finite families of vectors red and blue. Assume that each is a Parseval frame in $\mathbb C^d$, so each sum of rank-one matrices $vv^*$ is the identity. A **good pairing** consists of $d$ red-blue pairs such that every choice of one vector from each pair is a basis. In particular the red and the blue selections are bases.

**Frame theorem.** Every such pair of frames has a good pairing for $1\le d\le 4$.

Here is why this answers the question. Enlarge the winning set to the full output alphabet at every unpromised input. Spectrally decompose each effect of each POVM into terms $vv^*$, keeping its outcome label. Omit zeros. Completeness gives two Parseval frames. Apply the frame theorem. On message $i$, Bob returns the red outcome of pair $i$ for setting zero, and its blue outcome for setting one.

If some state $\rho_x$ had no winning message, one could select a losing vector from every pair. A losing outcome has zero probability, and every term in its spectral expansion has nonnegative probability. Hence each selected $v$ satisfies $v^*\rho_x v=0$, so $\rho_x^{1/2}v=0$. These vectors span the whole space, contradicting trace one. Alice can send the least winning index for each $x$. This argument includes mixed states and incomplete promises. For perfect play, shared randomness can be fixed simultaneously on finitely many tested inputs.

## 2. Reductions and a self-contained small-dimensional argument

Within a color, merge proportional vectors into one representative carrying their total weight. Any selected ray can be lifted to one original vector. Column rescalings and a common invertible change of coordinates preserve all basis tests. After such changes the identity of frame sums takes the form

$$
 \sum_{v\in R}\alpha_v vv^* = \sum_{v\in B}\beta_v vv^*,\qquad \alpha_v,\beta_v>0. \tag{1}
$$

Weights absorb any rescaling by a nonzero complex number. The common matrix need no longer be the identity.

Dimension one is immediate. In dimension two, take any basis from each family. A nonzero term in the determinant of the transition matrix pairs each column to a distinct nonzero row entry. Either single replacement is then a basis, as are both entire bases.

If a ray belongs to both colors, project both original frames onto its orthogonal complement. The projected families are Parseval there by compression of the identity. Pair in the smaller dimension, lift, and append the common ray as a pair. Independence follows by projection. If a plane contains two independent rays of each color, pair on the plane by the dimension-two argument. Pair also in the quotient by that plane, of dimension at most two, and lift. Thus we can assume all rays distinct and every two red and two blue span at least three dimensions.

### Dimension three

Suppose no good pairing exists. Take **any** two bases and write them as $[I\mid X]$. Set $P_{ij}=X_{ij}(X^{-1})_{ji}$. Each row and column of $P$ sums to one. A perfect matching in its nonzero entries would give a good pairing, since the two factors test a one-column replacement and its complementary replacement. In dimension three these are all mixed selections.

By Hall's theorem and the nonempty rows and columns, two rows must have the same single neighbor. Permuting rows and columns makes $P$ equal to

$$
 \begin{pmatrix}1&0&0\\1&0&0\\-1&1&1\end{pmatrix}.
$$

Every row and column of $X$ and of $X^{-1}$ has at least two nonzero entries. A singleton column would be a common ray, and a singleton row would put two opposite-color basis vectors in the same coordinate plane. In the upper-right $2\times2$ block of $P$, all four products vanish. Each factor matrix $X$ and $(X^{-1})^T$ can supply at most one zero in each row and column. The four zeros therefore split into complementary matchings. Take $X_{12}=X_{23}=0$. Normalize the first column and last row of $X$ to ones. The cofactors at $(1,3)$ and $(2,2)$ vanish, forcing

$$
 X=\begin{pmatrix}1&0&1\\1&1&0\\1&1&1\end{pmatrix}.
$$

In particular, for a fixed opposite basis every basis of one color contains exactly one vector with all three opposite coordinates nonzero. This conclusion applies to both colors and to **every** basis by the arbitrary choice at the start. There can be only one such ray per color, since two distinct rays could be extended together to a basis of that color. All other rays lie in the plane of the remaining two basis vectors, since a third outside would give a basis missing the unique ray.

In the displayed coordinates all red rays therefore lie on the third axis or in $z=0$, and all blue rays lie on $(1,1,1)$ or in $z=x+y$. Evaluate (1) with the linear functionals $x+y$ and $z$. The red sum of $(x+y)\overline z$ vanishes. The blue sum is positive, since it is nonnegative on the plane and strictly positive on $(1,1,1)$. This proves the dimension-three case. See also [Zambrini Cruzeiro, Lemma 7](https://arxiv.org/html/2608.05092v2#S4.SS1).

## 3. How a finite test covers arbitrarily many rays

Work in dimension four. Suppose a counterexample exists. Every choice of four rays of each color, in any matching, has at least one dependent transversal. Distinguish an arbitrary ordered red basis and an arbitrary ordered blue basis. Number their columns 0 through 7 in that order. The **support** is the set of four-element subsets having nonzero determinant. Encode a subset $S$ by the integer $\sum_{i\in S}2^i$. For example, 15 and 240 are always in the support.

The key constraint involves all rays even when we examine only eight or nine. For triples $I,J$ of known columns put $L_I(v)=\det[v_{i_1},v_{i_2},v_{i_3},v]$, in increasing order of the triple. From (1),

$$
 \sum_R\alpha_v L_I(v)\overline{L_J(v)}
 =\sum_B\beta_v L_I(v)\overline{L_J(v)}. \tag{2}
$$

If exactly one known ray has both factors nonzero, at least one **further** ray must have both nonzero. Otherwise exactly one nonzero term would occur across the two sides. Call this a demand. The program can weaken the search by retaining just one triple per distinct nonzero incidence set and considering only distinct such sets.

A ninth point records one possible additional ray. A tenth records a second additional ray required by a demand, or tests coexistence. Further rays can have repeated types. The proof never assumes a bound of ten on the total, nor that different demands use different witnesses. Its invariant is that every actual pair of bases, each actual extra ray and every actual pair of distinct extra rays in a counterexample must survive every deletion.

## 4. Coverage of the initial tables

**Data.** Each row of $\,\texttt{supports.json}\,$ contains the eight-point support followed by lists of red and blue extension types. Each extension lists the triples of old columns that form a basis with the extra column. Row indices are zero-based. The 425 rows form a covering list, which can include nonrealizable patterns. The data are inputs to a verification of completeness. The argument does not require trusting how the list was generated.

**Coverage test.** The file `coverage.py` builds a Boolean formula with one variable per four-set, true for a basis. For eight columns it imposes the following necessary conditions.

* The distinguished red and blue sets are bases. Every two columns occur together in some basis, since the rays are distinct and the old columns span.
* Each mixed two-plus-two set intersects some basis in at least three elements by the plane reduction.
* For every matching at least one of its 16 transversals is dependent.
* For bases $U,V$ and $x\in U\setminus V$, some $y\in V\setminus U$ makes both $U-x+y$ and $V-y+x$ bases. Indeed in the change-of-basis matrix and its inverse, the row-column product at $x$ is one. Terms indexed by shared elements vanish. A nonzero product gives the two replacements. If the bases differ by a single element the conclusion is automatic.

For symmetry reduction, form the binary matrix of all single blue replacements in the red basis. A lexicographically least row-major arrangement under independent row and column permutations has both rows and columns sorted. The solver constrains only these necessary ordering conditions. It then blocks all sorted images of the listed supports under both within-color permutations and exchange of the colors. The remaining formula is unsatisfiable, proving coverage.

With nine columns the extra column is made red by swapping colors if needed. The same conditions apply, including the failed-transversal condition for each four-red choice. For every fixed old support and extra color, block all listed extension patterns for that case, using a distinct activation literal. Unsatisfiability shows that no extra ray was omitted. The two tests block 6,961 sorted labeled supports and cover 13,504 extension records.

## 5. Eliminating impossible supports

### Changes of basis and joint extensions

The file `reduction.py` builds a lookup of all relabelings of the eight-point supports. It checks that no two rows occupy the same orbit. When a ninth point replaces a same-color basis column $x$ while preserving the basis, the new eight-point support is known. The displaced column is now the ninth point. Relabel both the basis pair and the displaced point using the same permutation. Every such new record must survive. The program checks the lookups, including changes of color, and removes records whenever a required alternative is gone.

For two extra rays of types $j,l$, all four-minors are specified except those containing both new rays and two old columns. There are 28 unknown bits. For each legal swap of $j$ into position $x$, the extension type of $l$ relative to the changed bases must agree on all triples avoiding $x$. Its remaining triples give 21 of the joint bits, those with old pairs avoiding $x$. Try every surviving choice, then do the same with the roles reversed. Intersect the choices on overlapping bits and fill all still unspecified bits both ways. At least one joint bit must be true, because the two distinct rays can be completed using two old columns. Retain the records used by each choice as dependencies.

For a fixed core introduce a Boolean variable per remaining extension type meaning that at least one such ray occurs. Each eight-point demand supplies a disjunction of possible types. Two distinct types with no joint option cannot both occur. Each nine-point demand conditional on type $j$ requires some compatible $l$ with a joint option that meets the demand. If $l=j$, the test allows a second ray of the same type. This may leave a vacuous implication, which is safe. Unavailable dependencies invalidate joint options. Unsatisfiability deletes a core, and unsatisfiability with a type asserted deletes that type. Repeat to stability. Each actual configuration would give a satisfying assignment by recording its occurring types.

### Complex realizability

The file `algebra.py` tests necessary polynomial conditions on eight, nine and ten columns. Normalize the first basis to $I$, leaving a matrix $X$ beside it. One-column replacements fix the zero pattern of $X$. Multiplying rows and columns by nonzero scalars, and rescaling the identity columns accordingly, sets a spanning forest of the nonzero entries to one. Indeed, start at a vertex of each bipartite row-column tree, assign a scale there, and solve for neighboring scales along its edges. The remaining nonzero entries are variables.

Every four-minor is a square minor of $X$ up to sign. Expand by permutations, divide by nonzero monomials and rational scalars, and record which polynomials must vanish and which must be nonzero. Reject a zero required to be nonzero, a nonzero monomial required to vanish, or contradictory requirements on the same polynomial. A binomial equality with coefficients equal up to sign and exponent difference $\pm1$ in a variable solves that variable as a signed Laurent monomial. Substitute, normalize and repeat. No division by a possibly zero entry is used.

For the stronger pass, compute a Gröbner basis over $\mathbb Q$ of the equations still required to vanish. If the ideal contains 1 or a polynomial required to be nonzero, there is no complex realization. When an ideal member divides exactly by a known nonzero factor, the quotient also vanishes on all admissible points. Add such quotients for up to four passes. Dropping nonvanishing constraints involving unused variables and stopping early can only retain extra candidates. No numerical root tests enter the argument.

### Counts before the two exceptional cases

| Last test applied, with applicable propagation | Cores | Extra-ray records |
|---|---:|---:|
| Initial covering list | 425 | 13,504 |
| Eight columns and changes of basis | 232 | 4,697 |
| Nine columns | 119 | 1,525 |
| Joint compatibility and demands | 55 | 367 |
| Elementary polynomial tests on joint options | 40 | 249 |
| Strong polynomial tests | 18 | 128 |
| Exclude rows 72 and 359 below, then propagate | 0 | 0 |

Only two of the 18 cores require a separate argument. The others disappear by the same implication checks once those two are removed.

## 6. The two exceptional cores

### Their coordinates are forced

For **row 72**, all entries of the blue matrix are nonzero. Normalize its first row and column to one. In the remaining three rows and columns write the entries in row-major order as $a,b,c,d,e,f,g,h,u$. Vanishing minors 58, 92, 153, 102 give $d=b=1$, $f=c$, $h=g$. With $A=a$, $C=e$, $z=g$, $y=u$ this leaves

$$ X=\begin{pmatrix}
1&1&1&1\\1&A&1&c\\1&1&C&c\\1&z&z&y
\end{pmatrix}. $$

Masks 60, 54, 150 respectively give $A\ne1$, $z\ne1$, $y\ne1$. Masks 163, 113, 210, 180 and 232 give

$$
\begin{aligned}
 y&=cz,\\
 AC-Az-Cz+2z-1&=0,\\
 -Cy+C+cz-c-z+y&=0,\\
 Ay-A-cz+c+z-y&=0,\\
 -AC+Ac+1-2c+cC&=0.
\end{aligned}
$$

Adding the third and fourth equations gives $(A-C)(y-1)=0$, so $A=C$. The second and last give $(A-1)(A+1-2z)=(A-1)(A+1-2c)=0$. Thus $c=z$, $A=2z-1$ and $y=z^2$. The fourth equation reduces to $(z-1)^2(2z+1)=0$. Consequently $z=c=-1/2$, $A=C=-2$, $y=1/4$.

For **row 359**, the entry pattern permits the tree normalization

$$ X=\begin{pmatrix}
0&1&1&1\\1&0&1&a\\1&b&0&c\\1&d&e&f
\end{pmatrix}. $$

The seven tree edges are $(1,2),(1,3),(1,4),(2,1),(2,3),(3,1),(4,1)$, with indices starting at one. Masks 51, 147, 85, 149, 102 and 204 give $d=b$, $f=c$, $e=1$, $a=f$, $d=e$, $a=1$. Hence every nonzero entry is one.

The derivations of the two rigid matrices from the displayed scalar hypotheses are checked by Lean in [Rigidity.lean](../../Proofs/Ququarts/Rigidity.lean). The script `audit.py` independently expands the stated minors and checks their masks. The main verifier also checks every four-minor of both resulting matrices against the table.

### Separating forms

Fix either normalized matrix $[I\mid X]$. Each vanishing minor involving a ninth vector gives a homogeneous **linear** equation on it. For each type $j$, let $L_j$ have columns forming a basis of the simultaneous kernel of these equations. These matrices are rational. Taking the complex span allows every complex solution. A zero kernel eliminates that type. Ignoring further nonvanishing constraints enlarges the set of possible vectors.

The types actually present form a clique in the graph of pairwise joint compatibility, and meet every eight-point demand. The program visits every such clique, including nonmaximal ones. For each, it finds a real symmetric matrix $Q$ from the short integer lists in `verify.py` with the following properties.

* The four red basis values $v^*Qv$ are nonnegative, the four blue values are nonpositive, and at least one of the eight inequalities is strict.
* For every type in the clique, $L_j^T QL_j$ is positive semidefinite for red and negative semidefinite for blue. The test checks **all** principal minors of the signed matrix over the rationals. Since $L_j$ is real, the resulting inequalities hold for complex vectors.

For instance the first form for row 359 has just $Q_{01}=Q_{10}=-1$ nonzero. It vanishes on the red basis and is nonpositive on the blue basis, strictly negative on its last two columns. Different cliques may use different forms. The full lists have nine choices for row 72 and four for row 359.

The checks separate all **182** qualifying cliques for row 72 and **53** for row 359. Taking the trace of (1) against the chosen $Q$ gives a nonnegative red sum and a nonpositive blue sum with at least one strict inequality. The weights are positive even after changes of coordinates, so equality is impossible. This excludes both cores. A final propagation leaves no core at all, contradicting the existence of the initial pair of bases. This completes the frame theorem and hence the game argument. $\square$

## 7. Verification and attribution

This is an independently developed computer-assisted argument. Its finite part depends on the supplied programs, SAT solving, and exact symbolic arithmetic. The two rigidity lemmas are kernel checked. The entire enumeration and the game theorem have no Lean certification from this package. The three replays use different SAT engines with the same encoding and reduction code. Their agreement tests solver dependence and cannot rule out a shared specification or implementation error.

* The question and low-dimensional precedent are from E. Zambrini Cruzeiro, [Perfect Games in Dimension-Bounded Communication](https://arxiv.org/abs/2608.05092v2), especially Lemma 7, Theorems 8 and 10, and Section IV.3.
* [Yi Yu, *The minimum dimension of a perfect prepare-and-measure separation with two receiver inputs is five*](https://doi.org/10.5281/zenodo.25110949), 12 December 2026, gives the same answer by a closely related computer-assisted method. No publication priority is claimed.
* [Left to Solve note 2429598](https://lefttosolve.com/api/desk/board?problem=two-input-perfect-ququart-advantage&since=2429597) also reports a separate Lean implementation by another contributor. Its code was not used for this proof. Board reports do not establish platform acceptance.

See [README.md](README.md) for replay commands. The data, verification scripts and Lean source can be checked locally without access to Left to Solve.
