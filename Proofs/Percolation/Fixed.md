# A fixed number of crossing comparisons determines the signed mean

**19 · Approximation theorem.** [Lean estimates](Contraction.lean) · [Exact tests](../../Checks/Percolation/quadrature.py) · [Original question](https://lefttosolve.com/p/mo-109537)

The signed mean is recoverable to vanishing additive error from a **fixed finite number** of complementary pairs of arrow counts. The [central window bound](Local.md) retained a growing number. All weights in the new rule are positive, and one prescribed comparison can be included.

The missing step is a lower bound on the imbalance between the crossing probabilities. The approximation theorem itself needs no sign or shape assumption.

## 1. Statement

Fix $a\ge1$. Write $w=\lfloor an\rfloor$, $M=w(n+1)$, and $P$ for the ordinary critical horizontal crossing probability. Keep the vertical bonds independently open with probability $1/2$. Point exactly $r$ uniformly selected horizontal bonds east and the rest west. Let $p_r$ be the resulting crossing probability and set $q_r=p_r/P$.

For $s>0$ let $r(s)$ be the nearest integer to $(M+s\sqrt M)/2$, breaking ties upward. Define

$$
T_n(s)=\frac{\sqrt M}{2s}\big(q_{r(s)}-q_{M-r(s)}\big).
$$

**Theorem.** There are finitely many distinct positive rationals $s_j$ and positive rational weights $\lambda_j$ summing to one such that the original conditional signed pivotal mean satisfies

$$
S_n=\sum_j\lambda_j T_n(s_j)+o(1).
$$

The same numbers work for every fixed $a\ge1$, with the rate allowed to depend on $a$. The list may be required to contain any one specified positive rational, for example $1$. For any prescribed $A>0$, allowing the weights to depend on size gives an error $O_a(n^{-A})$ with a list of fixed standardized locations chosen according to $A$.

**Consequence.** It suffices to show for every fixed aspect ratio that

- $\sqrt M(p_{r(1)}-p_{M-r(1)})$ tends to positive infinity, and
- for each fixed positive rational $s$, the same expression with $s$ in place of $1$ stays bounded below by a finite constant allowed to depend on $s,a$.

Only the finitely many selected $s_j$ need the second estimate. The positive weight at 1 then proves divergence, since $P$ stays bounded away from zero. Section 5 shows that both crossing probabilities at every such pair approach $P$ in absolute difference. The unresolved issue is the size and sign of their small difference on the scale $1/\sqrt M$.

**Verification scope.** The finite inequality and conditional implications are checked in Lean. The arguments giving a suitably short exploration, constructing the locations and proving the asymptotic accuracy are written proofs.

## 2. A finite inequality for a stopped exploration

Write $X_m$ for a binomial count with parameters $m,1/2$, $\pi_m(i)=\Pr(X_m=i)$, and $\langle u,v\rangle_m=\mathbb E[u(X_m)v(X_m)]$. Put $\|u\|_m^2=\langle u,u\rangle_m$ and

$$
Au(i)=(u(i)+u(i+1))/2,\qquad Du(i)=(u(i+1)-u(i))/2.
$$

Suppose a weight $g$ on the $M+1$ ranks is orthogonal to polynomials of degree less than $d$. For $1\le d\le t\le M$,

$$
\|A^{M-t}g\|_t^2\le (t/M)^d\|g\|_M^2. \tag{1}
$$

To see this, realize $g(X_M)$ on $M$ independent fair signs. Its expectation given any fixed pattern on the first $d-1$ signs is zero. Indeed, the probability of this pattern given $X_M=i$ is

$$
\frac{(i)_j(M-i)_{d-1-j}}{(M)_{d-1}},
$$

where $j$ counts the positive signs and the factorials are falling. This is a polynomial of degree at most $d-1$. Equivalently $A^{M-d+1}g(j)=0$ for $0\le j<d$, the Lean predicate `cancels`.

Expand the function in products of distinct signs. These products form an orthonormal basis by independence. Conditioning kills products involving an unread sign. All coefficients at degrees below $d$ vanish by the preceding calculation and symmetry. At degree $k$ the coefficients coincide, so observing $t$ signs preserves the fraction $\binom{t}{k}/\binom{M}{k}\le(t/M)^k$ of the squared norm. This proves (1). The Lean proof `thin` uses induction and $\|u\|_m^2=\|Au\|_{m-1}^2+\|Du\|_{m-1}^2$.

Run an adaptive algorithm for the crossing on fair input. It may read all vertical bits for free. Stop and return zero if another query is needed after $t$ distinct horizontal bits. Pad early exits to $t$ by reading any unused bits. Let $F(i)$ be the stopped output divided by $P$, averaged given $i$ east answers among the $t$ reads. Let $e(i)$ be the conditional mean of the original output minus the stopped output, divided by $P$, given total rank $i$.

Reading actual east or west answers in adaptive order still produces independent fair signs. The next unread location depends only on the past and vertical randomness. Conditional on the transcript, the remaining count is independent binomial. Thus for **every** $g$,

$$
\langle q,g\rangle_M=\langle F,A^{M-t}g\rangle_t+\langle e,g\rangle_M. \tag{2}
$$

The fair-arrow experiment has crossing probability $P$ by [single-edge switching](Arrow.lean). If the probability of stopping with an undecided answer is $\epsilon$, then $\|F\|_t\le1/P$ and $\|e\|_M\le\sqrt\epsilon/P$ by conditional Jensen. Combining (1), (2) and Cauchy–Schwarz gives

$$
|\langle q,g\rangle_M|
 \le P^{-1}\left((t/M)^{d/2}+\sqrt\epsilon\right)\|g\|_M. \tag{3}
$$

See `reads`, `error_bound` and `paired_bound`. This argument uses a count of total queries. For related Fourier bounds using the probability that a particular bit is read, see [Schramm and Steif](https://arxiv.org/abs/math/0504586).

## 3. A short exploration with high probability

For some absolute $\beta>0$ the choice $t=\lceil Mn^{-\beta}\rceil$ suffices in (2) with $\epsilon$ smaller than every inverse power of $n$.

Explore from the entire left boundary. Query an edge only when one endpoint is reached and the other is new. For a horizontal edge, test whether the arrow leads to the new endpoint. Its reverse can never add a vertex once that test has been made. Every query succeeds with conditional probability $1/2$. Consequently the set reached has the ordinary critical percolation law if exploration continues to exhaustion. The number of horizontal queries is at most twice the size of that set. An outward arrow can have either direction, but in (2) the recorded sign is always the **east** indicator.

We use two standard consequences of [Bollobás and Riordan, Corollary 7 and the subsequent square annulus argument](https://arxiv.org/pdf/math/0410359#page=8).

1. $P\ge c_a>0$ for large $n$. Use the largest even height at most $n$ and a fixed integer aspect ratio strictly above $a$. Restrict a crossing to width $w$, then embed that path in the target rectangle.
2. The probability of an open connection from one vertex to distance $L$ in the full plane is at most $CL^{-\alpha}$ for some absolute $\alpha>0$. At each of a logarithmic number of disjoint scales a closed dual circuit has probability bounded below by a positive constant. Such a circuit blocks the arm.

A bound on the expected number of queries alone would be insufficient. For a tail estimate, work in ordinary percolation extended independently to the plane. Let $L=\lfloor\sqrt n\rfloor$ and tile the vertices by squares of side $L$. The strip within distance $2L$ of the left side contributes $O(nL)$ vertices. Outside it every explored vertex must have an open arm to sup-norm distance $L$. Test for these local arms in each tile using only its enlargement by $L$ on each side.

Let $Y_B$ be the number of such arm events in tile $B$, divided by $L^2$. Then $0\le Y_B\le1$ and $\mathbb EY_B\le CL^{-\alpha}$. Split tiles into 25 colors by the two indices modulo 5. Within each color the enlarged tiles are disjoint, so the $Y_B$ are independent. There are $O_a(n)$ tiles in total. Choose $0<\beta<\min(1/2,\alpha/2)$. If more than $t$ horizontal edges are queried, some color has sum at least $c'_a n^{1-\beta}$ for large $n$. For that color,

$$
\mathbb E \exp\left(\sum_B Y_B\right)
 \le \exp\left((e-1)\sum_B\mathbb EY_B\right)
 \le \exp\big(O_a(n^{1-\alpha/2})\big).
$$

Exponential Markov and the union bound give $\epsilon\le25\exp(-c''_a n^{1-\beta})$ for large $n$. No exact arm exponent is needed.

## 4. Positive rules with finitely many nodes

Set $Z=2X_M-M$ and $U=Z^2/M$. Then $\mathbb EU=1$. Fix an integer $J\ge1$. We will match $J$ moments of the probability law obtained by weighting $U$ by itself. For any fixed $k$,

$$
\mathbb E[U^{k+1}]=(2k+1)!!+O_k(1/M).
$$

Indeed only terms with even index multiplicities survive in the expansion of the sign sum. Distinct pairs give the leading term and all other terms use at most $k$ indices. These limiting moments belong to the law of $G^2$ reweighted by $G^2$, for a standard normal $G$.

**Choice of locations.** The limiting probability law has positive density on $(0,\infty)$. Its monic orthogonal polynomial of degree $J$ exists since its moment matrix is positive definite. It has $J$ distinct roots inside $(0,\infty)$. Otherwise multiplying by the product of its sign-changing factors there would give a nonzero polynomial of constant sign whose integral must vanish by orthogonality. Interpolation on the roots integrates every polynomial of degree at most $2J-1$ exactly, by division by the orthogonal polynomial. The weights are positive by applying this to squares of the Lagrange basis polynomials.

Keep only moment equations of degrees $0$ through $J-1$. Their Vandermonde matrix is invertible, so we may perturb the nodes to distinct squares $s_j^2$ of positive rationals while keeping strictly positive weights. We may also add one prescribed distinct rational location $s_*$ with small fixed positive rational weight, then adjust the other $J$ weights. Choose the perturbed nodes away from $s_*$. The limiting weights are rational since the equations have rational coefficients.

For the actual finite grid use $r_j=r(s_j)$, $z_j=2r_j-M$ and $x_j=z_j^2/M$. These nodes are distinct and positive for all sufficiently large $M$, with $x_j=s_j^2+O(M^{-1/2})$. Solve

$$
\sum_j \lambda_{j,M} x_j^k=\mathbb E[U^{k+1}],\qquad 0\le k<J.
$$

Keep the extra weight fixed if included. The inverse matrix is smooth near the limiting nodes, so $\lambda_{j,M}=\lambda_j+O(M^{-1/2})$ and all weights stay positive.

**Error.** Define $b_j=M\lambda_{j,M}/(2z_j)$, $a_r(i)=\mathbf1_{\{i=r\}}/\pi_M(r)$, and

$$
g(i)=2i-M-\sum_j b_j(a_{r_j}(i)-a_{M-r_j}(i)).
$$

This weight is antisymmetric, so its even moments in $2i-M$ vanish. For odd powers $2k+1$ up to $2J-1$, the moment equations give $2\sum_j b_j z_j^{2k+1}=\mathbb E[Z^{2k+2}]$. Thus $d=2J+1$ works in (1). By Stirling's formula each selected rank has mass of order $M^{-1/2}$, with constants depending on the fixed locations. Therefore $\|g\|_M^2=2\sum_j b_j^2/\pi_M(r_j)-M=O(M^{3/2})$.

The [signed identity](Local.md) gives $\langle q,2i-M\rangle_M=S_n$. Consequently (3) yields

$$
\left|S_n-\sum_j b_j(q_{r_j}-q_{M-r_j})\right|
=O_{a,J}\big(n^{3/2-\beta(2J+1)/2}\big).
$$

For any desired $A>0$ choose $J$ with $\beta(2J+1)>3+2A$. The locations and their number are independent of $a,n$. The estimate proves existence, without a claim that the resulting theoretical count is practical. For this choice of $J$ the two squared error contributions in the Lean predicate `valid` tend to zero. The stopped experiment supplies its `reads` witness.

## 5. Removing the size dependence of the weights

For fixed $s>0$ and $r=r(s)$, take $v=a_r-1$. This weight has mean zero. Let $m=\lfloor M/2\rfloor$. The function $A^{M-m}a_r$ at $i$ is the probability that a fair binomial count of size $M-m$ equals $r-i$, divided by $\pi_M(r)$. Its numerator is uniformly $O(M^{-1/2})$, and its denominator is bounded below by $c_s M^{-1/2}$ by Stirling. Thus $\|A^{M-m}v\|_m=O_s(1)$ and the mean remains zero. Applying (1) from $m$ to $t$ with $d=1$ gives $\|A^{M-t}v\|_t=O_s(n^{-\beta/2})$. In (2) the residual contribution is at most $\sqrt\epsilon\,\|v\|_M/P$, negligible since $\|v\|_M=O_s(M^{1/4})$.

It follows that $q_r-1=\langle q,v\rangle_M=O_{a,s}(n^{-\beta/2})$, and the same holds at $M-r$. Now

$$
b_j=\frac{\sqrt M}{2s_j}\lambda_j+O(1).
$$

Each bounded coefficient correction multiplies a difference tending to zero. This proves Section 1. In particular the weighted comparisons can be taken at fixed standardized positions with fixed weights.

## 6. Exact checks and scope

[Contraction.lean](Contraction.lean) proves the contraction, point evaluation by a normalized atom, the finite bound for the actual crossing ratio, and the implication from a valid family and growth. `one_large` allows one weighted pair to diverge while the others have bounded losses. [Audit.lean](../../Audit.lean) restates that implication. Existence of the family uses the written arguments above. No sign inequality for those finitely many pairs has been assumed in deriving the approximation.

The [check script](../../Checks/Percolation/quadrature.py) tries the small choices $s=1,\ldots,J$ for $J=1,2,3$ with the exact finite-grid moment correction. These choices illustrate the method. The proof of asymptotic accuracy does **not** establish that three pairs suffice.

| Grid | Exact mean | One pair | Two pairs | Three pairs |
| --- | ---: | ---: | ---: | ---: |
| 3 × 3 | 1.522482 | 1.713027 | 1.487710 | 1.521404 |
| 4 × 4 | 1.849622 | 2.128567 | 1.820340 | 1.848641 |
| 5 × 5 | 2.139377 | 2.348740 | 2.114200 | 2.139230 |
| 6 × 6 | 2.402316 | 2.654324 | 2.382078 | 2.402173 |
| 7 × 7 | 2.644950 | 2.849824 | 2.627120 | 2.645028 |
| 14 × 7 | 6.072394 | 6.280501 | 6.070006 | 6.072330 |

Entries are rounded. Run `python3 Checks/Percolation/quadrature.py --full` for all 45 rectangles with $1\le h\le7$, $1\le w\le2h$ and $M\ge10$. The script uses exact rational arithmetic. It checks moment matching, positivity of the weights, the cancellation and energy formulas, contraction after every admissible number of hidden signs, and the exact mean against a second transfer algorithm on undirected configurations. The shorter default run stops at height 5.
