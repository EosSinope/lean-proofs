# Positive directional bias on cuts

[Question](https://lefttosolve.com/p/mo-109537) · [Lean inequalities](Bias.lean) · [Integer certificate](../../Checks/Percolation/bias.py) · [Direct checks](../../Checks/Percolation/bias_audit.py)

Use the original independent fair bonds. Write $w$ for the width in steps, $m=h+1$ for the number of rows of vertices and $A$ for a horizontal crossing. Cut $i$ consists of the $m$ horizontal bonds going from $x=i-1$ to $x=i$. Let $E_i,W_i$ be the numbers of its open pivotal bonds used eastward and westward. Both are zero off $A$. Put $J_i=E_i-W_i$.

Two results give lower bounds for the signed mean itself. They leave open its growth at fixed aspect ratio.

## 24. A boundary inequality in all sizes

For $w\ge2$,

$$
\mathbb E E_2 \ \ge\ 3\mathbb E W_2,\qquad
\mathbb E J_2 \ \ge\ \mathbb E J_1.
$$

Consequently $\mathbb E J_2$ is at least half the expected **unsigned** number of pivotals on that cut. The same holds at the opposite end. The bounds survive conditioning on $A$ and even fixing all bonds outside cuts 1 and 2, provided the conditioning is possible. In the independent rectangle both signed means are strictly positive. In fact $\mathbb E[J_1\mid A]\ge m/(2^m-1)$. Fix everything except cut 1. If $k>0$ slots can reach the sink, the ratio of the first-cut pivotal mean to crossing probability is $k/(2^k-1)$ by counting singleton subsets. This decreases with $k\le m$. If $k=0$ both unconditioned quantities vanish.

**Proof.** Wire the two terminal sides separately. Count oriented contacts in noncrossing samples. A contact is a bond with one endpoint in each terminal cluster, oriented from source to sink. Opening it gives exactly one pivotal occurrence with the same orientation. Closing an open pivotal inverts the map. This works with other bonds fixed since the edge being toggled is fair. See [the finite identity](Contacts.lean).

Expose all bonds to the right of cut 2 and the vertical connections in column 1. Mark the vertices in column 2 already connected to the sink on the exposed right side. Expose also those cut-2 bonds whose right endpoint is **unmarked**. Leave cut 1 and all the bonds to marked vertices fresh.

Take a component of the exposed graph meeting column 1. Let it have $t+d$ vertices there, of which $t$ face marked vertices. It has $t+d$ fresh source bonds and $t$ fresh sink bonds. Neither terminal belongs to it. Each such bond has only this one component as its nonterminal endpoint. For noncrossing samples the other components merely supply a common factor, the number of their choices that avoid a crossing.

| Contact count from this component | Count before the common factor |
| --- | ---: |
| Cut 1, east | $A_0=(t+d)(2^t-1)$ |
| Cut 2, east to marked vertices | $E_0=t(2^{t+d}-1)$ |
| Cut 2, west | at most $W_0=d(2^t-1)$ |

For the first line the component must join the sink alone. For the second it must join the source alone. A west contact requires the component to join the sink alone and can use only one of the $d$ unmarked slots. Other components determine which of these slots actually give west contacts. East contacts at unmarked slots can be discarded for a lower bound.

Now $E_0\ge A_0+W_0$ and $E_0\ge3W_0$. For $t=0$ all three quantities vanish. Otherwise $t2^t\ge2(2^t-1)$, so

$$
E_0\ge(t+2(2^d-1))(2^t-1).
$$

Use $2^d-1\ge d$ and $1+2(2^d-1)\ge3d$. This is `CutBias.boundary`. Multiply by the common factors and sum. Reflection in the vertical midline, with the two terminals exchanged, proves the opposite-end statement.

**Rows.** The same estimates hold for the sums along the second row compared to the first, and along the penultimate row compared to the last, when $m\ge2$. Here we use the unconditioned rectangle and then divide by $\Pr(A)$ if desired. In the [transposed dual](Dual.md), a horizontal bond at cut $i$, row $j$ corresponds to cut $j$, row $i$ with one-based indices. The signed unconditioned means match bond by bond. Indeed each equals the expectation of the fair arrow sign times the directed crossing indicator, by averaging the other arrows back to fair ordinary bonds. Duality complements the crossing indicator and negates the sign, whose mean is zero. Unsigned pivotal means also match, by ordinary bond duality with the chosen bond switched, or by comparing open and closed choices with all other bonds averaged. Thus both east and west means match separately.

The component count uses a fresh source bond at **every** slot. Treating a longer random prefix as if it supplied those same bonds would give an unjustified extension into the interior.

## 25. Every cut of a strip of up to ten rows

For $2\le m\le10$ and **every** $w\ge1$,

$$
\mathbb E[J_i\mid A]\ \ge\ \frac{m}{2^m-1}\qquad(1\le i\le w).
$$

The constant is sharp across widths, by taking $w=1$. If $w\ge m-1$, each cut has mean at least $1/m$. In particular the original signed mean is at least $w/m$ in this range. Vertical contributions cancel by reflection. For $m=1$ the horizontal score on a crossing is $w$. By the row duality in result 24, the total mean is also strictly positive whenever $1\le w\le 10$, at any height. In that case the transposed argument controls row sums.

There is a stronger conditional result. Freeze everything strictly to the left of the chosen cut, including that side's vertical connections. Contract the resulting partition $u$ on its $m$ slots, with the source as an extra anchor. Require that some slot is connected to the source. Keep $r\ge1$ horizontal steps random, **including** the chosen cut, up to the sink. Write $R_r(u)$ for the conditional signed mean on the chosen cut given a crossing from this wiring. Let $o$ be the fully source-wired state. The certificate gives

$$
R_r(u)>R_r(o)\quad(u\ne o),\qquad
R_r(o)\ge\frac{m}{2^m-1},\qquad
R_r(o)\ge1/m\quad(r\ge\lfloor m/2\rfloor).
$$

Reflection permits either choice of the frozen side. To obtain the $1/m$ bound choose the longer random side, whose length including the cut is at least $\lceil w/2\rceil$. Average the inequalities with the weights conditional on crossing. Freezing both sides at once can reverse the sign, as in [result 15](Conditioning.md).

### Finite calculation

Grow the random side from its terminal for $s=r-1$ complete layers. A layer consists of $m$ horizontal bonds followed by the $m-1$ vertical bonds on the new column. Let $K$ count the choices leading from one live partition to another. Omit transitions that lose the terminal. With $q_s$ the row vector starting at $q_0=\delta_o$ and updated by $q_{s+1}=q_s K$, write $\nu_s=q_s/\sum q_s$. For fixed $u$, let $P_u(v),G_u(v)$ be the crossing probability and unconditioned signed pivotal mean given the opposite partition $v$, averaging the $m$ cut bonds. Then

$$
R_r(u)=\frac{\nu_s G_u}{\nu_s P_u}.
$$

Dead states can give neither crossings nor open pivotal occurrences. The denominators are positive for every live $u$ at finite $r$ by opening all bonds. $P_u$ has oscillation at most 1. A simple crossing alternates east and west traversals of this cut, starting and ending east. Hence $J_i$ ranges from at least $-\lfloor m/2\rfloor$ to at most $\lceil m/2\rceil$, including zero on failure. In particular $G_u$ has oscillation at most $m$.

The program enumerates noncrossing partitions in order anchor, then the $m$ slots. Planarity of the frozen half ensures that this list suffices. For each $r$ the vectors of ordinary and signed counts are calculated **backwards** for all initial states. A horizontal replacement either carries its old label across an open bond or gives the new slot a fresh label. An open vertical bond merges labels. For the signed test only, distinguish one closed edge of the first layer and keep the labels of its ordered endpoints. Kill the marked term if the labels coalesce or an unanchored mark disappears. Keep a vanished anchor if a mark carries it. At the final wired end, a contribution requires a missing anchor in the slots and one anchored mark. Sorting the marks introduces the orientation sign. This computes the contact sum from result 24. A redundant terminal vertical layer multiplies both counts by $2^{m-1}$.

Thus the vectors called $f,g$ on ordinary states, divided by $L=2^{2m-1}\sum q_s$, are exactly $p_u=\nu_s P_u$ and $g_u=\nu_s G_u$ respectively. All inequalities are tested before any rounding.

### Why checking finitely many lengths suffices

Let $\rho=2^{-m}$. For a live state, opening one specified horizontal terminal link and all new vertical bonds resets the state to $o$. Conditioning the next step on survival through any remaining horizon preserves a probability of at least $\rho$ for this reset. Indeed $o$ maximizes subsequent survival by inclusion, and the total mass of a step is at most $2^{2m-1}$. These survival-conditioned transitions are stochastic kernels, possibly different at every step. Subtracting their common mass at $o$ bounds the new oscillation of any test by $1-\rho$ times the old oscillation.

Once $q_s$ is strictly positive put

$$
1+\epsilon=\frac{\max_i q_{s+1}(i)/q_s(i)}{\min_i q_{s+1}(i)/q_s(i)},\qquad
\delta=\epsilon/\rho.
$$

The minimum ratio is positive since the unchanged partition can be retained. Reweight both vectors by survival for another $j$ steps and normalize separately. The second probability vector dominates the first times $1/(1+\epsilon)\ge1-\epsilon$. Applying the same $j$ conditioned transitions to these two initial laws proves

$$
|\nu_{s+j+1} F-\nu_{s+j} F|
 \le\epsilon(1-\rho)^j\operatorname{osc}(F).
$$

Telescoping gives $|\nu_{s+j} F-\nu_s F|\le\delta\operatorname{osc}(F)$ for every $j\ge0$. This is the finite-to-infinite step in `CutBias.tail`.

Consequently a determinant $g_u p_o-g_o p_u$ changes by at most $4m\delta$ by splitting each difference of products into two terms (`CutBias.determinant`). The slack needed for $mg_o-p_o$ is $(m^2+1)\delta$, and for $(2^m-1)g_o-mp_o$ it is $2^m m\delta$. At the final checked length all three margins strictly exceed these costs.

| Rows | Live partitions | Last $r$ checked |
| ---: | ---: | ---: |
| 2 | 3 | 5 |
| 3 | 9 | 8 |
| 4 | 28 | 10 |
| 5 | 90 | 14 |
| 6 | 297 | 17 |
| 7 | 1,001 | 21 |
| 8 | 3,432 | 25 |
| 9 | 11,934 | 30 |
| 10 | 41,990 | 35 |

### A larger-scale reset for arbitrary height

Here is a separate way to control the dependence on distant wiring. This part is unnecessary for the integer certificate. For $h\ge1$, the survival-conditioned transition through **$2h$ columns** has a common subprobability measure of mass bounded below by an absolute positive constant, uniformly over starting partitions and the remaining survival horizon $j$. Thus two arbitrary initial live laws, conditioned to survive $s$ steps, give terminal expectations differing by at most

$$
(1-c)^{\lfloor s/(2h)\rfloor}\operatorname{osc}(F)
$$

for some absolute $c>0$. This controls changes of the distant initial law. It does not determine the sign of a local expectation.

**Proof.** Use probability units for $K$. Write $s_b(u)$ for the chance of surviving $b$ steps from $u$. In the square $[h,2h]\times[0,h]$ expose the rightmost open top-to-bottom simple crossing $\gamma$ if it exists. For a fixed path the event of being rightmost is determined by the path and the bonds on its right. Indeed a competitor extending to the right gives a detour on that side between visits to the path or the horizontal sides, and such a detour can be spliced in. Equivalently one can explore from the right boundary. The bonds strictly to its left remain independent fair bonds.

For every fixed exposed right side with such a path, the chance of meeting it from $u$ on the left is at least $s_{2h}(u)$. A connection to column $2h$ in an unrestricted fresh sample must hit this deterministic separator, and hitting it uses only the left side up to the first hit. Once it is hit, the output wiring is determined by $\gamma$ and the right side alone, since $\gamma$ is a single component connected to the anchor. Excursions on its left cannot create any additional identifications on the right.

Let $\mu$ be the subprobability law of that output when a separator exists and is wired to the anchor. The preceding argument gives $K^{2h}(u,v)\ge s_{2h}(u)\mu(v)$ for live $v$, and $s_{2h+j}(u)\le s_{2h}(u)s_j(o)$. The conditioned transition therefore dominates the same measure $\mu(v)s_j(v)/s_j(o)$ for all $u$.

Its mass is uniformly positive. A top-to-bottom crossing of the square and a horizontal crossing of $[h,2h+j]\times[0,h]$ suffice for the wired separator to survive. By Harris association this costs at least the product of their probabilities. The first is uniformly positive. For $j\le h$ the second is uniformly positive as well. For $j\ge h$ glue a crossing of the first $2h$ steps of the latter rectangle to a crossing of its last $j$ steps by a vertical crossing of their $h$-step overlap. Harris association and the [RSW box-crossing bounds](https://arxiv.org/abs/2011.04618) give a lower bound $c' s_j(o)$. This proves the claimed common mass. Apply the oscillation comparison block by block. The initial laws are reweighted for survival, which still leaves two probability laws.

### Scope and reproduction

Run `python3 bias.py 10` and `python3 bias_audit.py` in [Checks/Percolation](../../Checks/Percolation). The audit deletes open bonds directly in 1,765,492 configurations with specified initial partitions. It also checks 94 cuts against a separate sum over all marked layers and tests the boundary inequalities on 145,380 configurations across 612 pairs of wirings, including nonplanar ones.

Lean checks the component arithmetic, oscillation and telescoping estimate, and determinant comparison. The graph decompositions are written proofs. The finite enumeration uses Python integers and rational numbers outside Lean. No step extrapolates the ten-row calculation to unbounded height. Even a general bound of $1/m$ per cut would only give a constant lower bound when $w$ is proportional to $m$. The original divergence still requires control of the interior on a larger scale.
