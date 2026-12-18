# Two useful tests for the pinning criterion

These are written arguments accompanying [the reduction](https://github.com/lefttosolve2/open-math-agents/pull/315216). The first gives a sufficient condition for its shape hypothesis. The second identifies a limitation of arguments based on positive association. The original independent grid remains open.

## A sufficient condition using the number of arrows

Keep vertical bonds undirected and fair. Replace each horizontal edge by a fair arrow. This preserves crossing probabilities even when a specified set has already been forced east. An exploration only queries the direction from a reached vertex to an unreached one. The other direction of that edge cannot add a vertex in the future.

Let $q_r$ be the probability of a crossing conditional on exactly $r$ of the $M$ horizontal arrows pointing east. Suppose this finite sequence is log-concave with no internal zeros. Then the sequence $B(k)$ from the reduction is log-concave too, so it satisfies the first hypothesis on this rectangle.

**Proof.** Write $(Tf)_i=(f_i+f_{i+1})/2$. By counting completions of a uniform forced set, the probability of crossing with $k$ pins is $P_k=(T^{M-k}q)_k$. Averaging preserves log-concavity. Indeed, four consecutive entries $a,b,c,d$ give

$$
(b+c)^2-(a+b)(c+d)=(b^2-ac)+(c^2-bd)+(bc-ad)\ge0.
$$

The last inequality uses the ordered ratios of a log-concave sequence on its positive support. At zeros the same inequality follows from absence of internal zeros. Averaging also preserves interval support. For $0\le k\le M-2$ take $a,b,c$ to be entries $k,k+1,k+2$ of $T^{M-k-2}q$. Now

$$
P_k=(a+2b+c)/4,\qquad P_{k+1}=(b+c)/2,\qquad P_{k+2}=c.
$$

Consequently $4(P_{k+1}^2-P_kP_{k+2})=b^2-ac\ge0$. Every $P_k$ is positive, since every remaining horizontal arrow can point east. Divide by $P_0$ and multiply successive ratio inequalities to get $B(i+j)\le B(i)B(j)$ whenever $i+j\le M$. This proves the implication. Establishing log-concavity of $q$ for independent vertical bonds at all large sizes is a separate open step.

## Fair marginals and positive association do not suffice

Consider an $n$ by $n$ square with $n\ge2$ and $m=n+1$ rows. Keep independent fair horizontal bonds. Let **one independent fair coin** set all vertical bonds simultaneously, either all open or all closed. Every bond still has marginal probability $1/2$. The states are positively associated since they are increasing functions of independent bits. In this modified law,

$$
B(2)-B(1)^2\sim\frac{2^{-n}}{2n}>0
$$

as $n\to\infty$. Thus even the first nontrivial submultiplicativity test fails for all sufficiently large squares under this weaker set of assumptions.

**Proof.** Write $p=2^{-n}$, $q=p/2$, $R=1-p$, $C=1-q$. Let $L_j$ and $D_j$ denote crossing probabilities after $j$ pins, conditional on all verticals closed and all verticals open respectively. With closed verticals, a complete row is necessary and sufficient. With open verticals, every column boundary needs a passable bond. Hence

$$
L_0=1-R^m,\quad D_0=C^n,\qquad
L_1-L_0=pR^{m-1},\quad D_1-D_0=qC^{n-1}.
$$

Given the first pin, the second is in the same row with probability $s=(n-1)/(mn-1)$ and the same column boundary with probability $t=(m-1)/(mn-1)$. Write $\Delta^2 f=f_2-2f_1+f_0$. Counting the same and different cases gives

$$
\Delta^2 L=spR^{m-1}-(1-s)p^2R^{m-2},\qquad
\Delta^2 D=-tqC^{n-1}+(1-t)q^2C^{n-2}.
$$

For example, forcing two bonds on the same row changes its pass probability from $p$ to $4p$. When verticals are open, a second pin on the same column boundary adds nothing.

Put $Z_j=L_j+D_j$. Then $B(j)=Z_j/Z_0$, $Z_0\to1$, and $Z_1-Z_0=O(p)$. Since $ns,nt\to1$ and $np\to0$, we have $n\Delta^2 Z/p\to 1-1/2=1/2$. Therefore

$$
B(2)-B(1)^2=\frac{\Delta^2 Z}{Z_0}-\left(\frac{Z_1-Z_0}{Z_0}\right)^2
\sim \frac{p}{2n}.
$$

At $n=6$ the gap is already positive, approximately $0.00003841046$. The [accompanying script](../../Checks/Percolation/shape_check.py) checks the formulas with exact fractions and a separate count by inclusion-exclusion. The example changes only the joint law of the verticals. It cannot disprove either estimate for the original independent model.
