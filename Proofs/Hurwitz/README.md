# Sharp Hurwitz bounds from Riemann–Hurwitz

[Question](https://mathoverflow.net/q/354074) · [Formal target](https://github.com/lefttosolve2/open-math-agents/blob/f93a93fd7e87e785be489fe81825c22eaf51fca9/statements/mo-354074.lean) · [Lean proof](Bounds.lean) · [Index](../../CONTENTS.md)

## Result

Let $D=2g+n-2>0$. Suppose a quotient has genus $u$, puncture count $v$, and cone orders $m_i\ge2$. Assume the numerical Riemann–Hurwitz equation

$$
D=N\delta,\qquad
\delta=2u+v-2+\sum_{i=1}^{r}(1-1/m_i).
$$

| Case | Bound | Only quotient signature giving equality | Bound otherwise |
| --- | --- | --- | --- |
| General | $N\le42D$ | Sphere with orders $2,3,7$ and no punctures | $N\le24D$ |
| $v\ge1$ | $N\le6D$ | Sphere with orders $2,3$ and one puncture | $N\le4D$ |

For a closed surface of genus three, $D=4$ and $N=168$ satisfy the first equality. In the punctured case both a three-punctured sphere and a once-punctured torus have $D=1$ and satisfy the numerical identity at $N=6$. The next deficits $1/24$ and $1/4$ occur for orders $(2,3,8)$ and $(2,4)$ in their respective cases.

## Argument

Each cone contributes at least $1/2$. Relative to that minimum, the first nonzero excess is $1/6$ at order three. If $2u+v-2+r/2$ is nonnegative, the positive deficit is therefore at least $1/6$. Below this baseline range, positivity leaves only a sphere with three cone points.

Order the three cone orders $a\le b\le c$. To have $0<\delta<1/24$, their reciprocal sum must lie strictly between $23/24$ and $1$. If $a\ge3$, the largest sum below one is at most $1/3+1/3+1/4$. With $a=2$, the choice $b=2$ is impossible, $b=4$ forces $c\ge5$, and $b\ge5$ is already too large. For $b=3$ the open interval forces $c=7$.

With at least one puncture, a deficit below $1/4$ forces $u=0$, $v=1$ and precisely two cone points. Both orders are then at most three. Positivity excludes $(2,2)$ and the strict upper bound excludes $(3,3)$.

The formal target also checks that passing to an extension of index at most two gives the factor $84$, and that replacing marked cone points by punctures cancels their orbit sizes on both sides of the formula.

## Scope

This is a formalization of the numerical argument for classical bounds. The formal hypotheses already include the Riemann–Hurwitz identity. The geometric realization of mapping classes and existence of a covering with prescribed data are separate questions.

The exceptional signatures are classified in `Hurwitz.closedGap` and `Hurwitz.puncturedGap`. The complete numerical statement is `Hurwitz.sharpBounds`.
