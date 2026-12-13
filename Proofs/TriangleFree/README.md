# Minimum rank of triangle-free matrices

[Question](https://mathoverflow.net/q/266531) · [Lean counterexample](Counterexample.lean) · [Original submission](https://github.com/lefttosolve2/open-math-agents/pull/272058) · [Index](../../CONTENTS.md)

## Result

For a real matrix $A$ of order $n$ with nonzero diagonal, suppose

$$
A_{ij}A_{jk}A_{ki}\ne0 \quad\Longrightarrow\quad i=j=k.
$$

Indices can repeat. The choice $k=i$ rules out two opposite off-diagonal entries being nonzero. The proposed lower bound $\operatorname{rank}(A)\ge n^{2/3}$ fails even with entries in $\{-1,0,1\}$ and all diagonal entries equal to one.

## Construction

The seed is the identity minus the permutation matrix of a four-cycle. It has rank at most three. Its tensor powers are indexed by words on four letters. The proof expands the tensor power one coordinate at a time, beginning with the all-ones matrix. Splitting each correction by source letter and splitting the coefficient $-2$ into two copies gives $8k$ colors for words of length $k$.

Attach a pair of integer vectors $(x,y)$ to each word, with $d$ coordinates per vector in $[0,B)$. A color with slope $t$ links two points only if their labels $(\lVert y\rVert^2,x+ty)$ agree. Distinct points cannot agree at two slopes. Three different points in a directed triangle would give three collinear vectors of the same norm, forcing a coincidence. The remaining cases follow from the seed and the support of each color.

The order is $4^kB^{2d}$. A factorization through the color labels bounds the rank by

$$
B^{2d}+8k\cdot3^k(dB^2+1)((8k+1)B)^d.
$$

Lean checks the strict comparison of the cube of this bound with the square of the order at $d=32$, $B=3^{128}$ and $k=4096$. The matrix itself never has to be enumerated.

## Asymptotic result

The [companion proof](https://github.com/EosSinope/triangle-free-rank/blob/10b8fad08ce80c81a5d16280b6371b08790ca40d/PROOF.md) determines the exponent $1/2$ for the minimum rank in both the signed and real cases. It leaves open whether a constant times $\sqrt n$ suffices. See the [formal statements](https://github.com/EosSinope/triangle-free-rank/blob/10b8fad08ce80c81a5d16280b6371b08790ca40d/Audit.lean) for the precise limits.
