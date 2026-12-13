# Sparse bases and decimal zeros

[Enumeration](sparse.py) · [Lean gap lemmas](../Proofs/FortiethPowers/Sparse.lean) · [Index](../CONTENTS.md)

For a positive integer $b>1$, its fortieth power contains a decimal zero if either of the following holds.

* $b$ has at most five nonzero decimal digits.
* $b$ is the absolute value of a sum of at most four signed terms $d_j10^j$ with distinct nonnegative exponents and $1\le |d_j|\le 9$.

## Replay

Run `python3 Checks/sparse.py --jobs 4` from the repository root with Python 3.10 or later. This optional exhaustive search can take ten minutes or more. Its output gives the number of representations examined at each depth. Different signed representations can have the same value.

## Why the enumeration terminates

After removing the immediate case of a factor of ten, start at a positive units digit. Suppose the current signed sum is $x$, of width $w$. Let $z$ be the first zero position from the right in $x^{40}$, counting from zero and using the first padded zero if necessary. Every completion at a higher position $j>z$ preserves this digit modulo $10^{z+1}$. In positive mode the digit is significant because the completed base is at least $10^j$.

In signed mode a completion is $x+C10^j$ with $C$ a nonzero integer. The leading nonzero term of the upper block dominates the sum of all lower terms in that block. For $j>\max(w,z)$, the completed magnitude is at least $10^j-|x|>9\cdot10^{j-1}$. Hence the preserved zero is significant. This proves that each enumeration has a finite branching rule even though the input positions have no upper bound.
