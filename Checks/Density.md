# Fortieth powers with few decimal zeros

[Lean estimates](../Proofs/FortiethPowers/Density.lean) · [Residue calculation](residues.py) · [Index](../CONTENTS.md)

For fixed $J\ge0$, the number of integers $2\le b\le X$ for which $b^{40}$ contains at most $J$ decimal zeros is $O_J(X^{0.934})$. The corresponding bounds for at most $1/10000$ and $1/2000$ of the digits being zero are $O(X^{0.946})$ and $O(X^{0.980})$.

This is a written argument with a finite calculation. Lean checks the binary carry estimate and several numerical inequalities. The exceptional set can still be infinite under these bounds.

## Trailing digits

Put $s=\log_{10}9$. Fix a pattern specifying exactly which of the last $n$ digits are zero. With $q=10^n$, let $R$ be the residues $c$ modulo $q$ such that $10\nmid c$ and the padded digits of $c^{40}\bmod q$ fit the pattern. We claim $|R|\ll9^n$ uniformly.

Replacing the prescribed zeros by ones embeds the possible outputs into a translate of the words on digits 1 through 9. For $p=2,5$ the number of these outputs divisible by $p^m$, $0\le m\le n$, is $O(9^{n-m}\lambda_p^m)$, with $\lambda_2=73/16$ and $\lambda_5=976^{1/11}$. Only the lowest $m$ digits affect the residue.

* For $p=2$, start with a nonnegative carry congruent to minus the desired residue. At step $j$ append a digit $d$ if $a+5^jd$ is even and replace $a$ by $(a+5^jd)/2$. Assign even and odd carries weights 32 and 41. An even carry has two children of each parity. An odd carry has five children, at most three odd. The total child weight is at most $73/16$ times the parent weight. This uses the parity lifting idea of @teamwong111.
* For $p=5$ the maximum multiplicity of a residue modulo $5^{11}$ among 11-digit words is 976. The script computes this by splitting off the units digit. Iterate in blocks of 11. The coefficient $2^{11}$ of the remaining word after dividing by $5^{11}$ is a unit. A shorter final block changes only the constant.

A root is a unit at one of the two primes. At the other prime $p$, stratify by $v=v_p(c)$. If $40v<n$, an output has at most $320p^{39v}$ roots in that stratum. Dividing by $p^{40v}$ leaves a unit equation modulo $p^{n-40v}$ and then $p^{39v}$ lifts. The unit group structures give at most 16 roots at 2 and 20 at 5. For $40v\ge n$ group all multiples of $p^{\lceil n/40\rceil}$ together, giving at most $320p^{n-\lceil n/40\rceil}$ roots per output. The strata therefore cost $O(9^n\rho_p^v)$, with the last grouped term bounded using $v=n/40$, where $\rho_p=(p\lambda_p/9)^{40}/p<1$. Summation proves the claim.

## Leading digits

Let $\mu$ be the law of the fractional decimal with independent uniform digits 1 through 9. Set $e(t)=\exp(2\pi i t)$, $f_a(x)=(x-a)^{1/40}$ and $\sigma=0.2317$. Uniformly for $0\le a\le1/90$ and $T\ge2$,

$$
\left|\int e(Tf_a(x))\,d\mu(x)\right|\ll T^{-\sigma}.
$$

Indeed, write $\rho=27/77$. For fixed $C$, [Maynard, Lemma 10.5](https://arxiv.org/pdf/1604.01041#page=38) gives

$$
\sum_{|\ell|\le CR}\sup_{\ell\le v\le\ell+1}|\widehat\mu(v)|\ll_C R^\rho.
$$

Take a decimal power $Y$ comparable to $R$. The first digits give $|\widehat\mu(v)|\le F_Y(v/Y)$ in Maynard's notation. Use the first large sieve estimate with denominator $Y$, radius $2/Y$ and a bounded number of periods.

Split the random decimal as $U+V/Q$ at a decimal power $Q$ comparable to $T^{(1+s-\rho)/(2+s-\rho)}$. The independent tail $V$ has law $\mu$. Taylor expansion gives an error $O(T/Q^2)$ and leaves an upper bound $\mathbb E|\widehat\mu((T/Q)f_a'(U))|$. On $[0.1,1]$ the second derivative has magnitude bounded above and away from zero uniformly in $a$. With $R=T/Q\le Q$, each frequency bin pulls back to an interval of length $O(1/R)$ and prefix probability $O(R^{-s})$ by counting decimal cells of width comparable to $1/R$. The sum above gives $O(R^{\rho-s})$. The common decay exponent is $(s-\rho)/(2+s-\rho)>\sigma$.

## Combining the blocks

First take $10\nmid b$. Group by length $L$ of $b^{40}$, put $T=10^{L/40}$ and $Y=\log_{10}T$. Prescribe the zero positions in the first $k=\lceil Y\rceil+2$ and last $n=\lfloor0.443Y\rfloor$ digits. For large $L$ the blocks are disjoint. Let $a$ be the increase in $b^{40}/10^L$ from changing the specified leading zeros to ones. The first digit is nonzero, so $a\le1/90$.

The corresponding prefix cylinder has mass $9^{-k}$. Throughout it $|Tf_a(x)-b|\le1/2$ by the mean value theorem since $T10^{-k}\le0.01$. For fixed masks, distinct roots give different cylinders because the image of each cell has diameter strictly below one.

With $q=10^n$ the Fejér kernel $K_q(u)=q^{-1}|\sum_{j=0}^{q-1}e(ju)|^2$ is at least $4q/\pi^2$ within $1/(2q)$ of an integer. The union indicator is bounded above by

$$
\frac{\pi^2}{4q}\sum_{r\in R}K_q((Tf_a(x)-r)/q).
$$

Integrate against $\mu$. The constant term costs $O(|R|/q)$. For the other terms apply the decay bound at $hT/q$, $1\le h<q$, then Cauchy–Schwarz. Parseval gives $\sum_{h\bmod q}|\sum_{r\in R}e(hr/q)|^2=q|R|$ and $\sum_{h<q,\ h>0}h^{-2\sigma}\ll q^{1-2\sigma}$. The resulting count per mask pair is

$$
O\left(T^s(q^{s-1}+T^{-\sigma}q^{s/2})\right).
$$

Here $0.443(1-s/2)<\sigma$ and $s+0.443(s-1)<0.933983$. A fixed $J$ costs $O_J(L^J)$ mask pairs, absorbed by the slack. For at most $L/K$ zeros, bound their number by $(1+z)^{k+n}z^{-40Y/K}$. For $K=10000,2000$ take $z=1/360,1/72$ respectively. The extra exponents are below $0.012,0.046$. Sum geometrically over $L$. Finally removing a factor $10^v$ removes $40v$ zeros and preserves each exceptional condition. Summing the bounds at $X/10^v$ finishes the proof.

## Verification

Run `python3 Checks/residues.py` for the base-five calculation. For context see [Davenport and Erdős](https://doi.org/10.4153/CJM-1952-005-3) on digit distribution and [Banaji and Yu](https://doi.org/10.1007/s42543-026-00134-5) on nonlinear Fourier decay.
