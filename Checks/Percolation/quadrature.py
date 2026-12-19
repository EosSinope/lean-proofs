"""Symmetric integration rules and exact checks. Python 3.10+."""

import argparse
from fractions import Fraction as F
from itertools import pairwise
from math import comb, isqrt

from pins import series
from transfer import transfer


def avg(v):
    return [(x + y) / 2 for x, y in pairwise(v)]


def energy(v):
    n = len(v) - 1
    return sum(comb(n, i) * x * x for i, x in enumerate(v)) / 2**n


def moments(m, j):
    # E[(Z^2/m)^k] with the binomial law reweighted by Z^2/m.
    return [
        F(sum(comb(m, i) * (2 * i - m) ** (2 * k) for i in range(m + 1)), 2**m * m**k)
        for k in range(1, j + 1)
    ]


def lagrange(x, mu):
    for i, c in enumerate(x):
        a = [F(1)]
        for j, r in enumerate(x):
            if i != j:
                a = [(s - r * t) / (c - r) for s, t in zip([0] + a, a + [0])]
        yield sum(s * t for s, t in zip(a, mu))


def rule(m, j):
    # Nearest admissible positive z to i*sqrt(m). Ties go up.
    z = [isqrt(i * i * m) for i in range(1, j + 1)]
    z = [s + ((m - s) % 2) for s in z]
    assert len(set(z)) == j and max(z) <= m
    x = [F(s * s, m) for s in z]
    mu = moments(m, j)
    p = list(lagrange(x, mu))
    assert all(sum(a * r**k for a, r in zip(p, x)) == b for k, b in enumerate(mu))
    b = [m * a / (2 * s) for a, s in zip(p, z)]
    return [(m + s) // 2 for s in z], b


def check_rule(m, j):
    k, b = rule(m, j)
    d = 2 * j + 1
    err = [F(2 * i - m) for i in range(m + 1)]
    for r, a in zip(k, b):
        err[r] -= a * 2**m / comb(m, r)
        err[m - r] += a * 2**m / comb(m, r)
    orig = energy(err)
    assert orig == 2 * sum(a * a * 2**m / comb(m, r) for r, a in zip(k, b)) - m
    v = err
    for t in range(m - 1, d - 2, -1):
        v = avg(v)
        assert energy(v) * m**d <= orig * t**d
    assert all(x == 0 for x in v)
    return k, b


def test(rows, h):
    refs = list(transfer(h, len(rows)))
    results = []
    for w, row in enumerate(rows, 1):
        m = w * (h + 1)
        if m < 10:
            continue
        _, c, p, q = refs[w - 1]
        assert c == sum(row) and p - q == sum(
            (2 * i - m) * v for i, v in enumerate(row)
        )
        exact = F(p - q, c)
        probs = [F(v * 2**m, comb(m, i) * c) for i, v in enumerate(row)]
        estimates = []
        for j in (1, 2, 3):
            k, b = check_rule(m, j)
            assert all(a > 0 for a in b)
            estimate = sum(a * (probs[r] - probs[m - r]) for r, a in zip(k, b))
            estimates.append(estimate)
        if w in [h, h + 1, 2 * h]:
            print(
                w,
                h,
                *(f"{float(x):.9f}" for x in (exact, *estimates)),
                f"{float(abs(estimates[-1] - exact)):.3g}",
                flush=True,
            )
        results.append((w, h, exact, estimates))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="include heights 6 and 7")
    args = parser.parse_args()
    print("w h signed_mean one_pair two_pairs three_pairs last_abs_error")
    all_rows = []
    for h in range(1, 8 if args.full else 6):
        all_rows.extend(test(list(series(2 * h, h)), h))
    print("Exact comparisons:", len(all_rows))


if __name__ == "__main__":
    main()
