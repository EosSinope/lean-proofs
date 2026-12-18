"""Bounds for a fixed choice of vertical bonds. Standard library only."""

from fractions import Fraction as F
from math import comb


def pass_grid(n, d, k, bit):
    """Direct search with the two sets of wired rows at the end columns."""
    right = d + k
    todo = [(0, y) for y in range(n + 1)]
    seen = set(todo)

    def visit(x, y):
        if (x, y) not in seen:
            seen.add((x, y))
            todo.append((x, y))

    def vertical(x, y):
        return (
            (1 <= x <= right and 0 <= y < d - 1)
            or (d <= x < n and 2 * d <= y < n)
            or (x == right and d - 1 <= y < 2 * d - 1)
            or (x == d and d <= y < 2 * d)
        )

    while todo:
        x, y = todo.pop()
        if x == n:
            return True
        if bit(x, y):
            visit(x + 1, y)
        if x and not bit(x - 1, y):
            visit(x - 1, y)
        if vertical(x, y):
            visit(x, y + 1)
        if vertical(x, y - 1):
            visit(x, y - 1)
    return False


def events(n, d, k, bit):
    r = d + k
    rows = range(n + 1)
    back = any(all(not bit(x, y) for x in range(d, r)) for y in range(d, 2 * d))
    bad = (
        any(all(not bit(x, y) for y in range(d)) for x in range(r))
        or any(all(not bit(x, y) for y in range(2 * d, n + 1)) for x in range(d, n))
        or any(all(bit(x, y) for x in range(d)) for y in rows if y >= d)
        or any(all(bit(x, y) for x in range(r, n)) for y in rows if y < 2 * d)
    )
    return back, bad


def verify_small():
    # Shorter geometries allow exhaustive enumeration. The four events still apply.
    for n, d, k in [(3, 1, 1), (4, 1, 2), (4, 2, 1)]:
        m = n * (n + 1)
        hits = [0] * (m + 1)
        weights = [0] * (m + 1)
        checked = [0, 0]
        for mask in range(1 << m):

            def bit(x, y, mask=mask, n=n):
                return (mask >> (x * (n + 1) + y)) & 1

            r = mask.bit_count()
            back, bad = events(n, d, k, bit)
            if not bad:
                checked[int(back)] += 1
                assert back == pass_grid(n, d, k, bit)
            hits[r] += back
            weights[r] += 1
        for i in range(m):
            # Count how many upward flips destroy the last westward row.
            unique = 0
            for j in range(1, d + 1):
                unique += (-1) ** (j - 1) * j * comb(d, j) * comb(m - j * k, i)
            assert F(hits[i], weights[i]) - F(hits[i + 1], weights[i + 1]) == F(
                k * unique, (m - i) * weights[i]
            )
        assert min(checked) > 0
        print(n, d, k, "passed", 1 << m, "assignments, nonexceptional", checked)


def bounds(k):
    d = 1 << (k - 1)
    n = 4 * d
    m = n * (n + 1)
    v = F(1, 2) + F(3, 2 * n)
    u = 1 - v - F(k, m)
    # Each one-row probability is at least u^k. A pair costs at most v^(2k).
    unique = d * u**k - d * (d - 1) * v ** (2 * k)
    error = (4 * n + 2) * v**d
    # z^2 >= m/4 and z <= 3(n+1) throughout the band.
    assert unique > 0
    pair_upper = -k * unique / 8 + 3 * (n + 1) * error
    p = F(1, 1 << k)
    bad = F(4 * n + 2, 1 << d)
    upper = -k * d * p * (1 - p) ** (d - 1) + m * bad
    assert upper < 0 and pair_upper < 0
    # The numerator is negative. Divide its upper bound by an upper bound on P.
    probability = 1 - (1 - p) ** d
    assert probability > bad
    result = upper / (probability + bad)
    print(k, n, float(unique), float(pair_upper), float(result))


if __name__ == "__main__":
    verify_small()
    print("k n unique_lower pair_upper conditional_horizontal_mean_upper")
    for k in range(6, 12):
        bounds(k)
