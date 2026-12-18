"""Directional reliability by number of east arrows. Vertical bonds use open or closed states."""

import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import pairwise
from math import comb, log

from transfer import transfer


def series(w, h):
    m = h + 1
    bits = 1 + m * w + h * (w - 1)
    # Row j is its reachable set. Zero marks a vertex already reached
    # from the left. Omit reached vertices from other rows.
    states = {(0,) * m: 1}
    for x in range(w):
        for i in range(m):
            nxt = defaultdict(int)
            b = 1 << i
            for rows, value in states.items():
                # old i -> new i. Preserve all incoming connections.
                if rows[i]:
                    new = rows[:i] + (b,) + rows[i + 1 :]
                else:
                    new = rows
                nxt[new] += value << bits
                # new i -> old i. Preserve all outgoing connections.
                if any(r == 0 for j, r in enumerate(rows) if j != i):
                    new = tuple(
                        (r & ~b) if j != i else (r or b) for j, r in enumerate(rows)
                    )
                    nxt[new] += value
            states = nxt
        total = sum(states.values())
        yield [
            (total >> (bits * k)) & ((1 << bits) - 1) for k in range(m * (x + 1) + 1)
        ]
        if x == w - 1:
            break
        for i in range(1, m):
            nxt = defaultdict(int)
            for rows, value in states.items():
                nxt[rows] += value
                u, v = rows[i - 1 : i + 1]
                target = u | v
                if u and v:
                    flag = 3 << (i - 1)
                    new = tuple((r | target) if r & flag else r for r in rows)
                else:
                    new = tuple(r & ~target for r in rows)
                nxt[new] += value
            states = nxt


def check_pins_directly(w, h):
    """Sum over three horizontal states (absent, ordinary, forced east).
    A forced edge accounts for both possible original states."""
    from itertools import product

    m = h + 1
    horizontal = [(x * m + y, (x + 1) * m + y) for x in range(w) for y in range(m)]
    vertical = [(x * m + y, x * m + y + 1) for x in range(1, w) for y in range(h)]
    totals = [0] * (len(horizontal) + 1)
    for row in product(range(3), repeat=len(horizontal)):
        k = row.count(2)
        for col in product(range(2), repeat=len(vertical)):
            nbr = [[] for _ in range(m * (w + 1))]
            for (a, b), kind in zip(horizontal + vertical, row + col):
                if kind:
                    nbr[a].append(b)
                if kind == 1:
                    nbr[b].append(a)
            seen = set(range(m))
            todo = list(seen)
            while todo:
                for v in nbr[todo.pop()]:
                    if v not in seen:
                        seen.add(v)
                        todo.append(v)
            if any(x >= w * m for x in seen):
                totals[k] += 1 << k
    return totals


def experiment(w, h, r, raw=None):
    n = w * (h + 1)
    c = sum(r)
    first = sum((2 * k - n) * a for k, a in enumerate(r))
    if raw is not None:
        x, total, p, q = raw
        assert w == x and c == total and first == p - q
    q = [Fraction(a, comb(n, k)) for k, a in enumerate(r)]
    gain = [
        Fraction(sum(comb(k, j) * r[k] for k in range(j, n + 1)) << j, comb(n, j) * c)
        for j in range(n + 1)
    ]
    if (w, h) in {(1, 1), (2, 1), (3, 1), (2, 2), (3, 2)}:
        direct = check_pins_directly(w, h)
        assert all(gain[j] * comb(n, j) * c == x for j, x in enumerate(direct))
    assert n * (gain[1] - 1) == Fraction(first, c)
    assert r[-1] == (1 << ((w - 1) * h)) and r[0] == 0
    assert gain[-1] * c == (1 << (n + (w - 1) * h))
    for f in (q, gain):
        assert all(a <= b for a, b in pairwise(f)), (w, h)
        assert all(a * d <= b * b for a, b, d in zip(f, f[1:], f[2:])), (w, h)
    j = next((k for k, a in enumerate(gain) if 5 * a >= 6), None)
    if w >= h:
        print(
            w,
            h,
            j,
            round(j / n, 5) if j else "-",
            round(first / c, 7),
            round(n / j * log(1.2), 5) if j else "-",
            flush=True,
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--full", action="store_true", help="extend the test from height five to seven"
    )
    args = parser.parse_args()
    print("w h pins_for_20pct fraction exact_mean approx_lower_bound")
    checked = 0
    for h in range(1, 8 if args.full else 6):
        limit = 2 * h + 1 if h <= 5 else 0
        test = list(transfer(h, limit)) if limit else []
        end = 4 * h + 3 if h <= 5 else 2 * h
        checked += end
        for w, coeffs in enumerate(series(end, h), 1):
            experiment(w, h, coeffs, test[w - 1] if w <= limit else None)
    print("Verified", checked, "rectangles.")
