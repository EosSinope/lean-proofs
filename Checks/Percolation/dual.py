"""Exact tests for directed rectangle duality. Python 3.10+."""

import argparse
from fractions import Fraction
from math import comb

from pins import series
from transfer import transfer


def reaches(w, k, mask):
    """Separate directed path search, including the vertical dummy bits."""
    adj = [[] for _ in range((w + 1) * k)]
    for i in range(w):
        for j in range(k):
            a = i * k + j
            if (mask >> a) & 1:
                adj[a].append(a + k)
            else:
                adj[a + k].append(a)
            if i and j and (mask >> (w * k + a)) & 1:
                adj[a - 1].append(a)
                adj[a].append(a - 1)
    todo = list(range(k))
    seen = set(todo)
    while todo:
        a = todo.pop()
        if a >= w * k:
            return True
        for b in adj[a]:
            if b not in seen:
                seen.add(b)
                todo.append(b)
    return False


def dual_mask(w, k, mask):
    out = 0
    for bit in range(2 * w * k):
        half, a = divmod(bit, w * k)
        i, j = divmod(a, k)
        if not (mask >> bit) & 1:
            out |= 1 << (half * w * k + j * w + i)
    return out


def check(limit):
    data = {}
    for k in range(1, limit + 1):
        for w, row in enumerate(series(limit, k - 1), 1):
            data[w, k] = row
    total = ranks = size = 0
    means = {}
    for (w, k), row in data.items():
        m = w * k
        other = data[k, w]
        dummy = w + k - 1
        for r, hits in enumerate(row):
            assert (hits + other[m - r]) << dummy == comb(m, r) << m
            ranks += 1
        charge = sum((2 * i - m) * hits for i, hits in enumerate(row))
        assert charge == sum((2 * i - m) * hits for i, hits in enumerate(other))
        means[w, k] = Fraction(charge, sum(row))
        if w == k:
            assert sum(row) << dummy == 1 << (2 * m - 1)
        if m <= 8:
            count = [0] * (m + 1)
            for s in range(1 << (2 * m)):
                d = dual_mask(w, k, s)
                assert dual_mask(k, w, d) == s
                ok = reaches(w, k, s)
                assert ok != reaches(k, w, d)
                if ok:
                    count[(s & ((1 << m) - 1)).bit_count()] += 1
                total += 1
            assert count == [c << dummy for c in row]
    for k in range(1, limit + 1):
        for w, count, east, west in transfer(k - 1, limit):
            assert count == sum(data[w, k])
            assert Fraction(east - west, count) == means[w, k]
            size += 1
    print(f"Boards by direct path search: {total}")
    print(f"Rank equations: {ranks}. Rectangles checked both ways: {size}")
    print("height   square mean   self-dual mean     difference")
    for h in range(1, limit):
        a, b = means[h, h + 1], means[h + 1, h + 1]
        print(f"{h:6d}   {float(a):11.7f}   {float(b):14.7f}   {float(b - a):12.7f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="use 8 by 8 arrays of bits")
    check(8 if parser.parse_args().full else 6)
