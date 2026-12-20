"""An extra source can increase the signed bias. Python standard library."""

from fractions import Fraction
from functools import lru_cache


def dual_failures(m, r, slots):
    """Ordinary crossings of the transposed dual via one-terminal partitions.
    Slots outside the source set force the corresponding bottom bonds open.
    Keep the redundant bits so every count has the same denominator.
    """
    states = {(0,) * r: 1}
    for x in range(m):
        for i in range(r):
            if i == 0 and x not in slots:
                states = {u: 2 * n for u, n in states.items()}
                continue
            states = layer(states, i, False)
        if x + 1 < m:
            for i in range(1, r):
                states = layer(states, i, True)
    return sum(states.values())


def layer(states, i, vertical):
    # The open horizontal (or closed vertical) choice preserves the partition.
    out = states.copy()
    for u, n in states.items():
        if vertical:
            a, b = sorted((u[i - 1], u[i]))
            row = tuple(a if j == b else j for j in u)
        else:
            row = u[:i] + (-1,) + u[i + 1 :]
        if 0 not in row:
            continue
        d = {0: 0}
        v = tuple(d.setdefault(j, len(d)) for j in row)
        out[v] = out.get(v, 0) + n
    return out


def count(m, r, source):
    f = dual_failures(m, r, source)
    n = 1 << (m * r + (m - 1) * (r - 1))
    g = sum(dual_failures(m, r, source - {i}) - f for i in source)
    return n - f, g


class Band:
    """Primal row scan. State 0 is source and 1 is sink. Discard mergers.
    Track counts of failures and the sum of closed minus open source bits.
    """

    def __init__(self, r):
        self.r = r
        self.empty = {tuple(range(2, r + 1)): (1, 0)}

    @staticmethod
    @lru_cache(None)
    def change(u, i):
        if i < 0:
            row = u[:~i] + (len(u) + 2,) + u[~i + 1 :]
        else:
            a, b = sorted(((0,) + u + (1,))[i : i + 2])
            if (a, b) == (0, 1):
                return
            row = tuple(a if t == b else t for t in u)
        d = {0: 0, 1: 1}
        return tuple(d.setdefault(v, len(d)) for v in row)

    def edge(self, q, i):
        y = q.copy()
        for u, (n, g) in q.items():
            v = self.change(u, i)
            if v is not None:
                a, b = y.get(v, (0, 0))
                y[v] = a + n, b + g
        return y

    def advance(self, q, source, first=False):
        if not first:
            for i in range(self.r - 1):
                q = self.edge(q, ~i)
        for i in range(1, self.r):
            q = self.edge(q, i)
        y = {}
        for u, (n, g) in q.items():
            a, b = y.get(u, (0, 0))
            y[u] = a + n, b + g + n
            v = self.change(u, 0) if source else u
            if v is not None:
                a, b = y.get(v, (0, 0))
                y[v] = a + n, b + g - n
        return y

    def stats(self, q, m):
        den = 1 << (self.r * m + (self.r - 1) * (m - 1))
        return den - sum(t[0] for t in q.values()), sum(t[1] for t in q.values())


def primal(m, r, slots):
    band = Band(r)
    q = band.empty
    for i in range(m):
        q = band.advance(q, i in slots, i == 0)
    return band.stats(q, m)


def audit():
    for m in range(1, 6):
        for r in range(2, 5):
            for mask in range(1 << m):
                a = {i for i in range(m) if mask >> i & 1}
                assert count(m, r, a) == primal(m, r, a)
    m, r = 11, 7
    a = {0, 1, 2, 3}
    for s in (a, a | {10}):
        f, g = count(m, r, s)
        assert (f, g) == primal(m, r, s)
        assert 0 < g and (2 * g < f if s == a else 2 * g > f)
        print(sorted(s), f, g, Fraction(g, f), float(Fraction(g, f)))


if __name__ == "__main__":
    audit()
