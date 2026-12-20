"""Direct checks of the patch construction and uniform walk bound."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb


def route(points):
    out = set()
    a, b = points[0]
    for x, y in points[1:]:
        assert x == a or y == b
        while (a, b) != (x, y):
            old = (a, b)
            a += (x > a) - (x < a)
            b += (y > b) - (y < b)
            out.add(tuple(sorted((old, (a, b)))))
    return out


def grid(k, mask, bypass):
    """Actual 4-by-4 patches linked by straight segments.
    The bypass, when used, goes around the first box only.
    All unlisted bonds are closed.
    """
    w = 6 * k + 1
    bonds = route([(0, 3), (w, 3)])
    for i, parallel in enumerate(mask):
        x = 6 * i + 1
        if parallel:
            bonds.update(route([(x + 1, 3), (x + 1, 4), (x + 3, 4), (x + 3, 3)]))
    if bypass:
        bonds.update(route([(0, 6), (6, 6), (6, 3)]))
    return w, bonds


def count(w, bonds):
    graph = defaultdict(list)
    for a, b in bonds:
        graph[a].append(b)
        graph[b].append(a)

    def visit(closed):
        stack = [(0, y) for y in range(7)]
        seen = set(stack)
        for v in stack:
            for u in graph[v]:
                if u not in seen and tuple(sorted((u, v))) != closed:
                    if u[0] == w:
                        return None
                    seen.add(u)
                    stack.append(u)
        return seen

    assert visit(None) is None
    h = v = 0
    for a, b in bonds:
        seen = visit((a, b))
        if seen is None:
            continue
        assert (a in seen) != (b in seen)
        if b in seen:
            a, b = b, a
        h += b[0] - a[0]
        v += b[1] - a[1]
    return h, v


def patches():
    runs = 0
    for k in range(1, 7):
        for bypass in (False, True):
            scores = []
            for flags in product([0, 1], repeat=k):
                h, v = count(*grid(k, flags, bypass))
                if not any(flags):
                    base = h, v
                assert v == base[1]
                assert h == base[0] - 2 * sum(flags[int(bypass):])
                scores.append(h + v)
                runs += 1
            avg = Fraction(sum(scores), len(scores))
            variance = sum((s - avg) ** 2 for s in scores) / len(scores)
            assert variance == k - int(bypass)
    print("Grid comparisons:", runs)


def shifted_walks():
    runs = 0
    for k in range(1, 65):
        mass = [comb(k, r) for r in range(k + 1)]
        for a in range(-2 * k, 2 * k + 1):
            # Twice the walk, so the offset a/2 can be a half-integer.
            y = [a + 4 * r - 2 * k for r in range(k + 1)]
            m2 = sum(v**2 * p for v, p in zip(y, mass))
            m4 = sum(v**4 * p for v, p in zip(y, mass))
            tail = sum(p for v, p in zip(y, mass) if v**2 >= 2 * k)
            assert m2 == (a**2 + 4 * k) * 2**k
            assert m4 == (a**4 + 24 * k * a**2 + 48 * k**2 - 32 * k) * 2**k
            assert 12 * tail >= 2**k
            runs += 1
    print("Exact shifted walks:", runs)


if __name__ == "__main__":
    patches()
    shifted_walks()
