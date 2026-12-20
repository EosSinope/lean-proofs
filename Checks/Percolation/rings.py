"""Finite checks for the cancellation argument. Standard Python 3.10+."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

from transfer import transfer


def component(adj, source, skip=None):
    seen = {source}
    queue = [source]
    for v in queue:
        for u, i in adj[v]:
            if i != skip and u not in seen:
                seen.add(u)
                queue.append(u)
    return seen


def graph(n, edges, mask):
    adj = [[] for _ in range(n)]
    for i, (a, b) in enumerate(edges):
        if mask >> i & 1:
            adj[a].append((b, i))
            adj[b].append((a, i))
    return adj


def sign(adj, source, target, edge, i):
    seen = component(adj, source, i)
    if target in seen:
        return 0
    a, b = edge
    assert (a in seen) != (b in seen)
    return 1 if a in seen else -1


def annulus():
    """Two 4-cycles with four spokes. Mark antipodal ports on each side.
    Inner ports 0,2 are linked by the test edge. Outer ports 4,6
    are joined to the terminals via arms with an optional parallel path.
    """
    rings = [(v, (v + 1) % 4 + v // 4 * 4) for v in range(8)]
    rings += [(v, v + 4) for v in range(4)]
    rim = [(8, 4), (6, 9), (8, 10), (10, 4), (6, 11), (11, 9)]
    edges = rings + [(0, 2)] + rim
    counts = Counter()
    for inside in range(1 << len(rings)):
        adj = graph(8, rings, inside)
        a = component(adj, 4)
        b = component(adj, 6)
        order = 0
        if not (a & b):
            order = int(0 in a and 2 in b) - int(2 in a and 0 in b)
        counts[order] += 1
        mask = inside | 1 << 12
        full = graph(12, edges, mask | 3 << 13)
        ok = 9 in component(full, 8)
        assert not order or ok
        if ok:
            assert sign(full, 8, 9, edges[12], 12) == order
        if not order:
            continue
        for parallel in range(16):
            adj = graph(12, edges, mask | (3 + 4 * parallel) << 13)
            assert sign(adj, 8, 9, edges[12], 12) == order
            assert sign(adj, 8, 9, edges[13], 13) == int(parallel & 3 != 3)
            assert sign(adj, 8, 9, edges[14], 14) == int(parallel & 12 != 12)
    assert min(counts[1], counts[-1]) > 0
    a, b = counts[1], counts[-1]
    for k in range(1, 10):
        total = signed = 0
        for choices in product((1, -1), repeat=k):
            mass = prod(counts[j] for j in choices)
            total += mass
            signed += prod(choices) * mass
        assert total == (a + b) ** k and signed == (a - b) ** k
    print("Annulus (straight, swapped, other):", a, b, counts[0])


def rectangle(w, h):
    """Wire both terminal sides. For a fixed edge delete its neighbours
    from the signed score, keeping the original pivotal status elsewhere.
    """
    def vertex(x, y):
        return 0 if x == 0 else 1 if x == w else 2 + (x - 1) * (h + 1) + y

    edges = []
    centers = []
    for x in range(w):
        for y in range(h + 1):
            edges.append((vertex(x, y), vertex(x + 1, y)))
            centers.append((2 * x + 1, 2 * y))
            if x and y:
                edges.append((vertex(x, y - 1), vertex(x, y)))
                centers.append((2 * x, 2 * y - 1))
    near = [
        {j for j, (a, b) in enumerate(centers) if max(abs(x - a), abs(y - b)) <= 1}
        for x, y in centers
    ]
    n = len(edges)
    cap = max(map(len, near))
    # clip outside totals on scale 2, using integer arithmetic throughout
    test = [0] * n
    hits = first = absolute = unsigned = horiz = 0
    for mask in range(1 << n):
        adj = graph(2 + (w - 1) * (h + 1), edges, mask)
        if 1 not in component(adj, 0):
            continue
        hits += 1
        inc = {
            j: sign(adj, 0, 1, edge, j)
            for j, edge in enumerate(edges) if mask >> j & 1
        }
        value = sum(inc.values())
        first += value
        absolute += abs(value)
        unsigned += sum(map(abs, inc.values()))
        horiz += sum(v for j, v in inc.items() if centers[j][0] % 2)
        for j, z in inc.items():
            if z:
                far = value - sum(inc.get(i, 0) for i in near[j])
                assert abs(value - far) <= cap
                test[j] += z * max(-2, min(2, far))
    _, count, p, q = list(transfer(h, w))[-1]
    assert (hits, first, horiz) == (count, p - q, p - q)
    assert 2 * absolute <= 4 * hits + sum(map(abs, test)) + cap * unsigned
    assert abs(first) <= absolute <= unsigned
    print(w, h, hits, Fraction(first, hits), Fraction(absolute, hits),
          Fraction(unsigned, hits))


if __name__ == "__main__":
    annulus()
    print("width height crossings signed absolute unsigned")
    for shape in [(1, 1), (2, 1), (2, 2), (3, 2), (2, 3), (3, 3), (4, 2)]:
        rectangle(*shape)
