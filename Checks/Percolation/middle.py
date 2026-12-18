"""An exact counterexample to a conditional positivity heuristic.
Run with standard Python 3.10+ from the Percolation checks directory."""

from fractions import Fraction


def boundary(n, high):
    return set(range(n + 1, 2 * n + 1) if high else range(n))


def conditioned(n, left, right, mask):
    """Keep only two row groups on each side of the middle cut.
    Each marked group is linked to its terminal by n parallel corridors.
    This constructs actual lattice edges, without any contracted vertices.
    """
    a, b = n, n + 1
    w, h = 2 * n + 1, 2 * n
    edges = set()
    for x, top in [(a, left), (b, right)]:
        rows = boundary(n, top)
        for y in range(h):
            if (y in rows) == (y + 1 in rows):
                edges.add(((x, y), (x, y + 1)))
        for y in rows:
            for i in range(a) if x == a else range(b, w):
                edges.add(((i, y), (i + 1, y)))
    for y in range(h + 1):
        if (mask >> y) & 1:
            edges.add(((a, y), (b, y)))
    return edges


def score_after_deletion(n, edges):
    """Return None on noncrossings. Check every open horizontal edge."""
    w, h = 2 * n + 1, 2 * n
    adj = {(x, y): set() for x in range(w + 1) for y in range(h + 1)}
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)

    def visit():
        todo = [(0, j) for j in range(h + 1)]
        seen = set(todo)
        while todo:
            u = todo.pop()
            if u[0] == w:
                return None
            for v in adj[u]:
                if v not in seen:
                    todo.append(v)
                    seen.add(v)
        return seen

    if visit() is not None:
        return None
    forward = reverse = 0
    for a, b in edges:
        if a[0] == b[0]:
            continue
        adj[a].remove(b)
        adj[b].remove(a)
        seen = visit()
        adj[a].add(b)
        adj[b].add(a)
        if seen is not None:
            if (a in seen) == (b in seen) or a[0] != n:
                raise AssertionError("unexpected pivotal")
            if a in seen:
                forward += 1
            else:
                reverse += 1
    return forward, reverse


def check(n):
    hits = pos = neg = 0
    for left in [False, True]:
        for right in [False, True]:
            for mask in range(1 << (2 * n + 1)):
                value = score_after_deletion(n, conditioned(n, left, right, mask))
                if value is not None:
                    hits += 1
                    pos += value[0]
                    neg += value[1]
    k = (1 << n) - 1
    expected = (
        2 * k * (1 << (n + 1)) + 2 * k * k,
        2 * n * (1 << (n + 1)) + 4 * n * k,
        2 * k * k,
    )
    if (hits, pos, neg) != expected:
        raise AssertionError((n, hits, pos, neg, expected))
    print(
        n, 4 * (1 << (2 * n + 1)), hits, pos, neg, Fraction(pos - neg, hits), flush=True
    )


if __name__ == "__main__":
    for n in range(2, 6):
        check(n)
