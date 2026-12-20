"""An uppermost crossing with side branches. Exact finite tests by deletion."""

from collections import defaultdict
from fractions import Fraction


def shape(width, height, m, copies, mirror=True):
    """Return a path and the face sets below it. A face is its lower left corner."""
    step = m + 3
    assert width >= (2 if mirror else 1) * (copies * step + 1)
    levels = list(range(1, height - 1, 3))
    path = [(0, 0)]
    faces = set()
    arms = []
    roofs = set()

    def move(x, y):
        i, j = path[-1]
        assert i == x or j == y
        while i != x or j != y:
            i += (x > i) - (x < i)
            j += (y > j) - (y < j)
            path.append((i, j))

    for number in range(copies):
        s = 3 + number * step
        move(s, 0)
        faces.update((x, y) for x in range(s, s + m) for y in range(height))
        roofs.update((x, height - 1) for x in range(s, s + m))
        for y in levels:
            move(s, y)
            move(s - 2, y)
            move(s - 2, y + 2)
            move(s - 1, y + 2)
            move(s - 1, y + 1)
            move(s, y + 1)
            faces.update({(s - 2, y), (s - 1, y), (s - 2, y + 1)})
            arms.append((s, y))
        move(s, height)
        move(s + m, height)
        move(s + m, 0)
    if mirror:
        opposite = [(width - x, y) for x, y in path[::-1]]
        move(*opposite[0])
        path += opposite[1:]
        for group in [faces, roofs]:
            group.update([(width - 1 - x, y) for x, y in group])
        arms += [(width - 1 - x, y) for x, y in arms]
    else:
        move(width, 0)
    assert len(set(path)) == len(path)
    assert all(0 < x < width and 0 <= y <= height for x, y in path[1:-1])
    return path, faces, arms, roofs


def edges(path, faces):
    """Pair every strict lower primal bond with its dual edge."""
    bottom = (-1, -1)
    bonds = {}
    boundary = set()
    for x, y in faces:
        a, b = (x, y), (x + 1, y)
        c, d = (x, y + 1), (x + 1, y + 1)
        for edge, other in [((a, b), (x, y - 1)), ((a, c), (x - 1, y)),
                            ((b, d), (x + 1, y)), ((c, d), (x, y + 1))]:
            if other in faces or other[1] < 0:
                bonds[edge] = (a, other if other[1] >= 0 else bottom)
            else:
                boundary.add(edge)
    line = {tuple(sorted(e)) for e in zip(path, path[1:])}
    assert boundary <= line
    assert not line & bonds.keys()
    assert all(a[1] == b[1] == 0 for a, b in line - boundary)
    return list(bonds.items()), len(line - boundary)


def reachable(graph, source, skip=None):
    seen = {source}
    todo = [source]
    for v in todo:
        for u, i in graph[v]:
            if i != skip and u not in seen:
                seen.add(u)
                todo.append(u)
    return seen


def check(width, height, m, copies, mirror):
    path, faces, arms, roofs = shape(width, height, m, copies, mirror)
    pairs, floor = edges(path, faces)
    assert len(pairs) <= 18
    num = 1 << len(pairs)
    score = vertical = roof_hits = wall_hits = 0
    line = list(zip(path, path[1:]))
    for mask in range(num):
        primal, dual = defaultdict(list), defaultdict(list)

        def add(g, a, b, j):
            g[a].append((b, j))
            g[b].append((a, j))

        for j, (a, b) in enumerate(line):
            add(primal, a, b, j)
        for j, (p, q) in enumerate(pairs):
            if mask >> j & 1:
                add(primal, *p, len(line) + j)
            else:
                add(dual, *q, j)
        exposed = reachable(dual, (-1, -1))
        wall_hits += sum(v in exposed for v in arms)
        roof_hits += len(roofs & exposed)
        for j, (a, b) in enumerate(line):
            pivotal = path[-1] not in reachable(primal, path[0], skip=j)
            if a[1] == b[1]:
                low = (a[0], a[1] - 1) if b[0] > a[0] else (b[0], b[1])
                assert pivotal == (low[1] == -1 or low in exposed)
                score += pivotal * (b[0] - a[0])
            else:
                vertical += pivotal * (b[1] - a[1])
    assert 8 * score == 8 * (num * floor + roof_hits) - wall_hits
    if mirror:
        assert vertical == 0
    print(width, height, m, copies, mirror, num, Fraction(score, num),
          Fraction(vertical, num), flush=True)


if __name__ == "__main__":
    print("width height core copies mirrored configurations horizontal vertical")
    for args in [(5, 4, 1, 1, False), (6, 4, 2, 1, False), (5, 7, 1, 1, False),
                 (10, 4, 1, 1, True), (10, 5, 1, 1, True)]:
        check(*args)
    tested = 0
    for m in [1, 2, 3, 10, 17]:
        for t in [1, 2, 3]:
            for gap in [2, 3, 10]:
                n = 2 * t * (m + 3) + gap
                path, faces, arms, roofs = shape(n, n, m, t)
                _, floor = edges(path, faces)
                assert floor == gap + 6 * t
                assert len(arms) == 2 * t * (n // 3)
                assert len(roofs) == 2 * t * m
                tested += 1
    print("Square layouts:", tested)
