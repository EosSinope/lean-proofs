"""Independently count neutral gaps on failures and runs of pivotals on crossings."""

from collections import Counter
from itertools import product


def audit(w, h):
    m = h + 1
    n = m * (w + 1)
    left = (1 << m) - 1
    right = left << (m * w)
    edges = [(i, i + m) for i in range(w * m)] + [
        (i, i + 1) for i in range(m, w * m) if i % m < h
    ]
    adj = [0] * n

    def toggle(k):
        a, b = edges[k]
        adj[a] ^= 1 << b
        adj[b] ^= 1 << a

    def reach(start):
        seen = front = start
        while front:
            u = front & -front
            more = adj[u.bit_length() - 1] & ~seen
            front = (front ^ u) | more
            seen |= more
        return seen

    gaps, pairs = Counter(), Counter()
    wins = 0
    count = 1 << len(edges)
    for k in range(count):
        if k:
            toggle((k & -k).bit_length() - 1)
        source = reach(left)
        if not (source & right):
            sink = reach(right)
            for y in range(m):
                x0 = 0
                prev = 1
                half = 0
                for x in range(1, w + 1):
                    bit = 1 << (x * m + y)
                    if source & bit:
                        label = 1
                    elif sink & bit:
                        label = -1
                    else:
                        continue
                    if prev != label:
                        gaps[x0, y, x - x0, prev] += 1
                        if x - x0 <= w // 2:
                            half += prev
                    x0, prev = x, label
                assert half >= 0
            continue
        wins += 1
        used = k ^ (k >> 1)
        for y in range(m):
            run = []
            for x in range(w):
                i = x * m + y
                if not (used >> i & 1):
                    run = []
                    continue
                toggle(i)
                seen = reach(left)
                toggle(i)
                if seen & right:
                    continue
                direction = 1 if seen >> i & 1 else -1
                assert (seen >> (i + m) & 1) != (seen >> i & 1)
                run.append((x, direction))
                for start, s in run:
                    assert s == direction
                    pairs[start, y, x + 1 - start, s] += 1
    assert set(pairs) == set(gaps)
    for key, value in pairs.items():
        assert value << max(0, key[2] - 2) == gaps[key]
    total = sum(v * s for (_, _, _, s), v in gaps.items())
    assert total == m * (count - wins)
    print(w, h, count, wins, len(pairs), sum(v for k, v in pairs.items() if k[-1] < 0))
    return count


if __name__ == "__main__":
    shapes = [
        (w, h)
        for w, h in product(range(1, 8), range(7))
        if w * (h + 1) + (w - 1) * h <= 18
    ]
    print("configurations", sum(audit(*wh) for wh in shapes))
