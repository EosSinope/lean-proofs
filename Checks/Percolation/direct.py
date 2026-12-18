"""Independent enumeration. Rows are bitmasks, numbered from left column to right.
Check the signed definition via actual deletion with both orientations and the radii.
"""

import time


def direct(w, h, full):
    H = h + 1
    xs = [(i // H, i % H) for i in range((w + 1) * H)]
    edges = [
        (i, j)
        for i, (u, v) in enumerate(xs)
        for j, (x, y) in enumerate(xs)
        if (x == u + 1 and y == v) or (x == u and y == v + 1 and (full or 0 < x < w))
    ]
    rad = [x * x + y * y for x, y in xs]
    left = (1 << H) - 1
    right = left << (w * H)
    masks = [(1 << i, 1 << j) for i, j in edges]
    adj = [0 for _ in xs]

    def reach():
        seen = front = left
        while front:
            t = front & -front
            more = adj[t.bit_length() - 1] & ~seen
            front = (front ^ t) | more
            seen |= more
            if seen & right:
                return -1
        return seen

    def flip(k):
        a, b = edges[k]
        i, j = masks[k]
        adj[a] ^= j
        adj[b] ^= i

    cross = p = q = up = down = 0
    for z in range(1, 1 << len(edges)):
        flip((z & -z).bit_length() - 1)
        if reach() != -1:
            continue
        cross += 1
        used = z ^ (z >> 1)
        while used:
            b = used & -used
            used -= b
            k = b.bit_length() - 1
            flip(k)
            seen = reach()
            flip(k)
            if seen == -1:
                continue
            u, v = edges[k]
            if not (seen >> u) & 1:
                u, v = v, u
            assert not (seen >> v) & 1
            if xs[u][0] == xs[v][0]:
                if rad[v] > rad[u]:
                    up += 1
                else:
                    down += 1
            elif rad[v] > rad[u]:
                p += 1
            else:
                q += 1
    return cross, p, q, up, down


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O so assertions are active")
    from transfer import transfer

    for w, h, full in [
        (1, 0, True),
        (1, 1, True),
        (1, 2, True),
        (2, 1, True),
        (2, 2, True),
        (3, 1, True),
        (3, 2, True),
        (2, 3, True),
        (3, 3, False),
        (4, 2, False),
    ]:
        t = time.time()
        c, p, q, u, d = direct(w, h, full)
        a, b, f, g = list(transfer(h, w))[-1]
        mult = 4**h if full else 1
        assert (c, p, q) == (mult * b, mult * f, mult * g) and u == d
        print("pass", w, h, full, c, p, q, u, d, round(time.time() - t, 3), flush=True)
