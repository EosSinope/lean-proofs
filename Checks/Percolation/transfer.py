"""Count left-right crossings and oriented horizontal open pivotals.
Boundary vertical edges are suppressed. Multiply totals by 2**(2*h) to restore them.
"""

import sys
import time
from collections import defaultdict
from fractions import Fraction


def transfer(h, max_w, log=False):
    m = h + 1
    fresh = m + 1

    # First m entries label the active column, followed by either zero
    # or two marks. Label zero is the wired left boundary. When a mark
    # loses all representatives it cannot be joined to either side,
    # unless already connected to the left. Coalesced marks cannot separate.
    def canon(x):
        row = x[:m]
        if len(x) == m:
            if 0 not in row:
                return
        else:
            u, v = x[-2:]
            if u == v or (0 not in x) or (u and u not in row) or (v and v not in row):
                return
        d = {0: 0}
        return tuple(d.setdefault(v, len(d)) for v in x)

    def join(x, u, v):
        if u == v:
            return x
        if u > v:
            u, v = v, u
        return canon(tuple(u if k == v else k for k in x))

    def advance(states, i, vertical):
        nxt = defaultdict(int)
        for x, count in states.items():
            # A closed vertical edge or an open horizontal edge leaves
            # the labels unchanged. A horizontal replacement by a fresh
            # vertex is closed. It may also be the unique distinguished edge.
            nxt[x] += count
            if vertical:
                y = join(x, x[i - 1], x[i])
                if y is not None:
                    nxt[y] += count
            else:
                y = x[:i] + (fresh,) + x[i + 1 :]
                z = canon(y)
                if z is not None:
                    nxt[z] += count
                if len(x) == m:
                    z = canon(y + (x[i], fresh))
                    if z is not None:
                        nxt[z] += count
        return nxt

    states = {(0,) * m: 1}
    for w in range(1, max_w + 1):
        for i in range(m):
            states = advance(states, i, False)
        # Test the right boundary without merging its labels, since the
        # next transfer still needs the individual components.
        c = p = q = 0
        for x, v in states.items():
            if len(x) == m:
                c += v
            elif 0 not in x[:m]:
                if x[-2] == 0:
                    p += v
                if x[-1] == 0:
                    q += v
        yield w, c, p, q
        if log:
            print("width", w, "states", len(states), file=sys.stderr)
        if w < max_w:
            for i in range(1, m):
                states = advance(states, i, True)


if __name__ == "__main__":
    for h in range(int(sys.argv[1]) + 1):
        t = time.time()
        for w, c, p, q in transfer(h, max(4, h + 1)):
            if w == h or w == h + 1 or h < 3:
                print(
                    w,
                    h,
                    c,
                    p,
                    q,
                    float(Fraction(p - q, c)),
                    round(time.time() - t, 3),
                    flush=True,
                )
