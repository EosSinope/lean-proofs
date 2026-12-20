"""Exact one-sided bias certificate. Use python bias.py [largest row count]."""

from itertools import combinations
from fractions import Fraction
from math import comb
import sys

if not __debug__:
    raise RuntimeError('Run the certificate with assertions enabled.')


def partitions(m):
    """Noncrossing partitions in order anchor, row 0, ..., row m-1."""
    def visit(t):
        if len(t) == m + 1:
            yield t[1:]
            return
        for b in range(max(t) + 2):
            if b in t:
                j = len(t) - 1 - t[::-1].index(b)
                if set(t[:j]) & set(t[j + 1:]):
                    continue
            yield from visit(t + (b,))
    yield from visit((0,))


def operations(m):
    wires = list(partitions(m))
    plain = [u for u in wires if 0 in u]
    # Marked states carry the two distinct endpoint components, in sorted
    # order. A reversal of this order changes the sign of the test.
    states = [None] + plain + [
        u + (a, b) for u in wires
        for a, b in combinations(range(max(u)+1), 2)
        if 0 in u or a == 0
    ]
    index = {x: i for i, x in enumerate(states)}

    def lookup(x):
        row = x[:m]
        if len(x) == m:
            if 0 not in row:
                return 0
        else:
            a, b = x[m:]
            if a == b or 0 not in x or (a and a not in row) or (b and b not in row):
                return 0
        labels = {0: 0}
        y = tuple(labels.setdefault(t, len(labels)) for t in x)
        if len(y) > m and y[m] > y[m+1]:
            return -index[y[:m] + (y[m+1], y[m])]
        return index[y]

    def step(x, i, vertical, mark=False):
        if x is None:
            return 0
        if vertical:
            a, b = sorted(x[i-1:i+1])
            return lookup(tuple(a if j == b else j for j in x))
        new = m + 1
        y = x[:i] + (new,) + x[i+1:]
        return lookup(y + (x[i], new) if mark else y)

    n = len(plain) + 1
    horizontal = [[step(x, i, False) for x in states] for i in range(m)]
    marks = [[step(x, i, False, True) for x in states[:n]] for i in range(m)]
    vertical = [[step(x, i, True) for x in states] for i in range(1, m)]
    # The far end is wired. A marked pair scores exactly when the
    # source has disappeared from the frontier and holds the first mark.
    f = [0] + [1]*(n-1) + [int(0 not in x[:m] and x[m] == 0) for x in states[n:]]
    return plain, horizontal, marks, vertical, f


def forward(q, transitions):
    for step in transitions:
        y = q.copy()
        for v, j in zip(q, step):
            y[j] += v
        y[0] = 0
        q = y
    return q


def backward(f, n, horizontal, marks, vertical):
    # f is a terminal payoff on both unmarked and already marked states.
    # g, initially zero, marks just one edge of this horizontal layer.
    g = [0]*n
    for step in reversed(vertical):
        f = [x + (f[j] if j >= 0 else -f[-j]) for x,j in zip(f,step)]
    for step, mark in zip(reversed(horizontal), reversed(marks)):
        g = [x + g[j] + (f[k] if k >= 0 else -f[-k])
             for x,j,k in zip(g,step,mark)]
        f = [x + (f[j] if j >= 0 else -f[-j]) for x,j in zip(f,step)]
    return f, g


def check(m, log=False):
    plain, hor, marks, vert, f = operations(m)
    n = len(plain) + 1
    assert len(plain) == comb(2*m+2,m+1)//(m+2) - comb(2*m,m)//(m+1)
    assert plain[0] == (0,)*m
    q = [0,1] + [0]*(n-2)
    for r in range(1, 15*m+1):
        # The first backward application includes m-1 redundant vertical
        # bonds at the far terminal, giving all counts a common factor.
        f, g = backward(f, n, hor, marks, vert)
        a, b = g[1], f[1]
        assert a > 0 and b > 0
        gap = min((g[i]*b - a*f[i],i) for i in range(2,n))
        assert gap[0] > 0, (m,r,gap[0],plain[gap[1]-1])
        assert a*((1<<m)-1) >= m*b
        if r >= m//2:
            assert m*a >= b
        y = forward(q, hor + vert)
        if min(q[1:]) > 0 and r >= m//2:
            ratios = [Fraction(t,s) for t,s in zip(y[1:],q[1:])]
            delta = (1<<m)*(max(ratios)/min(ratios)-1)
            scale = sum(q) << (2*m-1)
            slack = min(Fraction(gap[0],4*m*scale**2),
                        Fraction(m*a-b,(m*m+1)*scale),
                        Fraction(((1<<m)-1)*a-m*b, (1<<m)*m*scale))
            if log:
                print(r, round(a/b,6), float(slack), float(delta),plain[gap[1]-1])
            if delta < slack:
                print(m, n-1, r, round(a/b,6), 'margin', round(float(slack/delta),2) if delta else 'inf',flush=True)
                return
        q = y
    raise AssertionError('no tail certificate')


if __name__ == '__main__':
    for m in range(2, 1 + (int(sys.argv[1]) if len(sys.argv)>1 else 8)):
        check(m)
