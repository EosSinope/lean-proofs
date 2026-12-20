"""Audit small cases without a marked transfer or contact identity."""
from bias import operations, backward, forward
from itertools import product


def all_wires(m):
    # Independent unrestricted strings followed by the four-index test.
    from itertools import combinations
    for u in product(range(m+1), repeat=m):
        if 0 not in u:
            continue
        v = (0,) + u
        if list(dict.fromkeys(v)) != list(range(max(v)+1)):
            continue
        if any(v[a] == v[c] != v[b] == v[d]
               for a,b,c,d in combinations(range(m+1), 4)):
            continue
        yield u


def brute(u, r):
    # Contract the initial wiring and the far terminal, then use deletion.
    m = len(u)
    cols = [u] + [tuple(range(m*x, m*x+m)) for x in range(1,r)] + [(-1,)*m]
    edges = [(v,w) for a,b in zip(cols,cols[1:]) for v,w in zip(a,b)]
    edges += [(v,w) for a in cols[1:-1] for v,w in zip(a,a[1:])]
    def reach(bits):
        seen = {0}
        while True:
            size = len(seen)
            for i,(v,w) in enumerate(edges):
                if bits >> i & 1 and (v in seen or w in seen):
                    seen.update((v,w))
            if size == len(seen):
                return seen
    p = g = 0
    for bits in range(1 << len(edges)):
        if -1 not in reach(bits):
            continue
        p += 1
        for i in range(m):
            if bits >> i & 1:
                s = reach(bits ^ (1 << i))
                if -1 not in s:
                    assert (edges[i][0] in s) != (edges[i][1] in s)
                    g += 1 if edges[i][0] in s else -1
    return p, g, 1 << len(edges)


def audit():
    from transfer import transfer
    checks = configs = cuts = 0
    for m in range(2,8):
        plain, hor, mark, vert, f = operations(m)
        if m <= 6:
            assert set(plain) == set(all_wires(m))
        q = [0,1] + [0]*(len(plain)-1)
        bank = []
        for r in range(1, max(m,4)+1):
            f,g = backward(f,len(q),hor,mark,vert)
            bank.append((q,f[:len(q)],g))
            q = forward(q,hor+vert)
            if r <= {2:4,3:3,4:2,5:2,6:1,7:1}[m]:
                for i,u in enumerate(plain,1):
                    p0,g0,n = brute(u,r)
                    assert (p0 << (m-1),g0 << (m-1)) == (f[i],g[i])
                    checks += 1
                    configs += n
        for w,c,p,q in transfer(m-1,len(bank)):
            total = 0
            for j in range(w):
                weights = bank[j][0]
                _,den,num = bank[w-j-1]
                assert sum(a*b for a,b in zip(weights,den)) == c << (m-1)
                total += sum(a*b for a,b in zip(weights,num))
                cuts += 1
            assert total == (p-q) << (m-1)
    print(checks, "wired tests,", configs, "configurations,", cuts, "cut checks")



def boundary_audit():
    # Entirely arbitrary wirings, including nonplanar ones.
    def partitions_on(n, t=(0,)):
        if len(t) == n:
            yield t
            return
        for b in range(max(t)+2):
            yield from partitions_on(n,t+(b,))

    trials = cases = negatives = 0
    for m in range(1,5):
        for left in partitions_on(m):
            for anchor in partitions_on(m+1):
                right = anchor[1:]
                if 0 not in right:
                    continue
                edges = [(0,x+1) for x in left] + [
                    (x+1, 2*m+1 if y == 0 else m+y) for x,y in zip(left,right)]
                def reach(bits):
                    s = {0}
                    while True:
                        n = len(s)
                        for i,(x,y) in enumerate(edges):
                            if bits >> i & 1 and (x in s or y in s):
                                s.update((x,y))
                        if n == len(s):
                            return s
                t = 2*m+1
                a = east = west = 0
                for mask in range(1 << (2*m)):
                    trials += 1
                    if t not in reach(mask):
                        continue
                    for i,(x,y) in enumerate(edges):
                        if not mask >> i & 1:
                            continue
                        q = reach(mask ^ (1 << i))
                        if t in q:
                            continue
                        assert (x in q) != (y in q)
                        if i < m:
                            assert x in q
                            a += 1
                        elif x in q:
                            east += 1
                        else:
                            west += 1
                assert east >= 3*west and east >= a + west and a > 0
                cases += 1
                negatives += int(west > 0)
    assert negatives
    print(cases, "wiring pairs,", trials, "configurations,", negatives, "pairs with losses")


if __name__ == "__main__":
    boundary_audit()
    audit()
