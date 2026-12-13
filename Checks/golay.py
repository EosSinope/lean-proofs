"""Independent finite checks for the Golay gate bound. Python 3, no dependencies."""
from collections import Counter
from itertools import product

def require(test):
    if not test:
        raise ArithmeticError("certificate mismatch")

def cyclic_codes():
    g = sum(1 << i for i in (0, 2, 4, 5, 6, 10, 11))
    rows = [g << j for j in range(12)]
    code = [0]
    for r in rows:
        code.extend([w ^ r for w in code])
    dual = [w for w in code if all((w & r).bit_count() % 2 == 0 for r in rows)]
    require(len(set(code)) == 4096 and len(set(dual)) == 2048)
    require(min(w.bit_count() for w in code if w) == 7)
    require(min(w.bit_count() for w in dual if w) == 8)
    for name,words in (("C",code),("dual",dual)):
        print(name, sorted(Counter(w.bit_count() for w in words).items()))
    # k supported positions and d independent binary words give at most k 2^(d-1)
    # total ones across the subspace. This rules out the next larger dimension.
    def max_dimension(k, distance):
        return max([0] + [d for d in range(1, k+1)
                          if ((1 << d)-1)*distance <= k*(1 << (d-1))])
    ent = [k-max_dimension(k,7)-max_dimension(k,8) for k in range(12)]
    require(all(e >= min(6,k) for k,e in enumerate(ent)))
    print("minimum log2 Schmidt rank by smaller side", ent)

def local_inequality():
    n = 0
    for a,b,c in product(range(3), repeat=3):
        s = a+b+c
        if s > 3:
            continue
        outgoing = sum(max(s-w-1,0) for w in (a,b,c))
        for x,y,z in product(range(4),repeat=3):
            if s+max(x,y,z)>4 or s+max(x+y,y+z,z+x)>5:
                continue
            incoming = sum(max(r-1,0) for r in (x,y,z))
            require(3*s + incoming <= 6 + outgoing)
            n += 1
    print("local load configurations checked", n)
    # Each marked edge has two ends. There are 2m-23 trivalent vertices
    # before stripping the 23 terminal vertices in the circuit construction.
    require(min(m for m in range(100) if 46 <= 2*(2*m-46)) == 35)

def multigraph_cases():
    # A and B have two parallel edges e,f and one other port each (weights a,b).
    # All marks on the internal edges and on both outside arms fit behind cut 2.
    for e,f,a,b in product(range(3),repeat=4):
        if e+f+a+b>2:
            continue
        sa,sb=e+f+a,e+f+b
        require(sa+sb-e<=4 and sa+sb-f<=4)
        require(2*sa+sb-e-f<=5 and sa+2*sb-e-f<=5)
    # Distinct endpoints: extra edges in an induced pair/triple
    # cost two external cut bonds and add at most two repeated marks each.
    for vertices in (1,2,3):
        for extra in range((vertices+2)//2+1):
            cut=vertices+2-2*extra
            for edges in product(range(3),repeat=extra):
                require(cut+sum(edges)<=vertices+2)
    print("parallel and surplus edge cases passed")


if __name__ == "__main__":
    cyclic_codes()
    local_inequality()
    multigraph_cases()
