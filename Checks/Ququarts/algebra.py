"""Exact necessary conditions for representability of determinant supports over C."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from math import gcd, prod
import sympy as sp


@lru_cache(None)
def minors(n):
    """Expand nontrivial minors of [I | X] as signed matchings in X."""
    result = []
    for size in (2, 3, 4):
        for rows in combinations(range(4), size):
            deleted = sum(1 << i for i in rows)
            for cols in combinations(range(4, n), size):
                w = (15 ^ deleted) | sum(1 << j for j in cols)
                terms = []
                for p in permutations(cols):
                    inversions = sum(a > b for a, b in combinations(p, 2))
                    terms.append((tuple(zip(rows, p)), (-1)**inversions))
                result.append((w, terms))
    return result


def normalized_entries(m, n):
    """Use row and column scaling to set a spanning forest of entries to 1."""
    component = list(range(n))
    free = 0
    entries = {}
    for i in range(4):
        for j in range(4, n):
            if (15 ^ (1 << i) ^ (1 << j)) not in m:
                continue
            if component[i] == component[j]:
                entries[i, j] = free
                free += 1
            else:
                entries[i, j] = -1
                a, b = component[i], component[j]
                component = [a if x == b else x for x in component]
    return entries, free


def normalize(d):
    """Divide a Laurent polynomial by a nonzero monomial and rational scalar."""
    terms = sorted((p, a) for p, a in d.items() if a)
    if not terms:
        return ()
    low = tuple(map(min, zip(*(p for p, _ in terms))))
    scale = gcd(*(a for _, a in terms))
    if terms[0][1] < 0:
        scale = -scale
    return tuple((tuple(x - y for x, y in zip(p, low)), a // scale) for p, a in terms)


def equations(m, n):
    entries, free = normalized_entries(m, n)
    zeros, units = set(), set()
    for w, expansion in minors(n):
        d = defaultdict(int)
        for matching, sign in expansion:
            if any(edge not in entries for edge in matching):
                continue
            powers = [0] * free
            for edge in matching:
                variable = entries[edge]
                if variable >= 0:
                    powers[variable] += 1
            d[tuple(powers)] += sign
        h = normalize(d)
        if w in m:
            if not h:
                return None
            if len(h) > 1:
                units.add(h)
        elif h:
            zeros.add(h)
    while True:
        if any(len(g) == 1 for g in zeros) or zeros & units or () in units:
            return None
        rule = None
        for g in sorted(zeros):
            if len(g) != 2:
                continue
            (p, a), (q, b) = g
            if abs(a) != abs(b):
                continue
            for i, (x, y) in enumerate(zip(p, q)):
                if abs(x-y) == 1:
                    # X_i = (-b/a) times a monomial in the other variables.
                    # The correction exponent on X_i itself must equal -1.
                    rule = (i, -b // a, tuple((v-u)*(x-y) for u, v in zip(p, q)))
                    break
            if rule:
                break
        if rule is None:
            return zeros, units
        i, sign, correction = rule

        def substitute(g):
            d = defaultdict(int)
            for powers, a in g:
                k = powers[i]
                exp = tuple(u + k*v for u, v in zip(powers, correction))
                d[exp] += a * sign**k
            return normalize(d)

        zeros = {substitute(g) for g in zeros} - {()}
        units = {substitute(g) for g in units if len(g) > 1}


def possible(m, n, strong=False):
    result = equations(m, n)
    if result is None:
        return False
    zeros, units = result
    if not strong or not zeros:
        return True
    active = sorted({i for g in zeros for p, _ in g for i, v in enumerate(p) if v})
    variables = sp.symbols("x:" + str(len(active)))

    def poly(g):
        return sum(sp.Integer(a) * prod(x**p[i] for i, x in zip(active, variables) if p[i]) for p, a in g)

    vanish = [poly(g) for g in sorted(zeros)]
    nonzero = set(variables)
    for h in units:
        # Dropping the unused constraints weakens only the test.
        if all(not e or i in active for p, _ in h for i, e in enumerate(p)):
            nonzero.add(poly(h))
    # Every equation added below follows by exact division by a known unit.
    # A pass only means this necessary test has found no contradiction.
    for _ in range(4):
        basis = sp.groebner(vanish, *variables, domain=sp.QQ, order="grevlex")
        if basis.contains(sp.S.One) or any(basis.contains(f) for f in nonzero):
            return False
        more = []
        for g in basis.polys:
            h = g.as_expr()
            for u in sorted(nonzero, key=sp.default_sort_key):
                if not u.free_symbols or not u.free_symbols <= h.free_symbols:
                    continue
                q, r = sp.div(h, u, *variables, domain=sp.QQ)
                if r == 0:
                    more.append(q)
                    break
        if not more:
            break
        vanish.extend(more)
    return True
