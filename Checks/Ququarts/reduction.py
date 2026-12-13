"""Finite elimination by basis changes and the frame covariance identity."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from coverage import (BASES, EXTRA, PAIRS, TRIPLES, FOURS, SOLVER, bits, subsets,
                      permutations8, relabel, require, Solver)
from algebra import possible


def count(live):
    return len(live), sum(len(js) for js in live.values())


def incidence(m, n):
    """Pairs of determinant functionals with precisely one joint nonzero column."""
    nonzero = {}
    for t in subsets((1 << n) - 1, 3):
        above = sum(v for v in bits((1 << n)-1) if not v & t and (v | t) in m)
        if above:
            nonzero[above] = t
    return [(nonzero[a], nonzero[b]) for a, b in combinations(nonzero, 2)
            if (a & b).bit_count() == 1]


def add_one(i, j):
    return BASES[i] | {256 | t for t in EXTRA[i][j][1]}


def add_two(i, j, k, joint):
    return (add_one(i, j) | {512 | t for t in EXTRA[i][k][1]}
            | {768 | t for t in PAIRS if joint & (1 << t)})


def changes():
    """For each nine-set list all ways to change the distinguished basis by one ray."""
    # The key is the incidence bit string of vanishing four-minors.
    index = {}
    zeros = [[w for w in FOURS if w not in m] for m in BASES]
    for p in permutations8():
        image = {w: 1 << relabel(p, w) for w in FOURS}
        inverse = tuple(1 << p.index(1 << i) for i in range(8))
        for i, missing in enumerate(zeros):
            key = sum(image[t] for t in missing)
            old = index.setdefault(key, (i, inverse))
            require(old[0] == i, "two labels in one orbit")
    lookup = [{item: j for j, item in enumerate(ex)} for ex in EXTRA]
    moves = {}
    for i, extensions in enumerate(EXTRA):
        for j, (color, e) in enumerate(extensions):
            group = (15, 240)[color]
            ways = []
            for x in bits(group):
                if group ^ x not in e:
                    continue
                lost = sum(1 << w for w in FOURS
                           if (w ^ x not in e if w & x else w not in BASES[i]))
                k, p = index[lost]
                # The displaced old point becomes the new extra point.
                back = frozenset(relabel(p, t) for t in TRIPLES
                                 if (t in e if t & x else (t | x) in BASES[i]))
                new_color = color ^ int(p[0] >= 16)
                h = lookup[k][new_color, back]
                ways.append((x, k, h, p))
            require(len(ways) >= 2, "extra point parallel to a basis ray")
            moves[i, j] = ways
    return moves


def basic_closure(live, moves):
    """Discard a ray if any alternative description of the same nine points fails."""
    while True:
        smaller = {}
        for i, js in live.items():
            kept = {j for j in js if all(h in live.get(k, ())
                                        for _, k, h, _ in moves[i, j])}
            if all(any(a in EXTRA[i][j][1] and b in EXTRA[i][j][1] for j in kept)
                   for a, b in incidence(BASES[i], 8)):
                smaller[i] = kept
        if smaller == live:
            return live
        live = smaller


def two_point_options(live, moves):
    """Lift two one-point descriptions to every still possible common ten-set.
    The only unknowns are the 28 determinants using both new points.
    A swap of one point into slot x fixes the 21 entries avoiding x.
    """
    @lru_cache(None)
    def extensions_after_swap(x, k, p):
        options = defaultdict(list)
        for h in live[k]:
            color, e = EXTRA[k][h]
            old = frozenset(t for t in TRIPLES if not t & x and relabel(p, t) in e)
            joint = sum(1 << t for t in PAIRS if not t & x and relabel(p, t | x) in e)
            options[color ^ int(p[0] >= 16), old].append((joint, k, h))
        return options

    result = {}
    for i, js in live.items():
        for j, l in combinations_with_replacement(sorted(js), 2):
            constraints = []
            for chosen, other in ((j, l), (l, j)):
                color, e = EXTRA[i][other]
                for x, k, _, p in moves[i, chosen]:
                    old = frozenset(t for t in e if not t & x)
                    options = extensions_after_swap(x, k, p).get((color, old), [])
                    known = sum(1 << t for t in PAIRS if not t & x)
                    constraints.append((known, options))
            fixed = 0
            states = [(0, frozenset())]
            for mask, options in sorted(constraints, key=lambda x: len(x[1])):
                states = [(u | v, deps | {(k, h)}) for u, deps in states for v, k, h in options
                          if not ((u ^ v) & fixed & mask)]
                if not states:
                    break
                fixed |= mask
            for t in PAIRS:
                if not fixed & (1 << t):
                    states += [(v | (1 << t), deps) for v, deps in states]
            # Nonparallel new rays extend to a basis using two old rays.
            choices = [(v, deps) for v, deps in states if v]
            if choices:
                result[i, j, l] = result[i, l, j] = choices
    return result


def refine(live, moves, pairs):
    """Necessary clauses only. Variables mean 'some ray of this type is present'."""
    while True:
        smaller = {}
        for i, js in live.items():
            safe = {j for j in js if all(h in live.get(k, ())
                                         for _, k, h, _ in moves[i, j])}
            clauses = [[j+1 for j in safe if a in EXTRA[i][j][1] and b in EXTRA[i][j][1]]
                       for a, b in incidence(BASES[i], 8)]
            for j in safe:
                needs = incidence(add_one(i, j), 9)
                allowed = {r: set() for r in needs}
                for l in safe:
                    joint = [v for v, deps in pairs.get((i, j, l), ())
                             if all(h in live.get(k, ()) for k, h in deps)]
                    if not joint:
                        if l != j:
                            clauses.append([-j-1, -l-1])
                        continue
                    e = EXTRA[i][l][1]
                    for a, b in needs:
                        if any(not (t & 256) and t not in e for t in (a, b)):
                            continue
                        tests = [1 << (t ^ 256) for t in (a, b) if t & 256]
                        if any(all(v & bit for bit in tests) for v in joint):
                            allowed[a, b].add(l+1)
                for hits in allowed.values():
                    clauses.append([-j-1] + sorted(hits))
            with Solver(name=SOLVER, bootstrap_with=clauses) as solver:
                if solver.solve() is False:
                    continue
                kept = {j for j in safe if solver.solve(assumptions=[j+1]) is not False}
                smaller[i] = kept
        if smaller == live:
            return live
        live = smaller


def filter_pairs(live, pairs, strong):
    valid = {}
    for (i, j, l), choices in pairs.items():
        if j > l or j not in live.get(i, ()) or l not in live[i]:
            continue
        kept = []
        for v, deps in choices:
            if all(h in live.get(k, ()) for k, h in deps) and possible(add_two(i, j, l, v), 10, strong):
                kept.append((v, deps))
        if kept:
            valid[i, j, l] = valid[i, l, j] = kept
    return valid


def reduce_cases():
    moves = changes()
    live = {i: set(range(len(EXTRA[i]))) for i, m in enumerate(BASES) if possible(m, 8)}
    live = basic_closure(live, moves)
    print("After eight-point tests and basis changes", count(live), flush=True)
    live = {i: {j for j in js if possible(add_one(i, j), 9)} for i, js in live.items()}
    live = basic_closure(live, moves)
    print("After nine-point tests", count(live), flush=True)
    pairs = two_point_options(live, moves)
    live = refine(live, moves, pairs)
    print("After joint constraints", count(live), flush=True)
    for strong in [False, True]:
        if strong:
            live = {i: {j for j in js if possible(add_one(i, j), 9, True)}
                    for i, js in live.items() if possible(BASES[i], 8, True)}
            live = refine(live, moves, pairs)
        pairs = filter_pairs(live, pairs, strong)
        live = refine(live, moves, pairs)
        print("After algebraic tests", count(live), flush=True)
    return live, moves, pairs
