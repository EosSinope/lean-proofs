"""Coverage check of eight- and nine-point determinant supports over any field.
No support in the data file is presumed realizable. Extra candidates are harmless.
"""
from itertools import combinations, permutations, product
from functools import lru_cache
from pathlib import Path
import json
import os
from pysat.solvers import Solver

DATA = json.loads(Path(__file__).with_name("supports.json").read_text())
SOLVER = os.environ.get("QUART_SOLVER", "g42")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def bits(mask):
    return [1 << i for i in range(mask.bit_length()) if (mask >> i) & 1]


@lru_cache(None)
def subsets(mask, k):
    return tuple(sum(c) for c in combinations(bits(mask), k))


TRIPLES = subsets(255, 3)
FOURS = subsets(255, 4)
PAIRS = subsets(255, 2)
BASES = [frozenset(row[0]) for row in DATA]
EXTRA = [[(color, frozenset(values)) for color in (0, 1)
          for values in row[1 + color]] for row in DATA]


def permutations8():
    for left in permutations(bits(15)):
        for right in permutations(bits(240)):
            yield left + right
            yield right + left


def relabel(p, w):
    return sum(p[i] for i in range(8) if w & (1 << i))


def formula(n):
    """Variable W is true exactly when the four-bit mask W denotes a basis."""
    all_points = (1 << n) - 1
    bases = subsets(all_points, 4)
    solver = Solver(name=SOLVER)
    add = solver.add_clause
    add([15])
    add([240])
    red = all_points ^ 240
    blue = 240
    for pair in subsets(all_points, 2):
        add([w for w in bases if (w & pair) == pair])
    for a, b in product(subsets(red, 2), subsets(blue, 2)):
        add([w for w in bases if (w & (a | b)).bit_count() >= 3])
    for four in subsets(red, 4):
        for p in permutations(bits(blue)):
            add([-sum(c) for c in product(*zip(bits(four), p))])

    # The symmetric basis-exchange axiom follows by a Laplace expansion.
    # Encode reverse implications only: an auxiliary witness must be valid.
    aux = 1 << n
    witnesses = {}
    for u in bases:
        for v in bases:
            if (u & v).bit_count() >= 3:
                continue
            for x in bits(u & ~v):
                clause = [-u, -v]
                for y in bits(v & ~u):
                    pair = tuple(sorted((u ^ x ^ y, v ^ x ^ y)))
                    if pair not in witnesses:
                        witnesses[pair] = aux
                        for term in pair:
                            add([-aux, term])
                        aux += 1
                    clause.append(witnesses[pair])
                add(clause)
    return solver, aux


def verify_eight():
    solver, _ = formula(8)
    # A lexicographically minimal row-major 4x4 binary matrix has both
    # rows and columns in ascending order. Forbid adjacent inversions by truth table.
    matrix = [[15 ^ a ^ b for b in bits(240)] for a in bits(15)]
    for lines in (matrix, list(zip(*matrix))):
        for left, right in zip(lines, lines[1:]):
            for x, y in combinations(range(16), 2):
                block = []
                for row, number in ((left, y), (right, x)):
                    block.extend(-w if number & (8 >> j) else w for j, w in enumerate(row))
                solver.add_clause(block)

    def sorted_support(S):
        for lines in (matrix, list(zip(*matrix))):
            words = [tuple(w in S for w in row) for row in lines]
            if words != sorted(words):
                return False
        return True

    seen = set()
    for p in permutations8():
        permute = {w: relabel(p, w) for w in FOURS}
        for m in BASES:
            z = frozenset(permute[x] for x in m)
            if sorted_support(z) and z not in seen:
                seen.add(z)
                solver.add_clause([-w if w in z else w for w in FOURS])
    require(solver.solve() is False, "uncovered pair of bases")
    solver.delete()
    print("Eight-point coverage verified.", len(seen), "sorted labelled supports blocked.")


def swap(t):
    return (t >> 4) | ((t & 15) << 4)


def verify_nine():
    solver, guard = formula(9)
    for i, m in enumerate(BASES):
        for color in (0, 1):
            # The ninth element is given color zero in the solver.
            ren = swap if color else lambda t: t
            core = {ren(t) for t in m}
            for c, e in EXTRA[i]:
                if color == c:
                    ext = {ren(t) for t in e}
                    solver.add_clause([-guard] + [-(256 | t) if t in ext else 256 | t for t in TRIPLES])
            fixed = [t if t in core else -t for t in FOURS]
            require(solver.solve(assumptions=fixed + [guard]) is False, f"uncovered extension {i}, {color}")
            solver.add_clause([-guard])
            guard += 1
    solver.delete()
    print("Nine-point coverage verified.", sum(map(len, EXTRA)), "extension records.")


def verify():
    require(all(len(row) == 3 for row in DATA), "incorrect record")
    for i, m in enumerate(BASES):
        require({15, 240} <= m <= set(FOURS), f"bad base mask in {i}")
        require(all(e <= set(TRIPLES) for _, e in EXTRA[i]), "bad extension mask")
        require(len(set(EXTRA[i])) == len(EXTRA[i]), "duplicate extension")
    print("Coverage solver", SOLVER, flush=True)
    verify_eight()
    verify_nine()


if __name__ == "__main__":
    verify()
