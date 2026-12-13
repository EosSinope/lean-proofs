"""Exact final Hermitian separation tests. The two normal forms are proved in Proof.md."""
from itertools import combinations
import sympy as sp
from coverage import BASES, EXTRA, FOURS, TRIPLES, require
from reduction import incidence, reduce_cases, refine
import coverage


def normal_form(i):
    if i == 72:
        z = -sp.Rational(1, 2)
        b = sp.Matrix([[1, 1, 1, 1], [1, -2, 1, z],
                       [1, 1, -2, z], [1, z, z, z*z]])
    elif i == 359:
        b = sp.Matrix([[0, 1, 1, 1], [1, 0, 1, 1],
                       [1, 1, 0, 1], [1, 1, 1, 1]])
    else:
        raise ValueError("unrecognized terminal case")
    return sp.eye(4).row_join(b)


# Diagonal zero. Off-diagonal entries in order 01, 02, 03, 12, 13, 23.
FORMS = {
    72: [(-1, 2, 0, 1, -2, 0), (0, -1, -4, 1, 0, -2),
         (0, 1, 0, 1, -2, 0), (0, 1, 0, 1, 0, -2),
         (1, 0, 0, 0, -2, -2), (1, 0, 0, 1, -2, 0),
         (1, 0, 0, 1, 0, -2), (1, 1, -2, 0, 0, 0),
         (2, -1, 0, 1, 0, -2)],
    359: [(-1, 0, 0, 0, 0, 0), (0, 0, -1, 0, 0, 0),
          (0, 0, 0, 0, -1, 0), (0, 0, 0, 0, 0, -1)]
}


def cols(w):
    return [k for k in range(8) if w & (1 << k)]


def possible_spaces(i, js, A):
    # A zero determinant with the extra column gives one linear equation.
    # Its nullspace can be larger than the admissible set, which is safe here.
    normals = {}
    for t in TRIPLES:
        B = A[:, cols(t)]
        normals[t] = sp.Matrix([[(-1)**k * B[[r for r in range(4) if r != k], :].det()
                                 for k in range(4)]])
    spaces = {}
    for j in js:
        _, e = EXTRA[i][j]
        rows = [normals[t] for t in TRIPLES if t not in e]
        equations = sp.Matrix.vstack(*rows) if rows else sp.zeros(0, 4)
        basis = equations.nullspace()
        if basis:
            spaces[j] = sp.Matrix.hstack(*basis)
    return spaces


def psd(H):
    for k in range(1, H.rows + 1):
        for S in combinations(range(H.rows), k):
            if H.extract(S, S).det() < 0:
                return False
    return True


def check_terminal(i, js, pairs):
    A = normal_form(i)
    require(frozenset(w for w in FOURS if A[:, cols(w)].det() != 0) == BASES[i],
            "normal form has wrong support")
    spaces = possible_spaces(i, js, A)
    masks = []
    for coefficients in FORMS[i]:
        Q = sp.zeros(4)
        for (u, v), a in zip(combinations(range(4), 2), coefficients):
            Q[u, v] = Q[v, u] = a
        signs = [(-1)**(j//4) * (A[:, j].T * Q * A[:, j])[0] for j in range(8)]
        require(min(signs) >= 0 and max(signs) > 0, "bad separating form on the two bases")
        masks.append({j for j, L in spaces.items() if psd((-1)**EXTRA[i][j][0] * L.T * Q * L)})
    demands = [{j for j in spaces if a in EXTRA[i][j][1] and b in EXTRA[i][j][1]}
               for a, b in incidence(BASES[i], 8)]
    # Visit every clique, including nonmaximal cliques. A set of actually
    # occurring types must be a clique and must hit every demand.
    def visit(selected, candidates):
        total = 0
        if all(selected & D for D in demands):
            require(any(selected <= good for good in masks),
                    f"unseparated combination in {i}: {selected}")
            total = 1
        for pos, j in enumerate(candidates):
            others = [l for l in candidates[pos+1:] if (i, j, l) in pairs]
            total += visit(selected | {j}, others)
        return total
    tested = visit(set(), sorted(spaces))
    print("Terminal", i, "feasible-support cliques separated", tested, flush=True)


def finish(live, moves, pairs):
    for i in FORMS:
        if i in live:
            check_terminal(i, live[i], pairs)
    residual = refine({i: js for i, js in live.items() if i not in FORMS}, moves, pairs)
    require(not residual, f"unresolved types: {sorted(residual)}")
    print("No surviving support. All verification checks passed.")


if __name__ == "__main__":
    coverage.verify()
    finish(*reduce_cases())
