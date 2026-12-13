"""Cross-check the determinant conventions and run in-memory negative controls."""
import sympy as sp
import coverage
from verify import BASES, EXTRA, check_terminal, cols, normal_form, require


def equations(i, rows, zero, nonzero):
    A = sp.eye(4).row_join(sp.Matrix(rows))
    for expressions, truth in [(zero, False), (nonzero, True)]:
        for mask, polynomial in expressions.items():
            require((mask in BASES[i]) == truth, f"incorrect incidence {i}/{mask}")
            D = A[:, cols(mask)].det()
            require(sp.expand(D - polynomial) == 0, f"incorrect polynomial {i}/{mask}")


def check_derivation():
    a, b, c, d, e, f, g, h, u = sp.symbols("a b c d e f g h u")
    equations(72, [[1,1,1,1], [1,a,b,c], [1,d,e,f], [1,g,h,u]],
              {58: 1-d, 92: b-1, 153: f-c, 102: h-g}, {})
    equations(72, [[1,1,1,1], [1,a,1,c], [1,1,e,c], [1,g,g,u]],
              {163: u-c*g, 113: a*e-a*g-e*g+2*g-1, 210: -e*u+e+c*g-c-g+u,
               180: a*u-a-c*g+c+g-u, 232: -a*e+a*c+1-2*c+c*e},
              {60: a-1, 54: g-1, 150: u-1})
    equations(359, [[0,1,1,1], [1,0,1,a], [1,b,0,c], [1,d,e,f]],
              {51: -b+d, 147: -c+f, 85: 1-e, 149: a-f, 102: -d+e, 204: a-1}, {})
    for i in [72, 359]:
        A = normal_form(i)
        for r in range(4):
            for j in range(4,8):
                w = 15 ^ (1 << r) ^ (1 << j)
                require((w in BASES[i]) == bool(A[r,j]), "incorrect zero entry")
    print("Both normal-form derivations match the determinant masks.")


def test_missing_record():
    removed = EXTRA[2].pop(0)
    try:
        try:
            coverage.verify_nine()
        except ValueError as exc:
            require(str(exc) == f"uncovered extension 2, {removed[0]}", str(exc))
            print("Missing ninth-point record detected.")
        else:
            raise ValueError("coverage test failed to detect a missing record")
    finally:
        EXTRA[2].insert(0, removed)


def test_wrong_sign():
    import verify
    q = verify.FORMS[72]
    old = q[0]
    q[0] = tuple(-t for t in old)
    try:
        try:
            check_terminal(72, set(), {})
        except ValueError as exc:
            require(str(exc) == "bad separating form on the two bases", str(exc))
            print("Reversed sign of a separating form detected.")
        else:
            raise ValueError("sign test failed to detect the error")
    finally:
        q[0] = old


if __name__ == "__main__":
    check_derivation()
    test_missing_record()
    test_wrong_sign()
