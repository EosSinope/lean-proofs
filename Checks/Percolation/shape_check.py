from fractions import Fraction
from math import comb


def count(w, h, j):
    m = h + 1
    n = m * w

    # Sum 2^j times compatible orientations over j-subsets
    # For no vertical paths, use inclusion-exclusion over complete rows
    # For a full vertical graph, use exclusion over columns with no right arrow
    def coefficient(k, b):
        # require k arrows east and b arrows west
        if n - b < j:
            return 0
        return sum(
            comb(k, t) * comb(n - k - b, j - t) * (1 << (n - k - b + t))
            for t in range(max(0, j - (n - k - b)), min(k, j) + 1)
        )

    lo = sum(
        (-1) ** (u - 1) * comb(m, u) * coefficient(w * u, 0) for u in range(1, m + 1)
    )
    hi = sum((-1) ** v * comb(w, v) * coefficient(0, m * v) for v in range(w + 1))
    return Fraction(lo + hi, comb(n, j))


def two_pin_gap(n):
    m = n + 1
    p = Fraction(1, 2**n)
    q = p / 2
    R, C = 1 - p, 1 - q
    s, t = Fraction(n - 1, m * n - 1), Fraction(m - 1, m * n - 1)
    z = 1 - R**m + C**n
    first = p * R ** (m - 1) + q * C ** (n - 1)
    second = (
        s * p * R ** (m - 1)
        - (1 - s) * p * p * R ** (m - 2)
        - t * q * C ** (n - 1)
        + (1 - t) * q * q * C ** (n - 2)
    )
    return second / z - (first / z) ** 2


if __name__ == "__main__":
    for n in range(2, 31):
        a, b, c = [count(n, n, i) for i in range(3)]
        gap = two_pin_gap(n)
        assert gap == c / a - (b / a) ** 2
        assert (gap > 0) == (n >= 6)
        print(n, float(gap), float(n * (2**n) * gap))
