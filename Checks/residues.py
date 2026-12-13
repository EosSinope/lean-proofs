"""Maximum multiplicity of a nonzero-digit word in a residue class mod 5^11."""
from array import array


def distribution(n):
    counts = array("H", [1])
    for width in range(1, n + 1):
        q = len(counts)
        inverse_two = (q + 1) // 2
        updated = array("H")
        for t in range(q):
            # For 10*x+d = 5*t+r modulo 5*q, the units digit is r or r+5.
            # When r is zero, only 5 is allowed.
            a = counts[t * inverse_two % q]
            b = counts[(t - 1) * inverse_two % q]
            updated.extend((b, a + b, a + b, a + b, a + b))
        if sum(updated) != 9**width:
            raise ArithmeticError("Incorrect word count")
        counts = updated
    return counts


if __name__ == "__main__":
    table = distribution(11)
    maximum = max(table)
    print(len(table), "residues, maximum multiplicity", maximum)
    if maximum != 976:
        raise ArithmeticError("Unexpected multiplicity")
