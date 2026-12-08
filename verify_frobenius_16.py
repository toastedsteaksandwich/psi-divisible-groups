from fractions import Fraction


def unit_fraction_triples(total, lower, upper):
    """Return nondecreasing odd (x,y,z) in (lower, upper) with reciprocal sum total."""
    solutions = []
    first = lower + 1 + (lower % 2)
    last = upper - 1 - (upper % 2)
    for x in range(first, last + 1, 2):
        if Fraction(3, x) < total:
            break
        for y in range(x, last + 1, 2):
            remainder = total - Fraction(1, x) - Fraction(1, y)
            if remainder.numerator == 1:
                z = remainder.denominator
                if y <= z <= last and z % 2:
                    solutions.append((x, y, z))
    return solutions


# These are the three cases left by the Frobenius quotient equation for k=16.
cases = ((33, 165, Fraction(43, 825)),
         (65, 195, Fraction(29, 975)),
         (129, 215, Fraction(59, 3225)))

assert unit_fraction_triples(Fraction(1, 3), 1, 10) == [(9, 9, 9)]
for alpha, beta, total in cases:
    assert not unit_fraction_triples(total, alpha, beta)

print("verified: no C5 hyperplane-orbit equation has a solution")
