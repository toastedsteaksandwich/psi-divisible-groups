"""Exact arithmetic residue for the symbolic A5 quotient obstruction."""

from fractions import Fraction


def master_s(a, d):
    denominator = 5 * d + 6 * a - a * d
    return None if denominator <= 0 else Fraction(10 * a * d, denominator)


# For a > 5: d=3 and d=5 reduce to divisor equations; a,d>=7 is bounded by
# (a-5)(d-6)<30.  This is the complete finite residue, not a search cutoff.
finite = set()
for divisor in (2, 10, 50):
    a = divisor - 5
    if a > 5 and a % 2:
        s = master_s(a, 3)
        if s.denominator == 1 and s.numerator % 2:
            finite.add((a, 3, s.numerator))
for divisor in (2, 10, 50, 250, 1250):
    a = divisor - 25
    if a > 5 and a % 2:
        s = master_s(a, 5)
        if s.denominator == 1 and s.numerator % 2:
            finite.add((a, 5, s.numerator))
for a in range(7, 35, 2):
    for d in range(7, 37, 2):
        if (a - 5) * (d - 6) >= 30:
            continue
        s = master_s(a, d)
        if s.denominator == 1 and s.numerator % 2:
            finite.add((a, d, s.numerator))

assert sorted(finite) == [
    (9, 9, 45), (9, 11, 99), (9, 13, 585), (13, 9, 195),
    (21, 7, 105), (25, 5, 25), (25, 7, 175), (33, 7, 1155),
    (45, 3, 9), (225, 5, 45), (1225, 5, 49),
]


def local_survivors(a, d, s):
    survivors = []
    for x5 in range(d + 2, (6 * a) // (a - 5) + 2, 2):
        if Fraction(x5) >= Fraction(6 * a, a - 5):
            continue
        reciprocal_x3 = Fraction(5, a) - 1 + Fraction(6, x5)
        if reciprocal_x3 <= 0:
            continue
        x3 = Fraction(10) / reciprocal_x3
        if x3.denominator != 1 or x3.numerator % 2 == 0 or x3 <= max(a, s):
            continue
        reciprocal_x2 = Fraction(6, d) - 1 + Fraction(10, x3)
        if reciprocal_x2 <= 0:
            continue
        x2 = Fraction(15) / reciprocal_x2
        if x2.denominator != 1 or x2.numerator % 2 == 0 or x2 <= max(a, d, s):
            continue
        survivors.append((x2, x3, x5))
    return survivors


assert all(not local_survivors(*triple) for triple in finite)

# In the a=5 family, d=3r and s=5r.  Positivity and integrality leave only
# (r,k)=(1,3),(1,13),(3,5), where x5=3k and x3=5k.
family_candidates = [(1, 3), (1, 13), (3, 5)]
for r, k in family_candidates:
    reciprocal_x2 = Fraction(2, r) + Fraction(2, k) - 1
    assert reciprocal_x2 > 0
    x2 = Fraction(15) / reciprocal_x2
    assert x2.denominator == 1 and x2.numerator % 2
    reciprocal_beta = Fraction(2, r) + Fraction(6, k) - 2
    if reciprocal_beta > 0:
        beta = Fraction(30) / reciprocal_beta
        assert beta == 5 * k  # Violates beta > x3.
    else:
        assert (r, k) == (3, 5)

print("verified: the symbolic A5 quotient residue has no solution")
