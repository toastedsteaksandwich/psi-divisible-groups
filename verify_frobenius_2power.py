from fractions import Fraction
from itertools import combinations_with_replacement
from math import gcd


def unit_fraction_triples(total, lower, upper):
    """Nondecreasing odd (x,y,z) in (lower, upper) with reciprocal sum total."""
    numerator, denominator = total.numerator, total.denominator
    first = lower + 1 + lower % 2
    last = upper - 1 - upper % 2
    solutions = []
    for x in range(first, min(last, 3 * denominator // numerator) + 1, 2):
        remainder_numerator = numerator * x - denominator
        if remainder_numerator <= 0:
            continue
        last_y = min(last, 2 * denominator * x // remainder_numerator)
        for y in range(x, last_y + 1, 2):
            z_denominator = numerator * x * y - denominator * (x + y)
            if z_denominator <= 0:
                continue
            z_numerator = denominator * x * y
            if z_numerator % z_denominator == 0:
                z = z_numerator // z_denominator
                if y <= z <= last and z % 2:
                    solutions.append((x, y, z))
    return solutions


def local_pairs(alpha, beta, complement, kernel):
    """Odd (gamma,eta) solving 1/gamma-1/eta=kernel/complement-kernel/beta."""
    numerator = kernel * (beta - complement)
    denominator = complement * beta
    common = gcd(numerator, denominator)
    numerator //= common
    denominator //= common
    pairs = []
    last_gamma = min(complement - 2, (denominator - 1) // numerator)
    for gamma in range(3, last_gamma + 1, 2):
        eta_denominator = denominator - numerator * gamma
        eta_numerator = gamma * denominator
        if eta_numerator % eta_denominator == 0:
            eta = eta_numerator // eta_denominator
            if alpha < eta < beta and gamma < eta and eta % 2:
                pairs.append((gamma, eta))
    return pairs


def quotient_parameters(kernel):
    """The (alpha,lambda,beta) allowed by the 2-power parametrization."""
    solutions = []
    for h in range(1, (kernel - 1) // 3 + 1, 2):
        complement = kernel - h
        for divisor in range(3, complement, 2):
            if complement * complement % divisor or divisor % (2 * h) != 1:
                continue
            a = (divisor - 1) // h
            if (a + 1) * h >= kernel - 1:
                continue
            alpha = 1 + kernel * a
            beta = complement + a * complement * complement // divisor
            solutions.append((alpha, complement, beta))
    return solutions


k16 = ((33, 165, Fraction(43, 825)),
       (65, 195, Fraction(29, 975)),
       (129, 215, Fraction(59, 3225)))
k64 = ((129, 2709), (385, 3465), (513, 3591),
       (1281, 3843), (1665, 3885), (3073, 3951))

assert quotient_parameters(16) == [(33, 15, 165), (65, 15, 195), (129, 15, 215)]
assert quotient_parameters(32) == []
assert quotient_parameters(64) == [(a, 63, b) for a, b in k64]
assert quotient_parameters(128) == [(1025, 125, 5125), (1025, 123, 3075)]

# A sanity check followed by the three C5 orbit equations for the k=16 case.
assert unit_fraction_triples(Fraction(1, 3), 1, 10) == [(9, 9, 9)]
for alpha, beta, total in k16:
    assert not unit_fraction_triples(total, alpha, beta)

# The invariant-subspace equations for complements C3 and C7 when k=64.
assert [local_pairs(a, b, 63, 4) for a, b in k64] == [
    [(15, 215)], [], [], [], [], []]
assert [local_pairs(a, b, 63, 8) for a, b in k64] == [
    [], [], [], [], [], []]

# For C9, restrict to C3.  Its 21 invariant planes form seven C9-orbits.
for alpha, beta in k64:
    eta_target = (Fraction(1, alpha) + Fraction(20, beta)) / 3
    solutions = []
    for mu in range(65, beta, 2):
        pairs = local_pairs(alpha, beta, mu, 4)
        for indices in combinations_with_replacement(range(len(pairs)), 7):
            if sum((Fraction(1, pairs[i][1]) for i in indices), Fraction()) != eta_target:
                continue
            rho_reciprocal = (3 * sum((Fraction(1, pairs[i][0]) for i in indices), Fraction())
                              - Fraction(20, mu))
            if rho_reciprocal.numerator == 1:
                rho = rho_reciprocal.denominator
                if rho % 2 and 3 <= rho < alpha and all(rho < pairs[i][0] for i in indices):
                    solutions.append((mu, rho, indices))
    assert not solutions

# C21 has three line orbits; C63 is transitive on the lines.
for alpha, beta in k64:
    line_sum = Fraction(1, alpha) + Fraction(62, beta)
    assert not unit_fraction_triples(line_sum / 21, alpha, beta)
    assert (Fraction(63, 1) / line_sum).denominator != 1

print("verified: the bounded 2-power quotient equations through k=128")
