"""Exact control for the q=7 normalizer equation; not a group search."""

from fractions import Fraction
from math import isqrt


def is_prime(number):
    if number < 2:
        return False
    return all(number % divisor for divisor in range(2, isqrt(number) + 1))


def divisors_of_square(factors):
    divisors = [1]
    for prime, exponent in factors.items():
        divisors = [d * prime**e for d in divisors for e in range(2 * exponent + 1)]
    return sorted(divisors)


exponent = 90
n = 2**exponent
a, v, m = 21, 2, 8
W = v * n + 1
factors = {3: 1, 43: 1, 2731: 1, 224771: 1, 1210483: 1, 25829691707: 1}
assert 2**exponent % 43 == a and 2**exponent % 7 == 1
assert W == 2**(exponent + 1) + 1
assert all(is_prime(prime) for prime in factors)
assert W == 3 * 43 * 2731 * 224771 * 1210483 * 25829691707

solutions = []
N = n // m
for D in divisors_of_square(factors):
    if D >= W or (D - 1) % (m * v):
        continue
    h = N - (D - 1) // (m * v)
    if h <= 0 or not D < h < a * D or h * h % D:
        continue
    b = Fraction(a * D, h)
    if b < Fraction(m + 3, 4) or b.numerator % 2 != b.denominator % 2:
        continue
    solutions.append((D, h, b))

assert solutions == [
    (78348123818006616900809617,
     149845747172047120806089927,
     Fraction(542423525847, 49400920717)),
    (103361383075486749238956113,
     148282418468454612534955771,
     Fraction(25420143, 1736561)),
]

# The local-module ratio (10m) requires b=8+7/B for the integer B=psi(C).
assert all(Fraction(7, b - 8).denominator != 1 for _, _, b in solutions)

print("verified: arithmetic q=7 survivors fail the exact m=8 normalizer ratio")
