"""Exact control for the q=7 normalizer equation; not a group search."""

from fractions import Fraction
from math import isqrt, lcm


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

# A hostile control: infinitely many exponents satisfy every arithmetic condition
# through (10p), including the exact local-module ratio.  The later subgroup
# spectrum excludes this first family.
t, d0, second_factor = 7, 1699, 73043
c0 = (21 * d0 - t) // 8
B = 7 * c0 // t
period = 283 * 36521
assert is_prime(d0) and is_prime(second_factor)
assert second_factor == 43 * d0 - 2 * t
assert c0 == B == 4459 and Fraction(21 * d0, c0) == 8 + Fraction(7, B)
assert pow(2, 283, d0) == d0 - 1
assert pow(2, 36521, second_factor) == second_factor - 1
assert period % 42 == 41
for step in range(10):
    multiplier = 35 + 42 * step
    power = period * multiplier
    assert power % 42 == 7
    assert pow(2, power, d0) == d0 - 1
    assert pow(2, power, second_factor) == second_factor - 1
    # W=2^power+1 is 1 mod 16; d0 and the second factor are both 3 mod 16.
    k_mod_16 = pow(d0 * second_factor, -1, 16)
    assert d0 * d0 * k_mod_16 % 16 == 1

# A second infinite control survives the forced 1085 | B condition.
h, t, r = 683, 7, 3
B = 1085 * h
c0 = 155 * t * h
d0 = (1 + 1240 * h) // r
second_factor = (1 + 53320 * h) // r
left_exponent, right_exponent = 47051, 6069593
period = left_exponent * right_exponent
assert h % 4 == 3 and 21 // t == r
assert B == c0 == 741055
assert d0 == 282307 and second_factor == 12139187
assert second_factor == 43 * d0 - 2 * t
assert is_prime(d0) and is_prime(second_factor)
assert pow(2, left_exponent, d0) == d0 - 1
assert pow(2, right_exponent, second_factor) == second_factor - 1
assert period == 285580420243 and period % 42 == 13
for step in range(10):
    multiplier = 7 + 42 * step
    power = period * multiplier
    assert power % 42 == 7
    assert power // left_exponent % 2 == 1
    assert power // right_exponent % 2 == 1
    assert pow(2, power, d0) == d0 - 1
    assert pow(2, power, second_factor) == second_factor - 1
    k_mod_16 = pow(d0 * second_factor, -1, 16)
    assert k_mod_16 == 9 and d0 * d0 * k_mod_16 % 16 == 1

assert Fraction(21 * d0, c0) == 8 + Fraction(7, B)

# A third exact control survives the exponent-four base divisor 20615.
j, t, s = 1037, 7, 3
B = 20615 * j
c0 = 2945 * t * j
d0 = (1 + 23560 * j) // s
second_factor = (1 + 1013080 * j) // s
moduli = [d0, 3, 659, 177131]
half_orders = [4071953, 1, 329, 88565]
period = lcm(*half_orders)
assert B == c0 == 21377755
assert d0 == 8143907 and second_factor == 350187987
assert second_factor == 3 * 659 * 177131 == 43 * d0 - 2 * t
assert all(pow(2, exponent, modulus) == modulus - 1
           for exponent, modulus in zip(half_orders, moduli))
assert period == 118648098239405 and period % 42 == 35
for step in range(10):
    multiplier = 5 + 6 * step
    power = period * multiplier
    assert power % 42 == 7
    assert all(power // exponent % 2 == 1 for exponent in half_orders)
    assert pow(2, power, d0) == d0 - 1
    assert pow(2, power, second_factor) == second_factor - 1
    k_mod_16 = pow(d0 * second_factor, -1, 16)
    assert k_mod_16 == 9 and d0 * d0 * k_mod_16 % 16 == 1

assert Fraction(21 * d0, c0) == 8 + Fraction(7, B)

print("verified: exact q=7 controls through the iterated spectrum conditions")
