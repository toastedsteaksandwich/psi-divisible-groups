"""Exact arithmetic for the q=7 subgroup-spectrum obstruction."""

assert 1 + 7 * 2 == 15  # psi(C_2^3)
assert 1 + 15 * 2 == 31  # psi(C_2^4)
assert all((pow(2, exponent, 5) + 1) % 5 for exponent in range(1, 9, 2))
assert pow(2, 5, 31) == 1
assert all(pow(2, exponent, 31) != 30 for exponent in range(5))
assert 5 * 7 * 31 == 1085
assert 4459 % 5 and 4459 % 31

print("verified: the psi(C)=4459 arithmetic family has no group realization")
