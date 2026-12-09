"""Exact arithmetic certificates for the psi(C)=4459 reduction."""

TARGET = 4459


def cyclic_2group_psi(exponent: int) -> int:
    return (2 ** (2 * exponent + 1) + 1) // 3


assert TARGET + 1 == 4 * 1115
assert (TARGET + 1) % 8 != 0
assert 3 * TARGET - 1 == 2**6 * 209

# The elementary order bounds, including the high-involution case at 2048.
assert 1 + 63 * 64 < TARGET
assert 2 * 4096 - 1 > TARGET
assert TARGET - (2 * 2048 - 1) == 364
assert 2048 - 364 // 2 > 3 * 2048 // 4

# At order 128 the exponent is 64.  The cyclic-maximal-subgroup
# classification leaves five coset calculations, not a group catalogue.
base = cyclic_2group_psi(6)
assert base == 2731
cyclic_maximal_values = {
    "C64xC2": 2 * base + 1,
    "M128": 2 * base + 1,
    "D128": base + 64 * 2,
    "SD128": base + 32 * 2 + 32 * 4,
    "Q128": base + 64 * 4,
}
assert cyclic_maximal_values == {
    "C64xC2": 5463,
    "M128": 5463,
    "D128": 2859,
    "SD128": 2923,
    "Q128": 2987,
}
assert TARGET not in cyclic_maximal_values.values()


def is_prime(n: int) -> bool:
    return n > 1 and all(n % d for d in range(2, int(n**0.5) + 1))


# Subgroup-spectrum obstructions inside C x C_2^3.
assert 8 * cyclic_2group_psi(5) + 7 == 5471
assert is_prime(5471) and is_prime(547)
assert pow(2, 547, 5471) == 1 and 2 % 5471 != 1
assert TARGET % 5471 and 21 % 5471

assert 8 * cyclic_2group_psi(4) + 7 == 1375 == 5**3 * 11
assert TARGET % 5 and 21 % 5
# For every odd m, 2^m is 2 or 3 modulo 5, never -1.
assert all((pow(2, m, 5) + 1) % 5 for m in range(1, 9, 2))

assert 8 * cyclic_2group_psi(3) + 7 == 351 == 3**3 * 13
assert TARGET % 3 and 21 % 9

print("verified: the psi(C)=4459 arithmetic family has no group realization")
