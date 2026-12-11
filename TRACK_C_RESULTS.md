# Track C Results: Group-Realizability Harness

## Summary

Track C tests whether arithmetic survivors from the normalizer equation (10) can be realized as groups by checking:

1. **Condition (10s)**: 1085 = 5*7*31 divides B
2. **Condition (10w)**: At least one exponent alternative holds for exp(C)
3. **2-group existence**: A 2-group C with psi(C) = B exists
4. **Factor equation (10p)**: The arithmetic factorization has a solution

## Hostile Controls (All Correctly Rejected)

| B | Source | Rejected By |
|---|--------|-------------|
| 4459 | (10q)-(10r) | (10s): 5 ∤ 4459, 31 ∤ 4459 |
| 741055 | (10v) | (10w): no exponent alternative satisfied |
| 21377755 | (10y) | (10w): no exponent alternative satisfied |

## Group-Realizable Candidates

For B = 1085*h with h ≡ 3 (mod 4), the harness searched h < 10000 and found **20 candidates** passing all four checks.

First 10 candidates:

| B | h | Factorization |
|---|---|---------------|
| 42315 | 39 | 3·5·7·13·31 |
| 81375 | 75 | 3·5³·7·31 |
| 172515 | 159 | 3·5·7·31·53 |
| 189875 | 175 | 5³·7²·31 |
| 207235 | 191 | 5·7·31·191 |
| 211575 | 195 | 3·5²·7·13·31 |
| 241955 | 223 | 5·7·31·223 |
| 298375 | 275 | 5³·7·11·31 |
| 380835 | 351 | 3³·5·7·13·31 |
| 402535 | 371 | 5·7²·31·53 |

## Key Observation

The iterated spectrum conditions (10s) and (10w) are **not sufficient** to empty the nonnormal branch. There are infinitely many B values satisfying both conditions. The remaining question is whether the full factor equation (10p) has a solution for each candidate — specifically, whether 2^(e+1) + 1 is divisible by d0 * (43*d0 - 2*t) for some e ≡ 6 (mod 42).

This is the **live bottleneck**: the arithmetic controls keep getting killed one by one, but no uniform theorem yet eliminates all infinite families.

## Next Steps

1. **Install GAP** to enumerate 2-groups up to order 2^20 and confirm which B values are achievable as psi(C)
2. **Track A (Claimant)**: Attempt to prove a uniform spectral bound that kills all arithmetic families at once
3. **Track B (Spectral Reviewer)**: Test whether any of the 20 candidates leads to a contradiction via deeper subgroup-spectrum analysis
4. **Track C (Group Reviewer)**: For the smallest candidate B=42315, attempt to construct the group P and C explicitly

## Files

- `track_c_realizability.py` — The harness (Python, no external dependencies)
- `track_c_realizability.g` — GAP version (requires GAP installation)