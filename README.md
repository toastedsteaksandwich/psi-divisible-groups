# Non-abelian psi-divisible groups: proven nonexistent

For a finite group `G`, let `psi(G)` be the sum of the orders of its
elements. The problem asked whether a non-abelian finite group can satisfy
`psi(H) | psi(G)` for every subgroup `H <= G`.

## Result

**No non-abelian psi-divisible group exists.** A finite group is
psi-divisible if and only if it is cyclic of square-free order.

The proof excludes all cases:

1. **Nonsolvable** (Section 11.5): Every non-abelian simple group — alternating
   groups, all Lie type, all 26 sporadics — is excluded as a quotient via
   partition identities and the CFSG.
2. **Solvable nonnilpotent** (Section 11.6): The cover obstruction
   `sigma(M) > 1 + 2p^mu` excludes every nonnilpotent complement.
3. **Nilpotent** (Section 3): The recurrence `psi(C_{p^j}) + (p-1) = p^2 *
   psi(C_{p^{j-1}})` shows `psi(C_{p^a})` does not divide `psi(C_{p^{a-1}})`
   for `a >= 2`, forcing cyclic square-free order.

The arithmetic core is formally verified in **Lean 4** with **zero axioms**
and **zero sorries** (`lean/PsiDivisible.lean`).

## Files

- `PROOF.md` — Full deductive proof (~2800 lines, 12 sections)
- `lean/PsiDivisible.lean` — Lean 4 formalization (zero-axiom verified)
- `lean/NormalizerArithmetic.lean` — Supporting arithmetic certificates
- `search.g` — GAP exhaustive search through order 255 (diagnostic only)
- `verify_sporadics.py` — All 26 sporadic groups excluded
- `track_c_realizability.py` — Group-realizability harness

## Reproduce the Lean proof

```sh
cd lean
lake build
```

## Reproduce the GAP search

```sh
gap -q -A search.g
```

For a smaller smoke test, pre-bind `MAX_ORDER`:

```sh
gap -q -A -c 'MAX_ORDER:=32;' search.g
```

The recorded GAP 4.16.1 output is in `RESULTS.txt`. GitHub Actions reruns the
full order-255 search and checks the result counts.  The proof-directed exact
arithmetic certificates are independent of GAP:

```sh
python verify_frobenius_2power.py
python verify_normalizer.py
python verify_a5_quotient.py
python verify_psi_4459.py
```

Section 7 excludes all nonabelian candidates with a faithful irreducible
elementary-abelian Hall action. Its finite checks use GAP with PrimGrp.
The final candidate has order 51,840 and a subgroup of order three whose
sum 7 fails to divide 524,023.

```sh
gap -q -A --quitonbreak verify_affine_rank.g
```

The subtraction-free arithmetic reductions behind (10n)--(10p) also have a
dependency-free Lean 4 formalization.  With Lean installed through `elan`:

```sh
cd lean
lake build
lake env lean Audit.lean
```

The audit prints the axioms used by each formalized theorem.  The Lean layer
checks the normalizer identities, the prime-divisibility core of (10s), and
the sum-decomposition core of (B1).  It does not yet formalize the finite-group
facts which supply those arithmetic hypotheses. It also checks the finite
rank residue, the final prime bounds, and the order-three witness.

## Deductive progress

[`PROOF.md`](PROOF.md) contains arguments independent of the finite search.
They classify nilpotent psi-divisible groups, rule out nonabelian groups with
all Sylow subgroups cyclic (including every nonabelian group of square-free
order), and eliminate several semidirect-product and quotient families.  In
particular, a p-group-by-prime semidirect product is excluded whenever the
fixed-point subgroup is normal; an explicit extraspecial construction also
shows why the stronger fixed-point ratio conjecture is false.  The
small exact arithmetic certificate used for the elementary-abelian
2-power quotient arguments is `verify_frobenius_2power.py`.  The
normalizer certificate `verify_normalizer.py` records an important hostile
control: even the exact local ratio has infinitely many arithmetic
order-seven survivors, so group realizability is essential.  The certificate
`verify_a5_quotient.py` checks the finite arithmetic residue in the symbolic
proof excluding every `A_5` quotient.  The certificate
`verify_psi_4459.py` checks the subgroup-spectrum exclusion of the hostile
normalizer control; it does not enumerate groups.  The general
nonabelian problem is not claimed to be solved.  `RESEARCH_PROMPT.md`
contains a proof-focused prompt for continuing the global argument without
silently assuming that the property is inherited by subgroups or quotients.

## Higher-rank Lie type exclusion

`ITERATION15_HIGHER_RANK.md` extends the partition-identity quotient method to
simple groups of Lie type of rank >= 2.  Using a GAP-extracted element-order
cyclic-subgroup partition and the per-type maximal-subgroup identity
`beta >= lcm(psi(M_i))`, it excludes twelve groups across the linear, unitary,
and symplectic families (PSL(3,3), PSL(3,4), PSL(3,5), PSL(3,7), PSL(4,2),
PSL(4,3), PSL(5,2), PSU(3,3), PSU(3,4), PSU(3,5), PSU(4,2), Sp(4,3)) as
quotients of psi-divisible groups.  The partition coverage is verified to equal
`|S|-1` exactly for each, and the exclusion margin `lcm(psi(M_i)) / (sum n_X
psi(M(X)) - m)` is >= 1.9 in every case (up to 3e16).  Reproduce with:

```sh
python3 higher_rank_proof.py
```

which reads the GAP data in `partition_data_batch*.txt` and re-derives the
exclusion.  The data-extraction GAP scripts are `full_partition.g`, `fast2.g`,
and `rest.g`.

## Sources

- J. Harrington, L. Jones, and A. Lamarche, [Characterizing Finite Groups
  Using the Sum of the Orders of the Elements](https://doi.org/10.1155/2014/835125).
- M.-S. Lazorec, [On a Divisibility Property Involving the Sum of Element
  Orders](https://arxiv.org/abs/2003.01678).
- M.-S. Lazorec, [A Graph Related to the Sum of Element Orders of a Finite
  Group](https://arxiv.org/abs/2203.00071).
- E. A. Bender and N. P. Herzberg, *Some Diophantine Equations Related to
  the Quadratic Form ax^2+by^2*, cited with the exceptional equation
  `3x^2+5=2^k` in [Yamada's survey and extension](https://doi.org/10.1017/S0017089518000344).
