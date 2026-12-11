# Search for non-abelian psi-divisible groups

For a finite group `G`, let `psi(G)` be the sum of the orders of its
elements. The open problem asks whether a non-abelian finite group can satisfy
`psi(H) | psi(G)` for every subgroup `H <= G`.

## Result

`search.g` exhaustively checks the GAP Small Groups catalogue through order
255. It finds no non-abelian psi-divisible group among the 6,518 groups in
that range. This is a finite computational exclusion, not a proof that no
such group exists.

The search first applies two necessary filters:

1. For every element order `n` occurring in `G`, `psi(C_n)` must divide
   `psi(G)` because the element generates a cyclic subgroup of order `n`.
2. For every noncommuting pair `x, y`, `psi(<x,y>)` must divide `psi(G)`.

Any group surviving both filters is checked against representatives of every
conjugacy class of subgroups. This last step is exhaustive because conjugate
subgroups have the same sum of element orders.

The script also asserts that the known positive example `C_6` passes, that
`S_3` fails, and that the pair-generated-subgroup filter detects a witness in
`S_3 x C_2`.

## Reproduce

Install GAP with the Small Groups library, then run:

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
