# Research prompt: nonabelian psi-divisible groups

Read `PROOF.md` completely before responding.  Check its lemmas, then use
them rather than restarting with a bounded catalogue search.

For a finite group `G`, let

\[
  \psi(G)=\sum_{x\in G}o(x).
\]

Prove or refute the following statement globally:

> If `psi(H)` divides `psi(G)` for every subgroup `H<=G`, then `G` is
> cyclic of square-free order.

A refutation must give one explicit nonabelian finite group and a symbolic
classification of all its subgroup types proving every required
divisibility.  A finite search with no such classification is not a
solution.

Do not make either of these invalid assumptions:

1. Psi-divisibility need not pass from `G` to a subgroup.
2. Psi-divisibility need not pass from `G` to a quotient.

When using a subgroup or quotient cover, lift every subgroup to `G`, put
`T=psi(G)`, and work with the integer quotients `T/psi(H)`.  Every claimed
cover identity must be proved by counting the contribution of each element.

The sharpest current bottleneck is this.  Let a prime `q` act nontrivially
and coprimely on a p-group `P`, and put `C=C_P(C_q)`.  Section 6 proves that
a psi-divisible semidirect product would require

\[
  \psi(C)\mid\psi(P),\qquad
  \frac{\psi(P)}{\psi(C)}<[P:C],
  \qquad q\mid\psi(C),
\]

together with the arithmetic conditions in equation (7).  Determine,
without enumerating p-groups, whether the middle inequality is possible
under the first condition when `C` is the fixed-point subgroup of a
coprime prime-order automorphism.  Prove it is impossible, or construct and
analyse a genuine counterexample.  If this lemma is false, use its failure
to attack the original problem rather than merely reporting a small-group
record.

Also use the normalizer equation (10).  It converts `N_P(C)>C` into an
exact reciprocal Diophantine equation, while `N_P(C)/C` must have p-power
order congruent to `1` modulo `q`.  The unrestricted claim
`psi(P)/psi(C)>[P:C]` is false (for example `D_8 times C_2^4` and one of
its `C_4` subgroups), so any proof must genuinely use that `C` is a
coprime fixed-point subgroup.

An acceptable response must do one of the following:

- give a complete global proof, including solvable and nonsolvable groups;
- give and fully verify an explicit nonabelian counterexample; or
- prove a new structural reduction that strictly removes one of the
  remaining global branches in `PROOF.md`, clearly stating what remains.

Use exact arithmetic.  A small script may certify a finite Diophantine
case obtained from a proof, but exhaustive group-order search is diagnostic
only and cannot be the conclusion.
