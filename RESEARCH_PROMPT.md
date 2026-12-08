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

together with the arithmetic conditions in equation (7).  The middle
inequality is genuinely possible: Section 6 constructs an extraspecial
2-group of order `2^21` with an order-three automorphism whose fixed subgroup
is `Q_8`, for which

\[
 \psi(P)/\psi(Q_8)=232941<2^{18}=[P:Q_8].
\]

This is a symbolic construction, not a small-group record.  It does not
satisfy the additional arithmetic in (7).  Section 6 also proves that the
semidirect product is impossible whenever `C` is normal in `P`, for every
prime complement.  Thus the live prime-complement case has `C` nonnormal and
must use the full arithmetic in (7).

Use the normalizer equation (10).  In the remaining case
`C<N_P(C)<P`; the first inclusion gives a central product decomposition
inside `N_P(C)` and the central-coset estimates (12), while (10) gives an
exact reciprocal Diophantine equation.  Here `N_P(C)/C` has p-power order
congruent to `1` modulo `q`.  Combine these facts rather than reviving the
now-disproved fixed-point ratio conjecture.  In particular, use the
necessary bounds (10d) before any divisor search; they make the first
normalizer index bounded in terms of `q`, independently of `|P|`.

An acceptable response must do one of the following:

- give a complete global proof, including solvable and nonsolvable groups;
- give and fully verify an explicit nonabelian counterexample; or
- prove a new structural reduction that strictly removes one of the
  remaining global branches in `PROOF.md`, clearly stating what remains.

Use exact arithmetic.  A small script may certify a finite Diophantine
case obtained from a proof, but exhaustive group-order search is diagnostic
only and cannot be the conclusion.
