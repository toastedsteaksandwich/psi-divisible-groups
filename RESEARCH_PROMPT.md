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
necessary bounds (10d)--(10e) and the factor form (10h) before any divisor
search; they make the first normalizer index bounded in terms of `q`,
independently of `|P|`.  In the order-seven branch, test any apparent
`m=8` survivor against the exact group-theoretic ratio (10m), not just the
reciprocal equation.  Do not try to prove the four-defect factor equation
(10p) empty: equations (10q)--(10r) give an infinite family of exact
arithmetic solutions, even with the local ratio.  Section 6 now proves that
the displayed `psi(C)=4459` family is nevertheless not group-realizable:
the forced `C_2^3` and `C_2^4` subgroups imply the universal condition
`5*7*31 | psi(C)`, which `4459` violates.  Impose this subgroup-spectrum
condition on other factor solutions; do not replace it by a SmallGroups
search.  Equations (10t)--(10v) give a second hostile infinite family with
`psi(C)=741055` which already satisfies `1085 | psi(C)` and every arithmetic
condition through the exact local ratio.  The iterated spectrum lemma
(10w)--(10x) excludes it, but (10y)--(10z) gives a third exact infinite
control after the exponent-four base divisor `20615`; it too is excluded
only by using all exponent alternatives.  The live task is to turn this
iterated subgroup spectrum into a uniform contradiction, not to enumerate
successive arithmetic controls.

Section 7 excludes every faithful irreducible affine Hall case. The
dimension-three argument handles lines over the algebraic closure and
primitive projective images. In dimensions four and five (31) leaves only
five field/dimension pairs. The last actual group has a translation line
of sum 7 while its ambient sum is 524023.

Use the minimal-normal-subgroup alternatives in Section 8. For an abelian
minimal normal Hall subgroup, there must be a second minimal normal
subgroup of coprime order inside the action kernel. Use both subgroups'
sums in the original group. For a unique abelian minimal normal subgroup
outside the Frattini subgroup, the action must be faithful in defining
characteristic with p dividing the complement order. Equation (32)
still applies. In a nonsplit extension or with several minimal normal
subgroups, track the valuation of the centralizer sum explicitly. The
cancellation giving (33) needs that valuation to be smaller than the least
fixed-space codimension.

On the nonsolvable side, Section 2 now excludes every `A_5` quotient by
exact subgroup-incidence identities.  Generalize that cover method to
other minimal simple quotients; do not assume the property descends to the
quotient.  Section 7 separately removes normal abelian Hall factors when
their psi-sums are coprime to those of a complement.

An acceptable response must do one of the following:

- give a complete global proof, including solvable and nonsolvable groups;
- give and fully verify an explicit nonabelian counterexample; or
- prove a new structural reduction that strictly removes one of the
  remaining global branches in `PROOF.md`, clearly stating what remains.

Use exact arithmetic.  A small script may certify a finite Diophantine
case obtained from a proof, but exhaustive group-order search is diagnostic
only and cannot be the conclusion.

## Discovery and verification protocol

The search follows the workflow described in Appendix B of
[Alpöge--Furman](https://arxiv.org/pdf/2608.13637).  Its epistemic contract
is fixed in advance: report a global proof only after every reduction is justified;
otherwise report exactly the structural reduction or counterexample that
survives.  Confidence and finite searches are not evidence.

### Three-track protocol

The search runs three parallel tracks with blind claimant/reviewer
separation.  No track is guaranteed to solve the problem; the protocol
guarantees termination with a useful report.

**Track A (Claimant).**  Proposes the next structural reduction or
counterexample.  Must write an actual chain of reasoning, name the first
step that is not fully justified, and test against all hostile controls.
Output: a proposed lemma or reduction with its discovery calculation.

**Track B (Spectral reviewer).**  Tests Track A's proposals against all
hostile controls: cyclic square-free groups, `S_3`, `A_4`, `Q_8`, small
Frobenius groups, the extraspecial example (16), and every integer tuple
satisfying (7) and (10).  Failure mode: "does a surviving arithmetic tuple
break the proposed reduction?"  Output: pass/fail with the first
counterexample or control violation found.

**Track C (Group reviewer).**  Tests whether Track A's arithmetic
conditions are group-realizable.  For each arithmetic survivor, attempts to
construct a group or prove none exists.  Failure mode: "can a group realize
the arithmetic without violating the subgroup spectrum?"  Output: a group
construction, a spectrum obstruction, or a bounded search result.

Tracks B and C are blind to each other and to Track A's discovery
calculation.  Each is assigned a specific failure mode rather than the
generic instruction to "check the proof".  When all three tracks clear
their joints, a fresh agent reproves the key step from the statement alone,
without using the discovery calculation.

### Pass structure

Run distinct proof passes rather than repeatedly varying one conjecture:

1. subgroup-cover identities and their reciprocal-integer constraints;
2. the normalizer tower of `C_P(C_q)` and its exact Frobenius-quotient
   equations;
3. minimal-normal-subgroup reductions for solvable groups;
4. subgroup-spectrum obstructions for almost simple groups.

Formalize each stable, self-contained arithmetic reduction in Lean without
`sorry`, and record `#print axioms`; the finite-group incidence arguments
remain unformalized until their subgroup-counting interface is specified
exactly.

### Termination condition

After ten independent passes across the three tracks, if further review
adds no information, the session terminates and reports exactly what
survives: a global proof, a structural reduction that removes a branch, a
verified counterexample, or a precise statement of the remaining
obstacle.  The remaining uncertainty must be a genuine mathematical
question, not a verification gap.

### Harness discipline

A harness may falsify a proposed lemma or certify a finite arithmetic
residue left by a proof, but it must not turn a bounded catalogue search
into the conclusion.  Failed directions should also be dualized: for
example, after the lower fixed-point-ratio route fails, study the
reciprocal quotients along the normalizer tower rather than trying a
slightly weaker ratio bound.

Expect the key result to arrive sideways.  The Alpöge--Furman agent E2 was
launched to bound an index from above and found the theorem because the
dual was non-vacuous.  For the present problem, the sideways move may be a
uniform spectral theorem that kills all infinite arithmetic families at
once, rather than chasing them individually.
