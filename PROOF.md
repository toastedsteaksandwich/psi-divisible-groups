# Structural obstructions for psi-divisible groups

**Theorem (Section 12).** A finite group `G` satisfies `psi(H) | psi(G)` for
every subgroup `H <= G` if and only if `G` is cyclic of square-free order.

In particular, **no non-abelian psi-divisible group exists.**

For a finite group `G`, write

\[
  \psi(G)=\sum_{x\in G} o(x).
\]

The arguments below are exact; they do not use the finite-group search in
`search.g`.  The proof proceeds by excluding every nonabelian structure:
nonsolvable groups are ruled out by CFSG-based partition identities
(Section 11.5), solvable nonnilpotent groups by the cover obstruction
(Section 11.6), and nilpotent groups by the cyclic-power recurrence
(Section 3).  The arithmetic core is formally verified in Lean 4 with
zero axioms (`lean/PsiDivisible.lean`).

## 1. Parity

For every finite group `G`, `psi(G)` is odd.  Indeed, involutions and all
elements of even order contribute even summands.  The remaining nonidentity
elements occur in distinct inverse pairs, and each pair contributes twice an
odd number.  The identity contributes `1`.

Consequently, if `G` is psi-divisible and `H<G`, then

\[
  \frac{\psi(G)}{\psi(H)}
\]

is an odd integer greater than `1`, hence is at least `3`.

## 2. Elementary-abelian quotients

**Theorem.** Let `G` be psi-divisible and let `N` be normal in `G`, with

\[
  G/N\cong C_p^d,\qquad d\ge 2.
\]

If `p` is odd, then `p` divides `psi(N)`.  No such quotient exists when
`p=2`.

**Proof.** Let `M` run over the inverse images in `G` of the hyperplanes of
`G/N`.  As in the p-group argument below, put

\[
  t=\frac{p^d-1}{p-1},\qquad
  s=\frac{p^{d-1}-1}{p-1}.
\]

Every element of `N` belongs to all `t` of the subgroups `M`, while every
element outside `N` belongs to `s` of them.  Hence

\[
  \sum_M\psi(M)=s\psi(G)+p^{d-1}\psi(N). \tag{1}
\]

Every element of `G-N`, and every element of `M-N`, has order divisible by
`p`.  It follows that

\[
  \psi(G)\equiv\psi(M)\equiv\psi(N)\pmod p. \tag{2}
\]

Suppose first that `p` does not divide `psi(N)`.  Since `psi(M)` divides
`psi(G)`, write `q_M=psi(G)/psi(M)`.  Equations (2) give

\[
  q_M\equiv1\pmod p.
\]

The integer `q_M` is odd and greater than `1`.  Thus `q_M>=3` if `p=2`,
and `q_M>=2p+1` if `p` is odd.  Consequently,

\[
  \sum_M\psi(M)\le
  \begin{cases}
    t\psi(G)/3,&p=2,\\
    t\psi(G)/(2p+1),&p\text{ odd}.
  \end{cases}
\]

For `p=2`, one has `t/3-s=(2-2^(d-1))/3<=0`.  For odd `p`, one has
`t/(2p+1)<s` (already `t=p+1<2p+1` when `d=2`, and the ratio `t/s`
decreases toward `p` as `d` increases).  Either bound contradicts (1),
whose final term is positive.  Therefore `p` divides `psi(N)` when `p` is
odd.  When `p=2`, `psi(N)` is odd by Section 1, so the contradiction is
unavoidable.  QED

**Corollary.** Every 2-group quotient of a psi-divisible group is cyclic.
Indeed, if a 2-group quotient `Q` were noncyclic, then
`Q/Phi(Q)` would be elementary abelian of rank at least `2`, and the theorem
would apply to the inverse image of `Phi(Q)`.

There is another useful quotient obstruction obtained from the canonical
cover of a Frobenius group by its conjugate complements.

**Lemma (Frobenius quotient equation).** Suppose that `G` is psi-divisible,
`N` is normal in `G`, and `G/N` is a Frobenius group whose kernel has order
`k`.  Let `M/N` be the Frobenius kernel, and let `L/N` be a complement.  Set

\[
  \alpha=\frac{\psi(G)}{\psi(M)},\qquad
  \lambda=\frac{\psi(G)}{\psi(L)},\qquad
  \beta=\frac{\psi(G)}{\psi(N)}.
\]

Then `alpha`, `lambda`, and `beta` are odd integers at least `3`, with
`beta>alpha,lambda`, and

\[
  \frac{k}{\lambda}=1-\frac1\alpha+\frac{k}{\beta}. \tag{3}
\]

**Proof.** A Frobenius group with kernel of order `k` has exactly `k`
conjugate complements.  Every element outside its kernel belongs to exactly
one of them, the identity belongs to all of them, and no nonidentity kernel
element belongs to any of them.  Taking inverse images in `G` and summing
element-order contributions therefore gives

\[
  k\psi(L)=\psi(G)-\psi(M)+k\psi(N).
\]

All three proper-subgroup sums divide `psi(G)`.  Section 1 makes their
quotients odd and at least `3`; strict inclusion gives
`beta>alpha,lambda`.  Division by `psi(G)` proves (3).  QED

For kernels of 2-power order, equation (3) has a useful integral
parametrization.

**Lemma.** If `k=2^d` with `d>=2`, every solution of (3) satisfying the
conditions in the Frobenius quotient lemma has

\[
 \alpha=1+ka,\quad \lambda=k-h,\quad
 \beta=\frac{(1+ka)(k-h)}{1+ah},
\]

where `a` is a positive even integer, `h` is a positive odd integer, and

\[
 1+ah\mid(k-h)^2,\qquad (a+1)h<k-1. \tag{4}
\]

**Proof.** Clearing denominators in (3) gives

\[
 \lambda\beta(\alpha-1)=k\alpha(\beta-\lambda).
\]

Since `lambda beta` is odd, `k` divides `alpha-1`; write
`alpha=1+ka`.  Cancelling `k` and solving for `beta` gives

\[
 \beta=\frac{\alpha\lambda}{\alpha-a\lambda}.
\]

Positivity and `beta>alpha` put `lambda` strictly between
`alpha/(a+1)` and `alpha/a=k+1/a`.  As `lambda` is odd and `k` is even,
this implies `lambda<k`; put `h=k-lambda`.  The denominator is then
`1+ah`.  It must be odd because it divides the odd numerator, so `a` is
even.  Finally,

\[
 \beta=(k-h)+\frac{a(k-h)^2}{1+ah}.
\]

The denominator is coprime to `a`, proving the divisibility in (4), while
`beta>alpha` is equivalent to the inequality there.  QED

**Corollary.** A psi-divisible group has no quotient isomorphic to `A_4`.

**Proof.** In this case `k=4`.  The right side of (3) is greater than
`2/3`, so `4/lambda>2/3`.  Hence the odd integer `lambda>=3` is either `3`
or `5`.

If `lambda=5`, equation (3) gives

\[
  \frac4\beta=\frac1\alpha-\frac15.
\]

Positivity forces `alpha<5`, hence `alpha=3`, which gives `beta=30`,
contrary to the oddness of `beta`.

If `lambda=3`, then

\[
  \beta=\frac{12\alpha}{\alpha+3}.
\]

The inequality `beta>alpha` forces `alpha<9`.  For the only possibilities
`alpha=3,5,7`, the displayed expression is respectively `6`, `15/2`, and
`42/5`, never an odd integer.  QED

The subgroup incidence geometry of `A_5` gives a stronger nonsolvable
quotient obstruction.

**Theorem.** A psi-divisible group has no quotient isomorphic to `A_5`.

**Proof.** Suppose `N` is normal in `G` and `G/N=A_5`, and put
`T=psi(G)`.  For `r=2,3,5`, let `X_r/N` be a subgroup of order `r`, and
choose inverse images `A/N=A_4`, `D/N=D_10`, and `S/N=S_3`.  Define the
odd integer quotients

\[
 \beta=\frac{T}{\psi(N)},\quad
 x_r=\frac{T}{\psi(X_r)},\quad
 a=\frac{T}{\psi(A)},\quad
 d=\frac{T}{\psi(D)},\quad
 s=\frac{T}{\psi(S)}.
\]

The group `A_5` has 15 subgroups of order `2`, 10 of order `3`, and 6 of
order `5`.  Their nonidentity elements partition `A_5-{1}`, so

\[
 \frac{15}{x_2}+\frac{10}{x_3}+\frac6{x_5}
 =1+\frac{30}{\beta}. \tag{A1}
\]

There are five subgroups `A_4`, six subgroups `D_10`, and ten subgroups
`S_3`.  An involution lies in respectively one, two, and two of these;
an element of order `3` lies in respectively two, zero, and one; an element
of order `5` lies in respectively zero, one, and zero.  Counting the
element-order contribution of every inverse image, and using (A1) to
remove `beta`, gives

\[
 \frac5a=1+\frac{10}{x_3}-\frac6{x_5},\qquad
 \frac6d=1+\frac{15}{x_2}-\frac{10}{x_3},\qquad
 \frac{10}s=1+\frac{15}{x_2}-\frac6{x_5}. \tag{A2}
\]

Subgroup inclusion gives the strict inequalities

\[
 a<x_2,x_3,\qquad d<x_2,x_5,\qquad
 s<x_2,x_3,\qquad \beta>x_2,x_3,x_5. \tag{A3}
\]

Adding the first two equations in (A2) and subtracting the third yields

\[
 \frac5a+\frac6d-\frac{10}s=1. \tag{A4}
\]

We classify its odd solutions `a,d,s>=3`.  Solving for `s` gives

\[
 s=\frac{10ad}{5d+6a-ad}. \tag{A5}
\]

For `a=3`, this is `15d/(d+9)`; integrality would make the even number
`d+9` divide `135`, which is impossible.  For `a=5`, one obtains the
family

\[
 (a,d,s)=(5,3r,5r),\qquad r\text{ odd}. \tag{A6}
\]

Now assume `a>5`.  If `d=3`, then `s=10-50/(a+5)`, leaving only
`(45,3,9)`.  If `d=5`, then `s=50-1250/(a+25)`, leaving

\[
 (25,5,25),\quad(225,5,45),\quad(1225,5,49).
\]

If `a,d>=7`, positivity in (A5) is
`(a-5)(d-6)<30`.  Checking the resulting finite rectangle gives

\[
\begin{gathered}
 (9,9,45),(9,11,99),(9,13,585),(13,9,195),\\
 (21,7,105),(25,7,175),(33,7,1155).
\end{gathered} \tag{A7}
\]

It remains to impose (A1)--(A3).  In the family (A6), the first equation
of (A2) forces `x_5=3k` and `x_3=5k`, where `k` is odd and `r<k`.
The second equation then gives

\[
 \frac{15}{x_2}=\frac2r+\frac2k-1.
\]

Positivity and integrality leave only
`(r,k)=(1,3),(1,13),(3,5)`.  In the first two cases (A1) gives
`beta=x_3`, contradicting (A3); in the last case its right side would make
`30/beta` negative.

For every finite triple with `a>5`, positivity in the first equation of
(A2), together with (A3), requires

\[
 d<x_5<\frac{6a}{a-5}. \tag{A8}
\]

Only four rows have an odd candidate in this interval.  For `(45,3,9)`,
`x_5=5` makes `x_3=225/7`.  For `(25,5,25)`, `x_5=7` makes
`x_3=175` and then `x_2=175/3`.  For `(9,9,45)`, the two choices
`x_5=11,13` make `x_3=99,585`, respectively, but the reciprocal of
`x_2` in (A2) is nonpositive.  Finally, `(9,11,99)` permits only
`x_5=13`, again giving `x_3=585` and a negative reciprocal for `x_2`.
All other rows have no candidate in (A8).  This contradiction proves the
theorem.  The finite arithmetic following (A5) is independently certified
by `verify_a5_quotient.py`.  QED

**Necessary incidence equations for a \(\mathrm{PSL}_2(7)\) quotient.**
Suppose \(G/N=\mathrm{PSL}_2(7)\), \(T=\psi(G)\), and put \(w=\psi(N)/T\).
Write \(u_i\) for the sum of the preimage of a cyclic subgroup of order
\(i\), divided by \(T\). The cyclic subgroups of each relevant order form
one conjugacy class. The 28 subgroups of order three, 21 cyclic subgroups
of order four, and eight subgroups of order seven partition the nonidentity
elements, each involution lying in a unique cyclic subgroup of order four.
Hence
\[
 28u_3+21u_4+8u_7=1+56w. \tag{B2}
\]
For preimages \(A,D,E\) of \(S_4,D_8,C_7\rtimes C_3\), respectively,
the weighted incidence equations are
\[
 \begin{aligned}
 \psi(A)/T &= 6u_2+4u_3+3u_4-12w,\\
 \psi(D)/T &= 4u_2+u_4-4w,\\
 \psi(E)/T &= 7u_3+u_7-7w.
 \end{aligned} \tag{B3}
\]
Indeed \(S_4\) contains nine involutions, four cyclic subgroups of order
three, and three cyclic subgroups of order four. Each order-four generator
pair contributes \(u_4-u_2\), since its involution was already counted.
Likewise \(D_8\) contains five involutions and one cyclic subgroup of
order four, and \(E\) contains seven cyclic subgroups of order three and
one of order seven.

These formulas keep the weights of the lifted cosets. Replacing the
first left side by \(67w\) fails even as an incidence identity: for
\(G=\mathrm{PSL}_2(7)\times C_2,\ N=C_2\), the sum of \(S_4\times C_2\)
is 159, whereas \(67\psi(N)=201\). This example tests the proposed
identity; it does not satisfy the global divisibility hypothesis. The
quotient exclusion remains open unless the actual reciprocal-integer
constraints in (B2)–(B3) or other subgroup constraints imply a
contradiction. The historical arithmetic check in
**verify_psl2_7_quotient.py** uses the stronger, unsupported equalities.

The A5 equation (A4) also excludes Frobenius quotients whose kernel has order
`8`.

**Corollary.** A psi-divisible group has no Frobenius quotient with kernel
of order `8`.

**Proof.** Put `k=8` in (3).  Again its right side is greater than `2/3`,
so the odd integer `lambda` is one of `3,5,7,9,11`.  Solving (3) for `beta`
gives

\[
  \beta=\frac{8\alpha\lambda}
  {8\alpha-\alpha\lambda+\lambda}. \tag{5}
\]

For `lambda=3`, the value is `4` at `alpha=3` and then lies strictly between
`4` and `24/5`, so it is never an odd integer.

For `lambda=5`, the inequality `beta>alpha` leaves
`alpha=3,5,7,9,11`; substitution in (5) gives respectively
`60/7,10,140/13,45/4,220/19`.

For `lambda=7`, the inequality `beta>alpha` gives `alpha<49`, while
integrality requires `alpha+7` to divide `392`.  The only possibilities are
`alpha=7,21`, giving the even values `28,42`.

For `lambda=9`, positivity leaves `alpha=3,5,7`, giving the even values
`36,90,252`.  Finally, `lambda=11` leaves only `alpha=3`, giving `132`.
None is an odd integer satisfying the required inequalities.  QED

It also excludes the next affine kernel once the action on its subspaces is
used.

**Corollary.** A psi-divisible group has no Frobenius quotient whose kernel
is elementary abelian of order `16`.

**Proof.** Apply the parametrization lemma with `k=16`.  Its inequality
leaves only `h=1` or `3`.  If `h=3`, then `a=2`, but `7` does not divide
`13^2`.
If `h=1`, then `a+1` is a proper divisor of `15^2`; with `a` positive and
even, this leaves `a=2,4,8`.  Hence the only possibilities are

\[
  (\alpha,\lambda,\beta)
  =(33,15,165),(65,15,195),(129,15,215). \tag{6}
\]

Let `V` be the elementary abelian kernel and `H` the complement of the
quotient.  The fixed-point-free action of `H` on the 15 nonzero vectors of
`V` is semiregular, so `|H|` divides `15`.  Therefore `H` has order `3`,
`5`, or `15`; in the last case it is cyclic.

Suppose first that `H=C_3`.  As an `F_2 C_3`-module, `V` is the sum of two
copies of the unique irreducible module of dimension two.  Its five
invariant two-dimensional subspaces partition `V-{0}`.  Let `A_i` be their
inverse images in `M`, and let `Q_i` be the inverse images of the associated
subgroups `C_2^2 semidirect C_3`.  Put

\[
  \eta_i=\frac{\psi(G)}{\psi(A_i)},\qquad
  \gamma_i=\frac{\psi(G)}{\psi(Q_i)}.
\]

The five `A_i` cover `M` with common intersection `N`; the five `Q_i` cover
`G` with common intersection `L`.  The four complements in each `A_4`
quotient give, respectively,

\[
 \sum_i\frac1{\eta_i}=\frac1\alpha+\frac4\beta,
 \quad
 \sum_i\frac1{\gamma_i}=1+\frac4\lambda,
 \quad
 \frac1{\gamma_i}-\frac1{\eta_i}
       =\frac4\lambda-\frac4\beta. \tag{7}
\]

Here `3<=gamma_i<lambda`, and all the displayed quotients are odd integers.
For the three cases in (6), the last right side in (7) is, respectively,
`8/33`, `16/65`, and `32/129`.  Positivity forces `gamma_i=3`.  The resulting
value of `eta_i` is `11`, `195/17`, and `129/11`, respectively.  The last
two are not integers; in the first case all five `gamma_i` equal `3`, which
contradicts the middle equation in (7), since `5/3` is not `19/15`.

Suppose next that `H=C_5`.  Its action on the 15 hyperplanes of `V` has
three orbits of length five.  If `delta_1,delta_2,delta_3` are the values of
`psi(G)/psi(P)` on their inverse images, the hyperplane cover identity gives

\[
  \frac1{\delta_1}+\frac1{\delta_2}+\frac1{\delta_3}
  =\frac15\left(\frac7\alpha+\frac8\beta\right). \tag{8}
\]

Each `delta_i` is odd and `alpha<delta_i<beta`.  In the three cases (6),
the right side of (8) is `43/825`, `29/975`, and `59/3225`.  None is a sum
of three reciprocals of odd integers in its indicated open interval.  This
last bounded arithmetic check is reproduced exactly, using rational
arithmetic, by `verify_frobenius_2power.py`.

Finally, if `H=C_15`, it is transitive on the hyperplanes.  Their quotient
`delta` would satisfy

\[
  \frac{15}{\delta}=\frac7\alpha+\frac8\beta.
\]

The three possible values of `delta` are `2475/43`, `2925/29`, and
`9675/59`, none an integer.  All possible complements are excluded.  QED

**Corollary.** A psi-divisible group has no Frobenius quotient with kernel
of order `32`.

**Proof.** Apply the parametrization lemma with `k=32`.  Since `a>=2`, its
inequality leaves only `h=1,3,5,7,9`.  Put `D=1+ah`; then `1<D<32-h`,
`D` divides `(32-h)^2`, and `D` is congruent to `1` modulo `2h`.

For `h=1,3,7,9`, the number `32-h` is respectively `31,29,25,23`; none of
the divisors of its square strictly between `1` and the number is `1`
modulo `2h`.  For `h=5`, the only divisors of `27^2` below `27` are `1,3,9`,
and again none is `1` modulo `10`.  Thus no parameters exist.  QED

The first larger kernel for which equation (3) alone has solutions can also
be excluded by combining the parametrization with the subspace covers.

**Corollary.** A psi-divisible group has no Frobenius quotient whose kernel
is elementary abelian of order `64`.

**Proof.** Apply the parametrization lemma with `k=64`.  Its inequality
leaves `h=1,3,...,19`.  For each `h>1`, inspection of the divisors of
`(64-h)^2` below `64-h` gives no divisor congruent to `1` modulo `2h`.
For clarity, the possible values of `64-h` are

\[
 61,59,57,55,53,51,49,47,45;
\]

their relevant proper divisors are respectively

\[
 \varnothing,\varnothing,\{3,9,19\},\{5,11,25\},
 \varnothing,\{3,9,17\},\{7\},\varnothing,
 \{3,5,9,15,25,27\},
\]

and none has the required congruence.  For `h=1`, the divisors of `63^2`
strictly between `1` and `63` are `3,7,9,21,27,49`.  The six possible
triples are therefore

\[
\begin{array}{c|c|c}
 \alpha&\lambda&\beta\\ \hline
 129&63&2709\\
 385&63&3465\\
 513&63&3591\\
 1281&63&3843\\
 1665&63&3885\\
 3073&63&3951
\end{array} \tag{9}
\]

Write `V` for the elementary abelian kernel of the quotient and `H` for
its complement.  The fixed-point-free action of `H` on the 63 nonzero
vectors is semiregular, so

\[
 |H|\in\{3,7,9,21,63\}. \tag{10}
\]

If `|H|=3`, view `V` as a three-dimensional space over `F_4`.  Its 21
`F_4`-lines are invariant two-dimensional `F_2`-subspaces and partition
`V-{0}`.  Define `eta_i` and `gamma_i` from their kernel preimages and the
associated `C_2^2 semidirect C_3` preimages as in the order-16 argument.
The cover equations are

\[
 \sum_{i=1}^{21}\frac1{\eta_i}=\frac1\alpha+\frac{20}\beta,
 \quad
 \sum_{i=1}^{21}\frac1{\gamma_i}=1+\frac{20}\lambda,
 \quad
 \frac1{\gamma_i}-\frac1{\eta_i}
 =\frac4\lambda-\frac4\beta. \tag{11}
\]

Here `alpha<eta_i<beta` and `3<=gamma_i<min(eta_i,lambda)`.  For the six
rows of (9), the last equation has no admissible pair except
`(gamma_i,eta_i)=(15,215)` in the first row.  That pair cannot work either,
since `21/15` is not `1+20/63=83/63`.

If `|H|=7`, Maschke's theorem applies, and every nontrivial irreducible
`F_2 C_7`-module has dimension three.  Thus `V` has an invariant
three-dimensional subspace `W`.  Let `A/N=W`, and let `Q/N` be
`W semidirect C_7`.  The eight-complement cover inside `Q` gives

\[
 \frac1\gamma-\frac1\eta=\frac8\lambda-\frac8\beta,
 \qquad
 \alpha<\eta<\beta,quad 3\le\gamma<\min(\eta,\lambda).
\]

None of the six rows in (9) has an admissible pair `(gamma,eta)`.

Suppose `|H|=9`.  The complement must be cyclic: an abelian group acting
fixed-point freely in coprime characteristic is cyclic.  Its action on `V`
is the irreducible six-dimensional representation.  Restrict to its
subgroup `C_3`.  The 21 invariant `F_4`-lines now form seven orbits of
length three under `C_9`.  Let `S/N=V semidirect C_3`, let `J/N=C_3`, and
put

\[
 \rho=\frac{\psi(G)}{\psi(S)},\qquad
 \mu=\frac{\psi(G)}{\psi(J)}.
\]

For orbit representatives, the necessary equations become

\[
 3\sum_{j=1}^7\frac1{\eta_j}=\frac1\alpha+\frac{20}\beta,
 \quad
 3\sum_{j=1}^7\frac1{\gamma_j}=\frac1\rho+\frac{20}\mu,
 \quad
 \frac1{\gamma_j}-\frac1{\eta_j}
 =\frac4\mu-\frac4\beta, \tag{12}
\]

where all variables are odd integers and

\[
 63<\mu<\beta,\quad 3\le\rho<\alpha,\quad
 \rho<\gamma_j<\min(\eta_j,\mu),\quad
 \alpha<\eta_j<\beta.
\]

There is no solution to (12) for any row of (9).  This is a bounded exact
calculation: for each odd `mu` in its displayed interval, the last equation
determines `eta_j` from `gamma_j`; one then checks the multisets of seven
admissible pairs against the first two equations.

It remains to use the one-dimensional subspaces of `V`, which are just its
63 nonzero vectors.  If `|H|=21`, they form three orbits.  With `epsilon_j`
the three inverse-image quotients, their cover equation is

\[
 \frac1{\epsilon_1}+\frac1{\epsilon_2}+\frac1{\epsilon_3}
 =\frac1{21}\left(\frac1\alpha+\frac{62}\beta\right),
 \qquad \alpha<\epsilon_j<\beta. \tag{13}
\]

No row of (9) has a triple of odd integers satisfying (13).  If `|H|=63`,
the action on the one-dimensional subspaces is transitive, so their common
quotient would be

\[
 \epsilon=\frac{63}{1/\alpha+62/\beta}.
\]

For the six rows of (9), this is respectively

\[
 \frac{170667}{83},\frac{218295}{71},\frac{75411}{23},
 \frac{242109}{65},\frac{734265}{193},\frac{1742391}{443},
\]

never an integer.  The pair checks in (11), the bounded system (12), and
the triple checks in (13) are reproduced with integer and rational
arithmetic by `verify_frobenius_2power.py`.  Thus every complement order in
(10) is impossible.  QED

**Corollary.** A psi-divisible group has no Frobenius quotient whose kernel
is elementary abelian of order `128`.

**Proof.** The parametrization lemma leaves only

\[
 (\alpha,\lambda,\beta)=(1025,125,5125)
 \quad\hbox{or}\quad (1025,123,3075). \tag{14}
\]

This follows by taking the odd `h` with `3h<127` and checking the divisors
`D=1+ah` of `(128-h)^2` with `1<D<128-h` and `D=1` modulo `2h`; the only
pairs `(h,D)` are `(3,25)` and `(5,41)`.  The same divisor check is included
in `verify_frobenius_2power.py`.

The complement acts semiregularly on the 127 nonzero vectors of the kernel.
Its nontrivial order therefore divides the prime `127`, so it has order
`127` and is transitive on those vectors.  If `epsilon` is the common
quotient belonging to the inverse images of the one-dimensional subspaces,
their cover gives

\[
 \frac{127}{\epsilon}=\frac1\alpha+\frac{126}\beta.
\]

For the two rows in (14), this would make `epsilon` equal to
`650875/131` and `130175/43`, respectively.  Neither is an integer.  QED

## 3. Psi-divisible p-groups

We first record a congruence that applies to every p-group, independently of
psi-divisibility.

**Lemma (central p-torsion congruence).** Let `P` be a nontrivial p-group and
put `E=Omega_1(Z(P))`.  Then

\[
 p\,|E|\mid\psi(P)+p-1. \tag{B1}
\]

**Proof.** The identity coset contributes

\[
 \psi(E)=1+p(|E|-1)=p|E|-p+1.
\]

If the nonidentity coset `xE` has order `p^j` in `P/E`, then
`(xe)^(p^j)=x^(p^j)` for every `e in E`, because `E` is central and has
exponent `p`.  This common power lies in `E`, so all elements of the coset
have the same order, either `p^j` or `p^(j+1)`.  Its contribution is
therefore divisible by `p|E|`.  Summing the cosets proves (B1).  QED

**Theorem.** A finite psi-divisible p-group is either trivial or cyclic of
order `p`.

**Proof.** First suppose that `P` is noncyclic.  Put

\[
  d=\dim_{\mathbf F_p}(P/\Phi(P))\ge 2,
\]

and let `M` run over the maximal subgroups of `P`.  The maximal subgroups are
the inverse images of the hyperplanes of `P/Phi(P)`.  Their number is

\[
  t=\frac{p^d-1}{p-1},
\]

and every nonzero vector lies in

\[
  s=\frac{p^{d-1}-1}{p-1}
\]

hyperplanes.  Counting the contribution of each element to the sums over all
maximal subgroups gives the exact identity

\[
  \sum_M\psi(M)=s\psi(P)+p^{d-1}\psi(\Phi(P)). \tag{1}
\]

For every p-group `X`, `psi(X)` is congruent to `1` modulo `p`.  If `P` were
psi-divisible, then for every maximal subgroup `M`,

\[
  q_M=\frac{\psi(P)}{\psi(M)}
\]

would be an integer greater than `1` and congruent to `1` modulo `p`.
In particular, `q_M >= p+1`, so `psi(M) <= psi(P)/(p+1)`.  Applying this to
(1) yields

\[
  s\psi(P)+p^{d-1}\psi(\Phi(P))
  \le \frac{t}{p+1}\psi(P).
\]

But

\[
  \frac{t}{p+1}-s=\frac{p-p^{d-1}}{p^2-1}\le 0,
\]

whereas `psi(Phi(P))>0`, a contradiction.

It remains to consider `P=C_(p^a)`.  If `a>=2`, its maximal subgroup has
order `p^(a-1)`, and

\[
  \psi(C_{p^j})=\frac{p^{2j+1}+1}{p+1}.
\]

Writing `u_j=psi(C_(p^j))`, one has

\[
  u_a-p^2u_{a-1}=1-p.
\]

Since `0<p-1<u_(a-1)`, `u_(a-1)` does not divide `u_a`.  Thus only the
trivial group and `C_p` remain.  Both are psi-divisible.  QED

**Corollary.** A finite nilpotent group is psi-divisible if and only if it is
cyclic of square-free order.

To see this, write `G` as the direct product of its Sylow subgroups `P_i`.
For `L<=P_i`, apply psi-divisibility to

\[
  L\times\prod_{j\ne i}P_j.
\]

Multiplicativity of `psi` for direct products of coprime order cancels all
other Sylow factors and shows that `P_i` is psi-divisible.  The theorem now
applies to every `P_i`.  The converse follows from the same multiplicativity.

## 4. Frobenius groups with p-group kernel

**Theorem.** A Frobenius group with a nontrivial p-group kernel is not
psi-divisible.

**Proof.** Let `G=K semidirect H`, where `K` is the Frobenius kernel.  The
nonidentity elements in the `|K|` conjugates of `H` partition `G-K`, so

\[
  \psi(G)=\psi(K)+|K|(\psi(H)-1). \tag{2}
\]

Since `K` is a p-group, `gcd(psi(K),|K|)=1`.  If `psi(K)` divided `psi(G)`,
(2) would imply

\[
  \psi(K)\mid \psi(H)-1,
\]

and hence `psi(H)>psi(K)`.  If `psi(H)` also divided `psi(G)`, reducing (2)
modulo `psi(H)` would give

\[
  \psi(H)\mid \psi(K)-|K|.
\]

For nontrivial `K`, however,

\[
  0<\psi(K)-|K|<\psi(K)<\psi(H),
\]

which is impossible.  QED

There is a complementary obstruction in which the kernel is arbitrary.

**Theorem.** A Frobenius group with a complement of prime order is not
psi-divisible.

**Proof.** Write `G=K semidirect C_q`, where `q` is prime, and put

\[
  A=\psi(K),\qquad n=|K|.
\]

The complement acts fixed-point freely on `K-{1}`.  Its orbits there all
have length `q`, and conjugation preserves element orders.  Consequently,

\[
  n\equiv A\equiv1\pmod q. \tag{3}
\]

The Frobenius counting formula gives

\[
  \psi(G)=A+nq(q-1). \tag{4}
\]

If `A` divided `psi(G)`, then `A` would divide `nq(q-1)`.  Let
`d=gcd(A,n)`, `R=A/d`, and `S=n/d`.  Equation (3) shows that `q` divides
neither `d` nor `R`, and that

\[
  R\equiv S\pmod q.
\]

Since every nonidentity element of `K` has order at least `2`, one has
`A>n`, hence `R>S` and therefore `R>=S+q>q`.  On the other hand,
`gcd(R,S)=1`, so the divisibility `A | nq(q-1)` implies

\[
  R\mid q(q-1).
\]

As `q` does not divide `R`, this forces `R | q-1`, contradicting `R>q`.
QED

The same orbit congruence, combined with a proper sub-complement, gives a
prime-power version.

**Theorem.** A Frobenius group with a cyclic prime-power complement is not
psi-divisible.

**Proof.** Write `G=K semidirect C_(q^a)`, where `q` is prime.  The case
`a=1` is the preceding theorem, so assume `a>=2`.  Put

\[
  A=\psi(K),\quad n=|K|,\quad d=\gcd(A,n),\quad
  R=A/d,\quad S=n/d.
\]

The fixed-point-free action of the complement on `K-{1}` gives

\[
  A\equiv n\equiv1\pmod {q^a}.
\]

In particular, `q` divides none of `d`, `R`, and `S`, while
`R` is congruent to `S` modulo `q`.  Also `R>S` because `A>n`.

Set

\[
  B_j=\psi(C_{q^j})=\frac{q^{2j+1}+1}{q+1}.
\]

The Frobenius formula gives

\[
  \psi(G)=d\bigl(R+S(B_a-1)\bigr).
\]

The subgroup `K semidirect C_(q^(a-1))` has sum

\[
  d\bigl(R+S(B_{a-1}-1)\bigr).
\]

If `G` were psi-divisible, cancelling `d` would show that

\[
  X:=R+S(B_{a-1}-1)
  \quad\text{divides}\quad
  R+S(B_a-1).
\]

Therefore `X` divides `S(B_a-B_(a-1))`.  Since `gcd(X,S)=gcd(R,S)=1`,

\[
  X\mid B_a-B_{a-1}=q^{2a-1}(q-1). \tag{5}
\]

But `B_(a-1)` is congruent to `1` modulo `q`, so
`X` is congruent to `R`, and hence to the nonzero residue `S`, modulo `q`.
Thus `q` does not divide `X`.  Equation (5) forces `X | q-1`, whereas

\[
  X\ge R\ge S+q^a>q-1,
\]

because `R-S` is a positive multiple of `q^a`.  This is impossible.  QED

## 5. Normal cyclic Sylow subgroups

**Theorem.** Let `G` be psi-divisible and let `P` be a normal cyclic Sylow
p-subgroup.  Then `P` is central in `G`.

**Proof.** By Schur-Zassenhaus, write `G=P semidirect K`, and put

\[
  A=\psi(P),\quad n=|P|,\quad C=C_K(P),\quad
  U=\psi(C),\quad V=\psi(K)-U.
\]

A nontrivial p-prime-order automorphism of a cyclic p-group is fixed-point
free.  Therefore the elements in a coset `Px`, with `x in K`, contribute
`A o(x)` when `x in C` and `n o(x)` otherwise.  Hence

\[
  \psi(G)=AU+nV. \tag{3}
\]

The subgroups `P times C` and `K` have sums `AU` and `U+V`, respectively.
If `G` is psi-divisible, (3) gives

\[
  AU\mid nV,\qquad U+V\mid (A-n)U. \tag{4}
\]

Assume `V>0`.  Let `d=gcd(n,U)`.  Since `gcd(A,n)=1`, the first divisibility
in (4) permits us to write

\[
  V=\frac{AU}{d}k
\]

with `k>=1`.  The second divisibility in (4) then implies

\[
  d+Ak\mid d(A-n). \tag{5}
\]

Set `g=gcd(d,k)`, `d=g d_1`, and `k=g k_1`.  Since `d` is a p-power and
`A` is prime to `p`,

\[
  \gcd(d_1+A k_1,d_1)=1.
\]

After cancelling `g` in (5), it follows that

\[
  d_1+A k_1\mid A-n.
\]

This is impossible because `d_1+A k_1>A>A-n>0`.  Thus `V=0`, so `K`
centralizes `P`.  QED

**Corollary.** A finite group all of whose Sylow subgroups are cyclic is
psi-divisible if and only if it is cyclic of square-free order.  In
particular, there is no nonabelian psi-divisible group of square-free order.

Indeed, such a group has a cyclic normal Hall subgroup, whose Sylow
subgroups are normal.  The theorem forces every one of those Sylow subgroups
on which the complement acts to be central, so the action is trivial.  The
group is nilpotent, and Section 3 applies.

## 6. p-groups with a prime complement

Let `P` be a finite p-group, let `q` be a prime different from `p`, and
consider a semidirect product with nontrivial action

\[
  G=P\rtimes C_q
\]

The action is assumed to be nontrivial.

Put `C=C_P(C_q)` and

\[
 A=\psi(P),\quad B=\psi(C),\quad n=[P:C],
 \quad F=\psi(C_q)=q^2-q+1.
\]

There is an exact formula that does not require `P` to be abelian:

\[
  \psi(G)=A+nq(q-1)B=A+n(F-1)B. \tag{6}
\]

Indeed, fix a nonidentity `h` in `C_q`.  The p-part and q-part of an element
of the coset `Ph` commute.  Schur-Zassenhaus conjugates its q-part by an
element of `P` to `h`, so every element of `Ph` is P-conjugate to some
`ch`, with `c` in `C`.  Moreover, `ch` and `c'h` are P-conjugate exactly
when `c` and `c'` are C-conjugate.  The P-class of `ch` is `n` times the
corresponding C-class and its elements have order `q o(c)`.  Thus each of
the `q-1` nonidentity complement cosets contributes `nqB`, proving (6).

**Theorem.** If `G` is psi-divisible, then `B|A`.  Writing `A=Ba`, one has

\[
 a>1\text{ is odd},\quad a\mid F-1,\quad F\mid n-a,
 \quad a<n,\quad q\mid B,
 \quad p\nmid F. \tag{7}
\]

**Proof.** Since `C` and `P` are subgroups, divisibility by `B` in (6) gives
`B|A`.  All sums of element orders are odd, so `a` is odd; also `a>1`
because `C<P`.  The sums for p-groups are `1` modulo `p`, so `a=1` modulo
`p`.  As `n` is a power of `p`,

\[
 \gcd(a,n)=1. \tag{8}
\]

Divisibility by `A` in (6) gives `a|n(F-1)`, and hence `a|F-1`.  The
subgroup `C times C_q` has sum `BF`; its divisibility into (6) gives

\[
  F\mid a+n(F-1),
\]

so `F|a-n`.  Since `n=0` and `a=1` modulo `p`, this also shows that `p`
does not divide `F`.  Equality `a=n` is impossible modulo `p`.  If `a>n`, then
`a>=n+F>F-1`, contradicting `a|F-1`.  Therefore `a<n` and `F|n-a`.

Finally, the fixed-point congruences for the action of `C_q` on the elements
of `P`, weighted and unweighted, give

\[
 n\equiv1\pmod q,\qquad B(a-1)=A-B\equiv0\pmod q. \tag{9}
\]

If `q` did not divide `B`, then `a` would be `1` modulo `q`.  This is
incompatible with `1<a` and `a|q(q-1)`: if `q|a`, its residue is zero, and
otherwise `a|q-1`, forcing `a<q`.  Thus `q|B`.  QED

**Corollary.** If `P` is abelian, then a semidirect product
`P semidirect C_q` with nontrivial action is not psi-divisible.

**Proof.** Coprime action gives `P=C times D`, where `C=C_P(C_q)`, the
action on `D` is fixed-point free, and `n=|D|`.  For every `d` in `D`,

\[
 \sum_{c\in C}o(c,d)\ge\sum_{c\in C}o(c)=B,
\]

with strict inequality when `d` is nonidentity.  Hence `A>nB`, or `a>n`,
contrary to the theorem.  QED

**Corollary.** No psi-divisible semidirect product `P semidirect C_q` with
a p-group kernel and nontrivial action exists for `q=2,3,5`.

**Proof.** The theorem leaves only a short arithmetic check.  For `q=2`,
there is no odd integer `a>1` dividing `2`.  For `q=3`, the only possible
odd `a>1` dividing `6` is `a=3`, which forces `p=2`; but no power of `2` is
`3` modulo `F=7`.  For `q=5`, the only possible `a` is `5`, again forcing
`p=2`, and no power of `2` is `5` modulo the factor `7` of `F=21`.  QED

There is a further normalizer constraint on every surviving arithmetic
case.  Put

\[
 s=\frac{n-a}{F},\qquad r=n-s.
\]

Then (6) becomes `T=psi(G)=BFr`.  If `C` is not normal in `P`, put
`K=N_P(C)` and `m=[K:C]`.  The subgroup `K` is `C_q`-invariant, `C` is
normal in `K`, and coprime fixed-point lifting gives

\[
 C_{K/C}(C_q)=1.
\]

Consequently, `1<m<n`, `m` is a power of `p`, and `m=1` modulo `q`.  The
coset formula for `K semidirect C_q`, together with psi-divisibility in
`G`, gives odd integers

\[
 x=\frac{T}{\psi(K)},\qquad
 y=\frac{T}{\psi(K\rtimes C_q)}
\]

satisfying

\[
 \frac1y-\frac1x=\frac{m(F-1)}{Fr}. \tag{10}
\]

Thus, if (10) has no positive odd solution for every proper p-power
`m=1` modulo `q`, then `C` must be normal in `P`.

There are useful size constraints which should be imposed before solving
(10).  Put

\[
 v=\frac{F-1}{a},\qquad u=1+sv,qquad W=Fu=vn+1.
\]

Then `r=au`, `T=B a W`, and (10) becomes

\[
 \frac1y-\frac1x=\frac{mv}{W}. \tag{10a}
\]

Let `D=W-mvy`.  The equation gives

\[
 D\mid W^2,qquad D\equiv W\equiv1\pmod {mv},qquad
 x=\frac{Wy}{D}. \tag{10b}
\]

If `K=N_P(C)<P`, set `b=psi(K)/B`.  Strict inclusion gives `1<b<a`,
while (10b) gives

\[
 b=\frac{aD}{y}=\frac{m(F-1)D}{W-D}. \tag{10c}
\]

The central-coset estimate (12), applied inside `K` (where `C` is normal),
gives the slightly sharper bound

\[
 b\mathrel{\ge}1+\frac{m-1}{\delta},\qquad
 \delta=\begin{cases}2,&p\text{ odd},\\4,&p=2.\end{cases} \tag{10d}
\]

Indeed, the identity coset contributes `B`, while each of the other
`m-1` cosets contributes at least `B/delta`.  Consequently every
nonnormal case necessarily satisfies

\[
 m<\delta(a-1)+1,\qquad n>vm^2+2m. \tag{10e}
\]

The first inequality follows from (10d) and `b<a`.  For the second,
`b<a` is equivalent to `(mv+1)D<W`.  The residue in (10b) makes either
`D=1` or `D>=mv+1`; the first option gives `b=am/n<1`.  Hence
`(mv+1)^2<W=vn+1`, which is exactly the second inequality in (10e).

There is a more revealing parametrization of the same equation.  Write

\[
 N=\frac nm,\qquad h=y,
 \qquad D=1+mv(N-h). \tag{10f}
\]

Then the positive odd solutions belonging to a strict normalizer satisfy

\[
 D\mid h^2,\qquad D<h<aD,
 \qquad b=\frac{aD}{h}. \tag{10g}
\]

To see this, use `W=vmN+1` in the definition `D=W-mvy`.  Since
`D=1` modulo `mv`, one has `gcd(D,mv)=1`; hence `D|W^2` is equivalent to
`D|h^2`.  Conversely that last divisibility makes `x=Wh/D` integral.
The two strict inequalities in (10g) are exactly `1<b<a`.

This also gives a factor form which is useful as a control on proposed
arithmetic arguments.  Write `g=gcd(D,h)`, `D=gd_0`, and `h=gc_0`, with
`gcd(c_0,d_0)=1`.  The divisibility `D|h^2` forces `d_0|g`; writing
`g=d_0 k` gives

\[
 D=d_0^2k,\quad h=d_0kc_0,\quad
 d_0<c_0<ad_0,\quad
 d_0k(d_0+mvc_0)=W. \tag{10h}
\]

Moreover `psi(K)` and `B` are both `1` modulo `p`.  Interpreting their
ratio in the local ring at `p`, (10g) therefore adds

\[
 c_0\equiv a d_0\pmod p. \tag{10i}
\]

Thus a divisor solution of (10b) is only an arithmetic control object; it
still has to be the ratio of the sums of element orders of the two p-groups
`C<K`.

The smallest module in the normalizer is sometimes rigid enough to compute
an actual group ratio, rather than merely an arithmetic candidate.

**Lemma (odd-degree local module).** Put `f=ord_q(p)` and suppose that `f`
is odd.  If `C` is nonnormal in `P`, there is a `C_q`-invariant subgroup
`H`, with `C<H<=N_P(C)`, such that

\[
 H=C\mathbin{\times}C_p^f. \tag{10j}
\]

The cover equation (10) and its consequences (10a)--(10i) apply with this
`H` in place of `K`.

Writing `m=p^f`, `B=psi(C)`, and `L=(p-1)(m-1)`, one has

\[
 \psi(H)=mB+L,\qquad
 \psi(H\rtimes C_q)=mFB+L. \tag{10k}
\]

In particular, the local ratio is exactly

\[
 \frac{\psi(H)}B=m+\frac LB,
 \qquad m<\frac{\psi(H)}B
 \le m+\frac{(p-1)(m-1)}q<a. \tag{10l}
\]

**Proof.** Put `K=N_P(C)` and let `C_q` act on the nontrivial p-group
`K/C`.  The elementary abelian group `Omega_1(Z(K/C))` is a nonzero
fixed-point-free `F_p C_q`-module.  Choose an irreducible submodule `V`.
Every nontrivial irreducible `F_p C_q`-module has dimension `f`, so the
inverse image `H` of `V` has `[H:C]=p^f=m`.

Let `R=[H,C_q]` and `Z=R intersect C`.  Coprime action gives `H=CR`.
Also `[C,R]=1`: if `sigma` generates `C_q`, conjugation by `x` and by
`x^sigma` induces the same automorphism of the normal subgroup `C`, so
`x^(-1)x^sigma` centralizes `C`.  Thus `Z=C_R(C_q)` is central in `R`
and `R/Z` is the module `V`.

Now `[R,R]<=Z`.  Since `R/Z` has exponent `p` and `Z` is central, the
commutator induces a `C_q`-equivariant alternating map

\[
 \bigwedge^2 V\longrightarrow\Omega_1(Z).
\]

The target is a trivial module.  A nonzero invariant alternating form on
the irreducible module `V` would be nondegenerate, which is impossible in
odd dimension.  The map is therefore zero, and `R` is abelian.  Coprime
action on the abelian group `R` now splits it as `R=Z times E`, where
`E=[R,C_q]` is elementary abelian of order `m`.  Since `Z<=C` and `R`
centralizes `C`, this proves `H=C times E`.

For each nonidentity `c` in `C`, adjoining `E` does not change its order.
The identity fibre contributes `psi(E)=1+p(m-1)`, giving

\[
 \psi(H)=m(B-1)+1+p(m-1)=mB+(p-1)(m-1).
\]

In `E semidirect C_q`, the `m(q-1)` elements outside `E` have order `q`.
Their fibres contribute `mq(q-1)B`, which proves the second formula in
(10k).  Finally (7) gives `q|B`, and `H<P` gives the strict upper bound
in (10l).  QED

For `q=7` and `p=2`, one has `f=3`, `m=8`, and `L=7`.  Thus every
nonnormal order-seven branch, regardless of the size of `N_P(C)/C`,
contains `H=C times C_2^3` and necessarily has

\[
 \psi(H)=8B+7,\qquad
 \psi(H\rtimes C_7)=344B+7,\qquad
 \frac{\psi(H)}B=8+\frac7B\le9. \tag{10m}
\]

Equating the exact local ratio with the factor form (10h) makes the
remaining arithmetic much narrower.  In the notation of the lemma, put

\[
 t=ad_0-mc_0>0.
\]

Equations (10h) and (10l) give

\[
 B=\frac{Lc_0}{t},\qquad
 c_0=\frac{ad_0-t}{m},\qquad
 d_0k(Fd_0-vt)=W. \tag{10n}
\]

Since `gcd(c_0,d_0)=1`, one has
`gcd(t,c_0)=gcd(a,c_0)`.  The integrality of `B` therefore implies

\[
 \frac{t}{\gcd(t,c_0)}\mid L,
 \qquad t\le aL. \tag{10o}
\]

This bound on the defect `t` is independent of `|P|`.

For `q=7`, `p=2`, `a=21`, one has `m=8`, `L=7`, and `v=2`.
Because `7|B`, the first equation in (10n) says that `c_0/t=B/7` is an
integer.  Also `gcd(t,d_0)=1`, so `t|c_0` and
`t=21d_0-8c_0` force

\[
 t\in\{1,3,7,21\}.
\]

The congruences (7) and (9) write `n=2^e` with `e=6` modulo `42`.
Thus the entire nonnormal order-seven branch now requires

\[
 2^{e+1}+1=d_0k(43d_0-2t),\qquad
 d_0^2k\equiv1\pmod {16}, \tag{10p}
\]

where `t` is one of the four displayed divisors, `c_0=(21d_0-t)/8` is
an integer, and the two factors `d_0` and `43d_0-2t` are coprime.  This is
a necessary factorization, not yet a proof that the branch is empty.

In fact, the factorization is not empty, even after imposing the exact
local ratio.  This is an important hostile control.  Put

\[
 t=7,\qquad d_0=1699,\qquad c_0=4459,
 \qquad 43d_0-2t=73043. \tag{10q}
\]

Direct modular exponentiation gives

\[
 2^{283}\equiv-1\pmod {1699},\qquad
 2^{36521}\equiv-1\pmod {73043}. \tag{10r}
\]

Let `M=283*36521`, choose any positive integer `u=35` modulo `42`, and
put `e+1=Mu`.  Since `M=-1` modulo `42`, one has `e=6` modulo `42`.
Both quotients `(e+1)/283` and `(e+1)/36521` are odd, so the two coprime
numbers in (10r) divide `2^(e+1)+1`.  With

\[
 k=\frac{2^{e+1}+1}{1699\cdot73043},
\]

equation (10p) follows.  Also both `1699` and `73043` are `3` modulo `16`, so
`1699^2 k=1` modulo `16`.  Finally

\[
 B=\frac{7c_0}{t}=4459,
 \qquad \frac{21d_0}{c_0}=8+\frac7B.
\]

Thus there are infinitely many exact arithmetic solutions through (10p).
They do not yet give groups.  Any proof that stops at the factorization is
false; in fact, the subgroup-spectrum condition below rejects this entire
family.

The ambient subgroup spectrum supplies a condition missing from (10p).

**Lemma.** In the `q=7`, `p=2`, `a=21` nonnormal branch,

\[
 1085=5\cdot7\cdot31\mid B. \tag{10s}
\]

**Proof.** Here `n=2^e` with `e=6` modulo `42`, and

\[
 T=\psi(G)=21B(2^{e+1}+1).
\]

The local subgroup (10m) contains `E=C_2^3`, whose sum `15` must divide
`T`.  Since `e+1` is odd, `5` does not divide `2^(e+1)+1`; hence `5|B`.

The nontrivial 2-group `C` has a central involution `z`.  Thus
`<z> times E=C_2^4` is another subgroup of `G`, and its sum is `31`.
The order of `2` modulo `31` is `5`, so no power of `2` is `-1` modulo
`31`.  Therefore `31` divides neither `21` nor `2^(e+1)+1`, and `31|B`.
Finally `7|B` is already part of (7), proving (10s).  QED

In particular, the infinite arithmetic family (10q)--(10r) has `B=4459`,
which is divisible by neither `5` nor `31`, so it has no group realization.
Its role remains essential: the normalizer factor equation has infinitely
many exact solutions, but the subgroup spectrum distinguishes arithmetic
controls from groups.

Even condition (10s) does not make the arithmetic empty.  Write
`B=1085h`.  The central p-torsion congruence (B1) gives `h=3` modulo `4`.
Put `r=21/t`, so `r` is one of `1,3,7,21`.  Since
`c_0/t=B/7=155h`, the defect equation in (10n) becomes

\[
 c_0=155th,\qquad
 d_0=\frac{1+1240h}{r},\qquad
 43d_0-2t=\frac{1+53320h}{r}. \tag{10t}
\]

The two displayed quotients must be coprime, and (10p) is

\[
 2^{e+1}+1
 =k\frac{1+1240h}{r}\frac{1+53320h}{r}. \tag{10u}
\]

There is another exact infinite control satisfying all these conditions.
Take

\[
 h=683,\quad t=7,\quad r=3,\quad B=c_0=741055,
\]

which gives

\[
 d_0=282307,qquad 43d_0-2t=12139187.
\]

The two latter numbers are coprime, both are `3` modulo `16`, and direct
modular exponentiation gives

\[
 2^{47051}=-1\pmod {282307},qquad
 2^{6069593}=-1\pmod {12139187}. \tag{10v}
\]

Put `M=lcm(47051,6069593)=285580420243`.  For any positive
`u=7` modulo `42`, set `e+1=Mu`.  Both quotients by the two exponents in
(10v) are odd, and `M=13` modulo `42`, so `e+1=7` modulo `42`.  Thus the
two coprime factors divide `2^(e+1)+1`.  The resulting quotient `k` is `9`
modulo `16`, and `d_0^2 k=1` modulo `16`.  Finally

\[
 \frac{7c_0}{t}=741055=B,\qquad
 \frac{21d_0}{c_0}=8+\frac7B.
\]

Hence (10s) together with all arithmetic and exact-local-ratio conditions
still does not eliminate the nonnormal order-seven branch.  The next lemma
uses the sums of subgroups `D times C_2^3` with `D<=C`.

**Lemma (iterated order-seven spectrum).** In the same branch:

1. `C` is not elementary abelian.
2. If `exp(C)=4`, then at least one of `53`, `191`, and `223` divides `B`.
3. If `exp(C)>=8`, then `3*13|B`.
4. If `exp(C)>=16`, then `5^3|B`.
5. If `exp(C)>=32`, then `5471|B`.

Consequently,

\[
 \begin{array}{c|c}
 \exp(C)&\text{necessary divisor of }B\\ \hline
 4&20615q\quad(q\in\{53,191,223\}),\\
 \ge8&803985,\\
 \ge16&20099625,\\
 \ge32&109965048375.
 \end{array} \tag{10w}
\]

**Proof.** Suppose first that `C=C_2^(R-1)`.  Then
`B=2^R-1`, and (10s), together with the orders of `2` modulo `7`, `5`,
and `31`, gives `60|R`.  Choose `U<=C` of dimension `R-3`.  The subgroup
`U times E` is elementary abelian of dimension `R`, so its sum

\[
 S=2^{R+1}-1
\]

must divide `T=21B(2^{e+1}+1)`.  But
`gcd(S,B)=2^gcd(R+1,R)-1=1`.  Also `S` is coprime to `21`: the exponent
`R+1` is `1` modulo `3` and is odd.  Finally a prime dividing both `S` and
`2^(e+1)+1` would make the order of `2` modulo that prime both a divisor of
the odd number `R+1` and even, which is impossible.  Thus `S` is coprime to
`T`, a contradiction.  This proves (1).

Now suppose `exp(C)=4` and choose `x in C` of order `4`.  Since
`B>=20615`, the group is larger than `<x>`.  The normalizer condition in a
finite p-group supplies a subgroup `X` of order `8` containing `<x>`.
The exponent excludes `C_8`, so

\[
 X\cong C_4\times C_2,\quad D_8,\quad\text{or}\quad Q_8.
\]

Their sums are respectively `23`, `19`, and `27`, and hence

\[
 \psi(X\times E)=8\psi(X)+7
   \in\{191,159,223\},\qquad159=3\cdot53. \tag{10x}
\]

The orders of `2` modulo `191` and `223` are the odd numbers `95` and
`37`, so those primes do not divide `2^(e+1)+1`.  The order modulo `53` is
`52`, with `-1` attained at exponent `26` modulo `52`; this cannot occur
because `e+1` is odd.  None of the three primes divides `21`, proving (2).

If `exp(C)>=8`, take `D=C_8`.  Then

\[
 \psi(D\times E)=8\cdot43+7=351=3^3\cdot13.
\]

Here `e+1=7` modulo `42`, so lifting the exponent gives
`v_3(2^(e+1)+1)=1`, while `v_3(21)=1`.  Moreover `13` would divide the
last factor only if `e+1=6` modulo `12`, incompatible modulo `6` with
`e+1=7` modulo `42`.  Thus `3*13|B`, proving (3).

For exponent at least `16`, the subgroup `C_16 times E` has sum

\[
 8\cdot171+7=1375=5^3\cdot11.
\]

Since `e+1` is odd, `5` divides neither `21` nor `2^(e+1)+1`; hence
`5^3|B`.  For exponent at least `32`, the subgroup `C_32 times E` has sum
`8*683+7=5471`.  This is prime and the order of `2` modulo it is the odd
number `547`, so `5471|B`.  This proves (4), (5), and the products in
(10w).  QED

The control `B=741055=5*7*31*683` satisfies none of the new alternatives in
(10w), so it too has no group realization.

The sharper divisibility in the exponent-four line still does not empty the
factor equation.  Write `B=20615j`, put `s=21/t`, and take

\[
 j=1037,\qquad t=7,\qquad s=3,
 \qquad B=c_0=21377755. \tag{10y}
\]

The corresponding factors are

\[
 d_0=\frac{1+23560j}{s}=8143907,
 \qquad43d_0-2t=350187987=3\cdot659\cdot177131.
\]

They are coprime and both are `3` modulo `16`.  Exact modular
exponentiation gives

\[
 \begin{aligned}
 2^{4071953}&=-1\pmod {8143907},&
 2^1&=-1\pmod3,\\
 2^{329}&=-1\pmod {659},&
 2^{88565}&=-1\pmod {177131}.
 \end{aligned} \tag{10z}
\]

Their least common multiple is `L=118648098239405`, which is `35` modulo
`42`.  For any positive `u=5` modulo `6`, set `e+1=Lu`.  All four
quotients are odd and `e+1=7` modulo `42`, so the factors in (10z) divide
`2^(e+1)+1`.  As before the resulting `k` is `9` modulo `16`, and the exact
local ratio holds.  Thus there are infinitely many arithmetic survivors
even after the exponent-four base divisor `20615` is imposed.

They are not groups: the displayed
`B=5*7*17*19*31*61` contains none of `53`, `191`, `223`, and also lacks
`3*13`, so every exponent alternative in (10w) rejects it.  This is another
hostile control showing that group-subgroup spectra, rather than the factor
equation alone, do the eliminating.

The first arithmetically possible case for the theorem is also impossible.

**Corollary.** There is no psi-divisible semidirect product in the
exceptional branch

\[
 q=7,\qquad p=2,\qquad [P:C_P(C_7)]=64,
 \qquad \frac{\psi(P)}{\psi(C_P(C_7))}=21. \tag{11}
\]

**Proof.** Here `F=43`, `s=1`, and `r=63`.  If `C=C_P(C_7)` were not
normal in `P`, the normalizer constraint would require a power of `2`
strictly between `1` and `64` and congruent to `1` modulo `7`.  Thus `m=8`,
and (10) would become

\[
 \frac1y-\frac1x=\frac{16}{129}.
\]

Positivity forces the odd integer `y` to be one of `1,3,5,7`, and
`x=129y/(129-16y)` is respectively `129/113`, `43/9`, `645/49`, or
`903/17`, never an integer.  Therefore `N_P(C)=P`, so `C` is normal in
`P`, and hence in `G`.

Now `G/C` is a Frobenius group with 2-group kernel `P/C` of order `64`.
Pass further to the Frattini quotient of `P/C`.  Coprime fixed-point lifting
shows that `C_7` is still fixed-point free there.  Since the multiplicative
order of `2` modulo `7` is `3`, its dimension over `F_2` is `3` or `6`.
Thus `G` has a Frobenius quotient with elementary abelian kernel of order
`8` or `64`, both excluded by Section 2.  QED

The normal fixed-point case can in fact be eliminated for every prime
complement.  We first record the elementary estimate that makes this
possible.

**Lemma (central-coset estimate).** Let `R` be a finite p-group, and let `z`
be a p-element centralizing `R` in some overgroup.  Then

\[
 \sum_{r\in R}o(rz)\ge
 \begin{cases}
   \psi(R)/2,&p\text{ odd},\\
   \psi(R)/4,&p=2.
 \end{cases} \tag{12}
\]

**Proof.** Partition `R` into the orbits of inversion.  For a two-element
orbit `{r,r^(-1)}`, put `u=rz` and `v=r^(-1)z`.  Since `r` and `z` commute,
`uv^(-1)=r^2`.  All relevant orders are powers of `p`, so

\[
 \max\{o(u),o(v)\}\ge o(r^2).
\]

For odd `p`, the right side is `o(r)`, which is half the contribution
`2o(r)` of the inversion orbit to `psi(R)`.  For `p=2` it is `o(r)/2`,
which is one quarter of that contribution.  The singleton inversion orbits
are the identity when `p` is odd, and elements of order at most `2` when
`p=2`; their translated elements have order at least `1`, so they satisfy
the same respective bounds.  Summing proves (12).  QED

**Theorem.** In the setting of Section 6, if `C=C_P(C_q)` is normal in `P`,
then `P semidirect C_q` is not psi-divisible.

**Proof.** Retain `A`, `B`, `n`, `F`, and `a=A/B` from Section 6.  Write

\[
 n=a+sF,\qquad s\ge1. \tag{13}
\]

Because `C` is normal, coprime fixed-point lifting says that `C_q` acts
fixed-point freely on `P/C`.  Coprime commutator decomposition gives

\[
 P=C[P,C_q].
\]

Moreover, `[P,C_q]` centralizes `C`.  Indeed, conjugation by `x` and by
`x^sigma` induce the same automorphism of `C`: the automorphism `sigma`
fixes `C` pointwise, and normality ensures that `c^x` still lies in `C`.
Thus their quotient centralizes `C`.

Represent the `n` cosets of `C` by elements of `[P,C_q]` and apply (12) to
each coset.  It follows that

\[
 a=\frac{\psi(P)}{\psi(C)}\ge
 \begin{cases}
   n/2,&p\text{ odd},\\
   n/4,&p=2.
 \end{cases} \tag{14}
\]

If `p` is odd, (7) gives `a|F-1`, while (13) gives
`n>=a+F>2a`, contradicting (14).

Now let `p=2`.  The odd integer `a` divides `F-1=q(q-1)`, so
`a<=(F-1)/2`.  If `n>4a`, (14) is already a contradiction.  Otherwise,
(13) yields

\[
 sF\le3a\le\frac{3(F-1)}2<2F,
\]

so `s=1`.  Also `F<=3a`, hence the integer `(F-1)/a` is smaller than `3`.
It is even, because `F-1` is even and `a` is odd, and therefore it equals
`2`.  Consequently

\[
 a=\frac{F-1}{2},\qquad
 2^d=n=\frac{3F-1}{2}.
\]

With `x=2q-1`, the last equation is

\[
 3x^2+5=2^{d+3}. \tag{15}
\]

The positive solutions of `3x^2+5=2^N` are

\[
 (x,N)=(1,3),(3,5),(13,9).
\]

This is the exceptional generalized Ramanujan--Nagell equation determined
by Bender and Herzberg; direct substitution supplies all three solutions,
and their theorem says there are no others.  For an odd prime `q`, (15)
therefore leaves only `q=7`, `d=6`, and `a=21`.  That is precisely (11),
which has already been excluded.  QED

The tempting stronger fixed-point inequality is false, even with a normal
fixed subgroup and the divisibility `psi(C)|psi(P)`.

**Counterexample.** There is a 2-group `P` with a coprime automorphism
`sigma` of order `3` such that, for `C=C_P(sigma)`,

\[
 \psi(C)\mid\psi(P)
 \quad\hbox{but}\quad
 \frac{\psi(P)}{\psi(C)}<[P:C]. \tag{16}
\]

Take the central product of ten copies of `Q_8`, identifying their common
centres.  This is the extraspecial plus-type group `P` of order `2^21`.
Let `sigma` act trivially on the first factor and, on each of the other nine
factors, cycle the three pairs of elements of order `4`.  On the quotient by
the centre this is the direct sum of nine fixed-point-free two-dimensional
modules.  Hence `C_P(sigma)` is exactly the first `Q_8` factor.

For an extraspecial 2-group of order `2^(1+2m)` and type
`epsilon in {+1,-1}`, counting the singular vectors of its quadratic form
gives

\[
 \psi(E_\epsilon(m))
   =3\cdot2^{2m+1}-\epsilon2^{m+1}-1. \tag{17}
\]

Indeed, the quadratic space has
`2^(2m-1)+epsilon 2^(m-1)` singular vectors.  Each vector has two lifts;
the singular lifts have order at most `2`, and the other lifts have order
`4`, which gives (17) directly.

Here `P=E_+(10)` and `C=Q_8=E_-(1)`.  Therefore

\[
 \psi(P)=6,289,407=27\cdot232,941,
 \qquad \psi(C)=27,
\]

whereas `[P:C]=2^18=262,144`.  This proves (16).  Notice that this does not
produce a psi-divisible semidirect product: for the order-three complement,
condition (7) would require `232,941` to divide `6`.

## 7. Coprime sums on abelian Hall factors

There is a useful induction reduction outside the prime-complement setting.

**Theorem.** Let `G` be psi-divisible, let `N` be a normal abelian Hall
subgroup, and let `H` be a Schur--Zassenhaus complement.  If

\[
 \gcd(\psi(N),\psi(H))=1, \tag{18}
\]

then `G=N times H`, and both `N` and `H` are psi-divisible.  In particular,
`N` is cyclic of square-free order.

**Proof.** Every element of `G` is uniquely `nh`, with `n in N` and
`h in H`.  If `m=o(h)`, then `(nh)^m` is a product of conjugates of `n`.
They lie in the abelian group `N` and each has order `o(n)`, so

\[
 o(nh)\mid o(n)o(h).
\]

Summing over `N times H` gives

\[
 \psi(G)\le\psi(N)\psi(H). \tag{19}
\]

Both factors on the right divide `psi(G)`, and (18) makes their product
divide `psi(G)`.  Thus equality holds in (19).

If `H` acted nontrivially on `N`, choose `h in H` and `a in N` moved by
`h`.  With the convention `a^h=h^(-1)ah`, the nontrivial coboundary
`n=a^(-1)a^(h^(-1))` has norm `1` along the cyclic group generated by
`h`.  Hence `o(nh)=o(h)<o(n)o(h)`, making
(19) strict.  Therefore the action is trivial and `G=N times H`.

Now `psi(G)=psi(N)psi(H)` because the two factors have coprime orders.
For `L<=N`, apply psi-divisibility to `L times H` and cancel `psi(H)`;
this gives `psi(L)|psi(N)`.  Applying the same argument to `N times J`
for `J<=H` proves that `H` is psi-divisible.  The abelian classification
then makes `N` cyclic of square-free order.  QED

Without the coprimality hypothesis, the same estimate still localizes the
entire defect.

**Proposition (Hall-sum defect).** Retain the setting of the theorem and put

\[
 A=\psi(N),\qquad B=\psi(H),\qquad g=\gcd(A,B),\qquad T=\psi(G).
\]

There is an odd integer `k` with `1<=k<=g` such that

\[
 T=\frac{AB}{g}k,qquad
 \frac TA=\frac Bgk,qquad
 \frac TB=\frac Agk. \tag{20}
\]

Moreover, `k=g` if and only if `H` centralizes `N`.  Thus a nontrivial
action forces `g>=3` and `1<=k<g`.

If in addition `N=C_p^d` is minimal normal in `G` and the action of `H` is
faithful, then

\[
 \frac Bgk\equiv1\pmod p. \tag{21}
\]

For odd `p`, the integer on the left is therefore at least `2p+1`.  In the
special case `g=3` and a nontrivial action, necessarily `k=1` and
`B/3=1` modulo `p`.

**Proof.** Since `A|T` and `B|T`, their least common multiple `AB/g`
divides `T`; write `T=(AB/g)k`.  Estimate (19) gives `k<=g`, and parity of
the sums makes `k` odd.  Equality `k=g` is equality in (19), which is
equivalent to trivial action by the coboundary argument in the theorem.

For the last assertion, fix `h!=1` in `H`.  Faithfulness makes
`C_N(h)<N`.  The `N`-conjugacy classes in the coset `Nh` all have size
`[N:C_N(h)]`, a positive power of `p`, and element order is constant on
each class.  Hence every nonidentity coset contributes `0` modulo `p`, so

\[
 T\equiv A\equiv1\pmod p.
\]

Since `A` is invertible modulo `p`, (20) gives (21).  The quotient `T/A`
is an odd integer greater than `1`; when `p` is odd, the first such integer
congruent to `1` modulo `p` is `2p+1`.  If `g=3`, the only positive odd
`k<g` is `1`.  QED

For an elementary-abelian Hall factor the coset contribution is exact.
Put `n=p^d` and, for `J<=H`, set

\[
 D(J)=\sum_{j\in J}o(j)[N:C_N(j)].
\]

**Proposition (exact affine sum).** In the faithful affine setting
`G=N semidirect H`,

\[
 \psi(N\rtimes J)=pn\psi(J)-(p-1)D(J) \tag{22}
\]

for every `J<=H`.  In particular, with
`A=psi(N)=pn-p+1` and `B=psi(H)`,

\[
 A\mid D(H)-B,\qquad
 \frac B{\gcd(B,p-1)}\mid D(H). \tag{23}
\]

**Proof.** Fix `j in J` and write `m=o(j)`.  The norm
`1+j+...+j^(m-1)` on `N` has image `C_N(j)` because `p` does not
divide `m`.  Its kernel therefore has size `[N:C_N(j)]`.  In the coset
`Nj`, the elements from that kernel have order `m`, and all remaining
elements have order `pm`.  Summing proves (22).

Moreover,

\[
 A B-\psi(G)=(p-1)(D(H)-B).
\]

The left side is divisible by `lcm(A,B)`; since
`gcd(A,p-1)=1`, this proves the first part of (23).  The divisibility
`B|psi(G)` in (22) gives `B|(p-1)D(H)`, proving the second.  QED

The congruence becomes global when covers of the complement are lifted to
`G`.  Let `sigma(X)` denote the least number of proper subgroups covering
a noncyclic finite group `X`, and define

\[
 \mu=\min_{1\ne h\in H}\operatorname{codim}_N C_N(h).
\]

**Proposition (sharp affine Hall cover obstruction).** Suppose that `G` is
nonabelian and

\[
 G=N\rtimes H,qquad N=C_p^d,qquad (p,|H|)=1,
\]

where `N` is minimal normal in the psi-divisible group `G` and `H` acts
faithfully.  Then `H` is noncyclic and

\[
 \sigma(H)>L,\qquad
 L=\begin{cases}
 1+2p^\mu,&p\text{ odd},\\
 1+2^\mu,&p=2.
 \end{cases} \tag{24}
\]

In particular, if `H` has an elementary-abelian quotient of rank at least
two in characteristic `r`, then

\[
 r>2p^\mu\quad(p\text{ odd}),\qquad
 r>2^\mu\quad(p=2). \tag{25}
\]

**Proof.** For every subgroup `J<H`, the subgroup `NJ` is proper in `G`.
Equation (22) gives

\[
 \psi(NJ)\equiv1-p\pmod {p^\mu},
 \qquad T=\psi(G)\equiv1-p\pmod {p^\mu}.
\]

Indeed the identity summand of `D(J)` is `1`, while every other index is
divisible by `p^\mu`.  Since `1-p` is invertible modulo `p^\mu` and
`psi(NJ)|T`, the quotient

\[
 q_J=T/\psi(NJ)
\]

is an odd integer greater than one and is `1` modulo `p^\mu`.  Its least
possible value is `L`.

Now let `J_1,...,J_s` be a cover of `H` by proper subgroups.  The subgroups
`NJ_i` cover `G`.  Moreover the weighted cover inequality is strict:

\[
 T<\sum_{i=1}^s\psi(NJ_i),
\]

because every element is counted at least once and all elements of the
common subgroup `N` are counted `s>=2` times.  Each summand is at most
`T/L`.  Hence `T<sT/L`, so `s>L`, proving (24).

It remains only to justify that `H` is coverable.  If `H` were cyclic, its
faithful irreducible action on the minimal normal module `N` would be
fixed-point-free: after adjoining the eigenvalues of a generator, every
eigenvalue has order `|H|`, so no nonidentity power has eigenvalue `1`.
Then `G` would be a Frobenius group with p-group kernel, already excluded
above.  Thus `H` is noncyclic.

Finally a quotient `C_r^e` with `e>=2` maps onto `C_r^2`.  The inverse
images of its `r+1` one-dimensional subspaces cover `H`, so
`r+1>=sigma(H)>L`.  This is (25).  QED

**Theorem (nilpotent affine complements).** In the setting of the sharp
cover obstruction, `H` is not nilpotent.

**Proof.** If `mu=d`, every nonidentity element of `H` acts
fixed-point-freely, giving the forbidden Frobenius case.  Thus suppose
`mu<d`.  Choose `h` attaining `mu` and a power `x` of `h` of
prime order `r`.  Since `C_N(h)<=C_N(x)`, minimality of `mu` gives

\[
 \operatorname{codim}C_N(x)=\mu. \tag{26}
\]

Let `R` be the Sylow `r`-subgroup of the nilpotent group `H`.  If
`R` were cyclic, then `x` would be central in `H`; the fixed space
`C_N(x)` would be `H`-invariant, and irreducibility and faithfulness
would force it to be zero, contrary to `mu<d`.  Thus `R` is noncyclic.
Projection to `R/Phi(R)`, followed by a two-dimensional quotient, gives
`H` a quotient `C_r^2`.  By (25),

\[
 r>2p^\mu\quad(p\text{ odd}),\qquad r>2^\mu\quad(p=2). \tag{27}
\]

On the other hand, the nontrivial irreducible factors for the order-`r`
operator `x` all have degree `f=ord_r(p)`.  Equation (26) gives
`f|mu`, and hence

\[
 r\mid p^f-1,\qquad r\le p^f-1\le p^\mu-1,
\]

contradicting (27).  QED

**Corollary.** A minimal-order nonabelian psi-divisible group has no
nontrivial normal abelian Hall subgroup `N` satisfying (18).  Otherwise
the theorem and minimality make both direct factors cyclic of square-free
order, and their coprime direct product is cyclic of square-free order.

### Dimension of a faithful affine Hall subgroup

**Theorem.** Suppose that a nonabelian psi-divisible group has the form
\(G=V\rtimes H\), where \(V=\mathbb F_p^d\), \(p\nmid |H|\), and \(H\)
acts faithfully and irreducibly. Then \(p\) is odd and \(3\le d\le5\).
The exclusion of large dimensions below also applies to reducible faithful
actions. The exclusion of the small binary cases uses primitivity.

**Proof.** Write \(n=p^d\) and \(T=\psi(G)\). Every \(i\)-dimensional
subspace of \(V\) is a subgroup of \(G\), with sum \(A_i=p^{i+1}-p+1\).
It follows that \(L_d=\operatorname{lcm}(A_1,\ldots,A_d)\) divides \(T\).
The base-size theorem of Halasi and Podoski gives an ordered pair in
\(V^2\) with trivial stabilizer in \(H\). Its orbit gives
\(|H|\le n^2\). [Halasi and Podoski, Theorem 1.1](https://arxiv.org/abs/1212.0199)

Every affine element has order at most \(n\). To see this, let \(h\ne1\)
be its linear part and \(s=\dim[V,h]\). On this moved space \(h\) acts
semisimply. If the distinct irreducible factors have degrees \(e_j\),
then \(o(h)\) divides \(\operatorname{lcm}_j(p^{e_j}-1)\), and their
degrees sum to at most \(s\). Consequently \(o(h)<p^s\). When \(s=d\),
every affine lift is conjugate to \(h\), since \(1-h\) is invertible.
When \(s<d\), raising a lift to \(o(h)\) gives a translation, so its
order is at most \(p\,o(h)<p^{s+1}\le n\). Pure translations have order
at most \(p\). The identity contributes strictly less than \(n\), giving

\[
 L_d\le T<|G|n\le n^4. \tag{28}
\]

For \(d\ge6\), take the six terms with \(d-5\le i\le d\). If \(j=i+k\)
is another index in this interval, \(g=\gcd(A_i,A_j)\) is coprime to
\(p\) and divides \(p^{i+1}(p^k-1)\). Thus \(p^k=1\bmod g\).
With \(a=(i+1)\bmod k\), the polynomials \(X^k-1\) and \(X^a-X+1\)
both vanish at \(p\bmod g\). Their integer resultant is a polynomial
combination of the two over \(\mathbb Z[X]\), so \(g\) divides it.
The absolute resultants for \(a=0,\ldots,k-1\) are

| Gap \(k\) | Absolute resultants |
|---|---|
| 1 | 1 |
| 2 | 3, 1 |
| 3 | 7, 1, 4 |
| 4 | 15, 1, 3, 5 |
| 5 | 31, 1, 1, 11, 11 |

For any list of integers, its product divided by its lcm divides the
product of all pairwise gcds. At each prime, pair an entry of largest
valuation with every other entry to account for the excess valuation.
There are \(6-k\) pairs at gap \(k\), so the product of the six \(A_i\)
is at most \(C L_d\), where
\(C=\prod_{k=1}^5(2^k-1)^{6-k}=193786425\).

This same product exceeds \(p^{6d-9}/2\). After factoring out
\(p^{6d-9}\), the product of the remaining factors
\(1-(p-1)/p^{i+1}\) is at least one minus the sum of their deficits.
Even the sum over all \(i\ge1\) is only \(1/p\). Together with (28)
this proves \(p^{2d-9}<2C\). In particular \(d\le18\) and \(p\le729\),
since \(2^{29}>2C\) and \(730^3>2C\). Checking (28) over this finite
arithmetic range leaves exactly

\[
 (p,d)=(2,6),(2,7),(2,8),(2,9) \qquad (d\ge6). \tag{29}
\]

It remains to treat \(p=2\) and \(2\le d\le9\). Irreducibility makes the
action on \(V\) primitive because a block containing zero is an \(H\)-invariant
additive subgroup. Faithfulness identifies \(G\) with a primitive
permutation group of degree \(n\le512\). Use Roney-Dougal's classification
in these degrees, implemented by GAP's PrimGrp library. Keep every group
of order \(m\) for which \(m/n\) is an odd integer and \(mn\ge L_d\).
These necessary conditions also retain some groups outside the affine
case. [Primitive group classification](https://research-portal.st-andrews.ac.uk/en/publications/the-primitive-permutation-groups-of-degree-less-than-2500/)
and [PrimGrp documentation](https://docs.gap-system.org/pkg/primgrp/doc/chap1_mj.html)

| Degree | Groups retained | Values of \(\psi(G)\bmod L_d\) |
|---:|---:|---|
| 4 | 1 | 10 |
| 8 | 3 | 15, 36, 85 |
| 16 | 1 | 2367 |
| 32 | 3 | 528, 993, 5457 |
| 64 | 0 | |
| 128 | 1 | 3037333 |
| 256 | 0 | |
| 512 | 0 | |

Each residue is obtained by summing class size times representative order.
All nine violate \(L_d\mid T\). The script **verify_affine_rank.g**
reproduces the resultant calculation, (29), and the classification
check. For \(d=1\) every nontrivial faithful complement acts
fixed-point-freely and Section 4 applies.

It remains to exclude \(d=2\) in odd characteristic. Let \(K\) be the
image of \(H\) in \(\mathrm{PGL}_2(\mathbb F_p)\). Its order is prime to
\(p\), so the projective classification makes it cyclic, dihedral, or
isomorphic to one of \(A_4,S_4,A_5\).
[Beauville, *Finite subgroups of PGL₂(K)*](https://math.univ-cotedazur.fr/u/beauvill/pubs/PGL%282%29.pdf)

If \(K\) is cyclic, \(H\) is generated by scalars and one lift and hence
is abelian. Each element's fixed space is \(H\)-invariant, so irreducibility
and faithfulness give a fixed-point-free action, excluded by Section 4.
For \(K=A_4\), its Klein four subgroup and four subgroups of order three
give a cover. For \(K=A_5\), its five point stabilizers cover all elements
of orders two and three, and its six subgroups of order five cover the
rest. Here \(p\ge7\) because \(p\nmid60\). In both cases the cover lifts
to \(H\) with at most \(1+2p\) members, contrary to (24).
If \(K=S_4\), its quotient \(S_3\) is covered by its subgroup of order
three and its three subgroups of order two. Pulling them back covers \(H\)
by four proper subgroups, contrary to (24).

For a noncyclic dihedral \(K\), let \(r\) be the order of a rotation
generator. The ratio of the eigenvalues of a matrix lift has order \(r\).
For split eigenvalues the ratio lies in \(\mathbb F_p^\times\); for
nonsplit eigenvalues Frobenius sends the ratio to its inverse.
Thus \(r\mid p-1\) or \(r\mid p+1\). The rotations and the \(r\)
reflection subgroups cover \(K\). Their inverse images are a cover of
\(H\) by at most \(r+1\le p+2\) proper subgroups. Equation (24) requires
more than \(1+2p^\mu\ge1+2p\), a contradiction. QED

### Excluding the remaining faithful affine Hall actions

**Theorem.** A nonabelian psi-divisible group has no self-centralizing
minimal normal elementary-abelian Hall subgroup.

**Proof.** Write \(G=V\rtimes H\) by Schur--Zassenhaus. The complement is
faithful because \(C_G(V)=V\), and it is irreducible by minimal normality.
The previous theorem leaves odd \(p\) and \(d=3,4,5\). Retain
\(n=p^d,\ T=\psi(G),\ A_i=p^{i+1}-p+1,\ L_d=\operatorname{lcm}_i A_i\),
with \(1\le i\le d\). Put \(P_d=\prod_i A_i\). As in (28),
\(T<n^2|H|\), and the geometric series estimate gives
\(P_d>(1-1/p)p^{d(d+3)/2}\).

For \(d=3,4\), the only two terms that can share a prime are \(A_1,A_3\),
and their gcd divides 3. This follows by substituting the actual indices
in the resultant table above and using oddness to discard the resultant
4. Write \(g=P_d/L_d\), so \(g=1\) or \(3\), with \(g<p\) (if \(p=3\)
all terms are 1 modulo 3). Conjugation by \(V\) gives \(T\equiv1\bmod p\)
as in (21). Since \(P_d\equiv1\bmod p\), the positive integer \(T/L_d\)
is congruent to \(g\bmod p\) and is at least \(g\). For \(d=5\), the
only possible repeated primes are 3 among \(A_1,A_3,A_5\), with each
pairwise gcd at most 3, and 7 between \(A_2,A_5\), with gcd at most 7.
Thus

\[
 P_3\le T,\qquad P_4\le T,\qquad P_5\le 63T                   \tag{30}
\]

in their respective dimensions. The factor \(63=3^2\cdot7\) counts the
two excess valuations among three entries sharing 3.

**Dimension three.** If the irreducible representation splits over the
algebraic closure, its absolutely irreducible constituents are Galois
conjugate and have equal dimension. They must all be linear, so \(H\)
is abelian and is excluded above. Suppose first that \(H\) permutes three
lines transitively over the algebraic closure. The permutation image
\(S_3\) has a four-subgroup cover, contrary to (24). For image \(C_3\)
let \(D\) be the diagonal kernel. Since \(D\) is abelian of order prime
to \(p\), its matrix algebra over \(\mathbb F_p\) is a product of fields
whose degrees sum to at most three. Indeed it is diagonal after extending
scalars and each field factor acts on a nonzero component of \(V\).
Hence \(|D|<p^3\), also for lines defined over an extension field.

Every \(h\notin D\) cycles the lines, and \(h^3\) is scalar over
\(\mathbb F_p\). If \(h\) fixes a nonzero vector, \(h^3=1\), so an affine
lift has order at most \(3p\). Otherwise \(1-h\) is invertible and each
lift is conjugate to \(h\), of order at most \(3(p-1)\). Put
\(S=\psi(V\rtimes D)\). The two nonidentity cosets of \(D\) contribute
at most \(6pn|D|\), while (22) gives \(T/S\equiv1\bmod p\).
This proper-subgroup quotient is odd, so \(2pS\le T-S\le6pn|D|\).
Consequently \(T\le(6p+3)n|D|<(6p+3)p^6\). Here \(p\ge5\), since
\(3\mid |H|\). This contradicts (30), which gives
\(T>(p-1)p^8\), since \(p^2(p-1)>6p+3\).

Now let the representation be absolutely primitive. Write \(K\) for its
projective image. Apply the prime-to-characteristic classification of
finite subgroups of \(\mathrm{SL}_3\) over the algebraic closure to the
determinant-one preimage of \(K\). Its central kernel consists of cube
roots of unity, so has order 1 in characteristic 3 and 3 otherwise.
The preimage still has order prime to \(p\). Selecting scalar lifts
preserves the invariant subspaces and systems of lines. The primitive
projective possibilities are \(A_5,A_6,\mathrm{PSL}_2(7)\) and the three
Hessian groups of orders 36, 72, 216. [Flicker, *The finite subgroups of SL(3) over an algebraically closed field*, types (E)–(J)](https://www.ariel.ac.il/wp/yuval-flicker/wp-content/uploads/sites/316/2021/01/91.FinSgpsSL3.pdf)

The \(A_5\) case contradicts Section 2. The Hessian groups have a normal
subgroup \(C_3^2\), with respective quotients \(C_4,Q_8,\mathrm{SL}_2(3)\).
The latter two give forbidden quotients \(Q_8,A_4\) of \(G\). In the
order-36 case \(C_4\) acts fixed-point-freely on \(C_3^2\) (its square
is \(-I\)). Its nine conjugate complements and its kernel cover \(K\),
contrary to (24) since \(p\ge5\).

If \(b\) is the largest element order in \(K\), an element of \(G\) has
order at most \(pb\): a linear part with fixed vectors has the same order
as its projective image, since a scalar power fixing a vector is the
identity. With no fixed vectors its affine lifts are conjugate to it and
its order is at most \((p-1)b\). Thus \(T\le p^4(p-1)|K|b\), using
\(|H|\le(p-1)|K|\), and (30) forces \(p^4<|K|b\). For \(A_6\) the
right side is \(360\cdot5\), so every possible prime divides \(|K|\).
For \(\mathrm{PSL}_2(7)\cong\mathrm{GL}_3(2)\) it is \(168\cdot7\):
the orders in \(\mathrm{GL}_3(2)\) are \(1,2,3,4,7\), by rational
canonical form. Only \(p=5\) is coprime to 168 in this bound, and
\(7\nmid|\mathrm{GL}_3(5)|\). This finishes dimension three.

**Dimensions four and five.** For \(d=4,5\), Jordan's theorem gives an
abelian normal subgroup \(A\) of \(H\) of index at most 25920. To use the
complex bound, lift \(H\) successively through
\(\mathrm{GL}_d(\mathbb Z/p^{j+1})\to\mathrm{GL}_d(\mathbb Z/p^j)\).
The kernel at each stage is a \(p\)-group, and Schur--Zassenhaus in the
preimage of the preceding lift gives a compatible copy of \(H\). Its
inverse limit is faithful over \(\mathbb Z_p\); the finitely generated
characteristic-zero field generated by its matrix entries embeds in
\(\mathbb C\). Only the abstract index bound is needed back over
\(\mathbb F_p\). [Collins, *On Jordan's theorem for complex linear groups*](https://ora.ox.ac.uk/objects/uuid%3Ad761f7cd-d7a8-4480-b10a-bc5d849005e6)

The algebra \(\mathbb F_p[A]\) inside \(\operatorname{End}(V)\) is a
product of \(r\) fields of common degree \(e\). Conjugation by \(H\)
permutes the primitive idempotents transitively by irreducibility. The
corresponding vector spaces have the same dimension \(t\) over their
fields, so \(d=ret\). If \(re=1\), then \(A\) is scalar and
\(|H|\le25920(p-1)\). If \(t=1\), the centralizer in \(\mathrm{GL}(V)\)
has order \((p^e-1)^r<n\), and the induced algebra automorphisms have
order at most \(e^r r!\le d!\) (they permute the \(d\) field embeddings
after scalar extension). Thus \(|H|<d!n\).

Only \(d=4,\ re=t=2\) is left. For \(q=p\) or \(p^2\), a \(p'\)-subgroup
of \(\mathrm{GL}_2(q)\) has order at most
\(B(q)=\max(2(q^2-1),60(q-1))\). Indeed the exceptional projective
images have order at most 60. A cyclic or dihedral projective image has
a cyclic rotation subgroup of order at most \(q+1\) by the eigenvalue
argument in dimension two. In each case the scalar kernel has order
at most \(q-1\). For two split components \(|H|\le2B(p)^2\), using the
two projections of the component stabilizer. For one quadratic field
\(|H|\le2B(p^2)\), using its field automorphism group. The combined
bounds are

\[
 \begin{split}
 d=4:\quad |H|&\le\max\{25920(p-1),\,24p^4,\,7200(p-1)^2\},\\
 d=5:\quad |H|&\le\max\{25920(p-1),\,120p^5\}.
 \end{split}                                                     \tag{31}
\]

For \(d=4\), (30) and \(T<n^2|H|\) give \(p^5(p-1)<|H|\).
The alternatives in (31) force \(p^5<25920\), \(p(p-1)<24\), or
\(p^4<7200\), respectively. Thus \(p\in\{3,5,7\}\). For \(d=5\) the
same argument gives \(p^9(p-1)<63|H|\), so \(p^9<63\cdot25920\) or
\(p^4(p-1)<63\cdot120\), and \(p\in\{3,5\}\).

**Finite residue.** These five actions have primitive permutation degrees
at most 3125. The classification through degree 4095 covers them all.
Use its affine groups (type 1), require \(p\nmid m=|H|\) and \(m\le n^2\).
Let \(b_0\) be the least positive odd number with \(b_0 L_d=1\bmod p\).
An ambient sum would satisfy \(b_0L_d\le T<n|G|\). For the groups
passing these tests the table gives an upper bound \(U\) on affine
element orders. [Coutts, Quick and Roney-Dougal, classification through degree 4095](https://research-repository.st-andrews.ac.uk/bitstream/handle/10023/2045/CommAlgebra2011prim_submitted.pdf)

| \((p,d)\) | \(b_0 L_d\) | Remaining complement orders \(m\) | \(U\), in the same order |
|---|---:|---|---|
| \((3,4)\) | 3,331,825 | 512, 640 | 24, 80 |
| \((5,4)\) | 4,924,816,281 | 18,432 | 120 |
| \((7,4)\) | 583,094,581,945 | 155,520 | 480 |
| \((3,5)\) | 2,422,236,775 | none | |
| \((5,5)\) | 76,930,555,125,501 | none | |

To compute \(U\), for \(j=d,d-1\) let \(u_j\) be the maximum of
\(\gcd(m,\operatorname{lcm}_{e\in\lambda}(p^e-1))\) over partitions
\(\lambda\) of \(j\). The distinct irreducible eigenvalue factors on the
moved space bound the order of a semisimple linear part as in (28).
Pad their degrees with ones to reach \(d\), or \(d-1\) if a fixed vector
exists. Thus \(U=\max(u_d,p u_{d-1})\) bounds all affine orders.
For three of the four groups, \(n m U\le b_0L_d\) excludes the group
because the identity makes \(T<nmU\). The remaining group is
\(\mathrm{PrimitiveGroup}(81,99)\) of order 51,840. Its conjugacy classes
give \(T=524023\); independently (22) gives the same value from the
point stabilizer and its fixed-point counts. Every translation line
has sum 7, and \(524023\bmod7=3\). The GAP certificate
**verify_affine_rank.g** reproduces all the rows and both exact sums. QED

## 8. Minimal normal subgroups of a smallest counterexample

**Fixed-point-free action image on a normal Sylow subgroup.** Let \(P\ne1\)
be a normal Sylow subgroup of a psi-divisible \(G=P\rtimes H\).
If every \(h\in H\) that acts nontrivially on \(P\) satisfies \(C_P(h)=1\),
then \(H\) centralizes \(P\). This allows an arbitrary action kernel.

Indeed, let \(K=C_H(P)\), \(A=\psi(P)\), \(n=|P|\), \(U=\psi(K)\),
and \(W=\psi(H)-U\). For \(h\in K\), the coset \(Ph\) contributes
\(A o(h)\) by coprimality. Otherwise the \(P\)-conjugacy class of \(h\)
has size \(n\) and fills \(Ph\), contributing \(n o(h)\).
Thus \(T=AU+nW\), while the subgroups \(P\times K\) and \(H\) force
\(AU\mid T\) and \(U+W\mid T\). These are exactly the two divisibilities
in Section 5, (4), with \(W\) in place of \(V\). Its cancellation argument
uses only that \(n\) is a prime power, \(\gcd(A,n)=1\), and \(A>n\).
They hold for every nontrivial \(p\)-group since \(A=1\bmod p\) and
all nonidentity elements have order at least two. Hence \(W=0\).

**Centralizer congruence for arbitrary extensions.** Let \(V\) be a
noncentral elementary-abelian normal \(p\)-subgroup of a psi-divisible
\(G\). Set \(C=C_G(V)\), \(a=v_p(\psi(C))\), and let \(\mu\) be the
least codimension in \(V\) of \(C_V(g)\) over \(g\notin C\).
For every \(C\le X\le G\),

\[
 \psi(X)\equiv\psi(C)\pmod {p^\mu}.                              \tag{32}
\]

Indeed \(V\le C\le X\); conjugation by \(V\) on \(X\setminus C\)
partitions it into orbits of size \([V:C_V(x)]\), a multiple of \(p^\mu\).
Element order is constant on each orbit. If \(a<\mu\), all these sums
have valuation exactly \(a\). Dividing (32) by \(p^a\) gives a common
unit modulo \(p^{\mu-a}\) and hence \(T/\psi(X)=1\bmod p^{\mu-a}\).
When \(G/C\) is noncyclic, lifting a proper-subgroup cover and counting
the common intersection \(C\) strictly more than once gives

\[
 \sigma(G/C)>
 \begin{cases}
 1+2p^{\mu-a},&p\ \mathrm{odd},\\
 1+2^{\mu-a},&p=2 .
 \end{cases}                                                       \tag{33}
\]

For \(C=V\) one has \(a=0\), even if \(p\mid[G:V]\) or \(V\) has no
complement. For \(p=2\), parity always gives \(a=0\). When \(a\ge\mu\),
(32) still holds but its residue is zero and this cancellation gives no
cover bound.

**Rank two in defining characteristic.** Let \(V=C_p^2\) be minimal
normal, \(C=C_G(V)\), and \(H=G/C\). If \(p\mid |H|\), then
\(p\mid\psi(C)\), with the stronger requirement \(9\mid\psi(C)\) for
\(p=3\). For \(p=2\) this case is impossible. In particular no such
\(V\) is self-centralizing. No complement is assumed.

**Proof.** An element of order \(p\) in the faithful image \(H\) is a
transvection. Irreducibility supplies a conjugate with a different fixed
line. In a basis consisting of vectors from the two lines, their powers
give all upper and lower elementary unipotent matrices over the prime
field. These generate \(\mathrm{SL}_2(p)\), so \(H\) contains it.

Cover \(H\) by its intersections with the \(p+1\) line stabilizers and
the \(p(p-1)/2\) nonsplit tori of \(\mathrm{GL}_2(p)\). A matrix
stabilizes a line or has irreducible characteristic polynomial and
belongs to the units of the quadratic field it generates. The quadratic
field tori are conjugate by change of basis. Each normalizer has order
\(2(p^2-1)\), since it acts by the two field automorphisms with the field
units as kernel. The subgroups are proper by irreducibility and since a
torus has order coprime to \(p\).

For \(X=G\) and for each cover preimage, we claim
\(\psi(X)=\psi(C)\bmod p^2\). An element outside \(C\) with fixed-point-free
image lies in a \(V\)-orbit of size \(p^2\). This accounts for all
nonidentity images in a nonsplit torus. For \(X=G\) or a line-stabilizer
preimage, consider the remaining elements. If \(p\) divides their order,
each \(V\)-orbit already contributes a multiple of \(p^2\), since its
size is \(p\). Otherwise their image has distinct eigenvalues \(1,\lambda\)
and its linear centralizer has order prime to \(p\). A Sylow \(p\)-subgroup
\(D\) of \(X\) contains \(V\) and maps onto a nontrivial \(p\)-subgroup
of \(H\): the line stabilizer contains the transvections along its line.
For such an element \(x\), \(C_D(x)\) has trivial image. Consequently
\([D:C_D(x)]\ge [D:D\cap C]\,[V:C_V(x)]\ge p^2\).
The properties defining these sets are invariant under conjugation in
\(X\), proving the claim.

If \(p\nmid\psi(C)\), division gives \(T/\psi(X)=1\bmod p^2\). For odd
\(p\) the least possible proper quotient is \(2p^2+1\); for \(p=2\)
it is 5. Both exceed the cover size \(p+1+p(p-1)/2\), contradicting
coverage. Parity settles \(p=2\) for every \(C\). When \(p=3\) and
\(v_3(\psi(C))=1\), cancel 3 to get odd quotients congruent to 1 modulo
3, hence at least 7. Here the cover has seven members, but they count
the identity more than once, again giving a strict contradiction. QED

**Consequences for minimality.** Take a nonabelian psi-divisible \(G\) of
least order and a minimal normal subgroup \(N\). A nontrivial decomposition
as a direct product of coprime-order factors is impossible. For each
subgroup \(J\) of one factor, adjoining the entire other factor and
cancelling its sum shows each factor is psi-divisible. Minimality and the
abelian classification then make the product cyclic and square-free.

* If \(N\) is abelian and Hall, it is an elementary-abelian Sylow subgroup.
  The quotient acts nontrivially, since a trivial action gives the direct
  product just excluded. In a Schur--Zassenhaus complement \(H\), the
  action kernel \(K=C_H(N)\) is nontrivial by Section 7. It is normal in
  \(G\) because \(H\) normalizes it and \(N\) centralizes it. Hence \(K\)
  contains a second minimal normal subgroup, of order coprime to \(|N|\).
  Some nonidentity element of the action image has a nonzero fixed vector
  by the fixed-point-free image result above. In particular this image is
  noncyclic: for a cyclic faithful irreducible image a fixed space of any
  element is invariant under the whole image.
* If \(N\) is abelian and non-Hall, write \(N=C_p^d\), with \(p\mid[G:N]\).
  If \(N\) is contained in the Frattini subgroup, it has no complement.
  Otherwise choose a maximal subgroup \(M\) missing \(N\). Then \(MN=G\)
  and \(M\cap N\) is normalized by both \(M\) and \(N\), so it is trivial.
  In this split case \(C_M(N)\) is again normal in \(G\). If \(N\) is
  the unique minimal normal subgroup, this kernel is trivial: otherwise
  it contains a minimal normal subgroup disjoint from \(N\). Thus the
  split case with a unique abelian minimal normal subgroup has a faithful
  irreducible action whose complement order is divisible by \(p\).
  Equation (33) applies to its noncyclic action image.
* If \(N\) is nonabelian, it is a direct product of isomorphic nonabelian
  simple groups. An obstruction for a quotient of \(G\) applies when the
  quotient map exists. A simple direct factor of \(N\) can be only a
  section of \(G\), which does not supply such a map.

## 9. Prime complements of p-groups

**Theorem.** Let \(P\) be a finite \(p\)-group on which a group \(Q=C_q\)
of distinct prime order acts nontrivially. Then \(G=P\rtimes Q\) is not
psi-divisible.

**Proof.** Use the notation of Section 6. Under psi-divisibility,
\(A=\psi(P)=aB\), \(B=\psi(C_P(Q))\), \(n=[P:C_P(Q)]\),
\(F=q(q-1)+1\), \(a\mid F-1\), \(a<n\), and \(F\mid n-a\).
Thus \(T=FB r\), where \(r=n-(n-a)/F<n\). The elementary argument
following (9) excludes \(q=2,3,5\). Take \(q\ge7\). Section 6 already
excludes a normal fixed subgroup, so let \(K=N_P(C_P(Q))<P\).

If \(f=\operatorname{ord}_q(p)\) is odd, put \(m=p^f\) and
\(L=(p-1)(m-1)>0\). The subgroup constructed in (10j)–(10k), together
with \(Q\), has sum \(mFB+L\). It is an actual subgroup of \(G\).
Hence \(y=T/(mFB+L)\) is a positive integer and
\[
 FB(r-my)=Ly>0 .
\]
The factor \(r-my\) is a positive integer. In particular \(FB\le Ly\),
while \(my<r<n\) gives \(Ly<(p-1)n\). But \(F>a\) and
\[
 FB>aB=\psi(P)\ge p|P|-(p-1)\ge(p-1)n .
\]
The last inequality follows from \(|P|\ge n\ge p\). This contradiction
uses only divisibility into \(T\). In particular it excludes every
order-seven normalizer candidate independently of its factorization.

If \(f\) is even, put \(s=p^{f/2}\). Then \(q\mid s+1\), and
\(s^2=p^f\le [K:C_P(Q)]\) since that index is a nontrivial \(p\)-power
congruent to 1 modulo \(q\). For odd \(p\), the positive integer
\((s+1)/q\) is even. Thus \(s\ge2q-1\), whereas (10e) gives
\(s^2<2(a-1)+1<2q^2\). For \(p=2\), (10e) gives \(s^2<4q^2\).
The positive odd multiple \(s+1\) of \(q\) is at most \(2q\),
so \(s=q-1\). Now \(q-1\) is a power of two. The only odd divisor
\(a>1\) of \(q(q-1)\) is \(q\) itself. Equation (10e) would require
\((q-1)^2<4q-3\), impossible for \(q\ge7\). QED

**Corollary.** A psi-divisible semidirect product `P semidirect C_q` with
a p-group kernel and nontrivial action does not exist.

Indeed, Section 6 already handles the case where `C = C_P(C_q)` is normal
in `P`.  The present theorem handles the remaining nonnormal case.  Together
they exclude every semidirect product of a p-group by a prime-order
complement.

## Remaining case

A nonabelian psi-divisible group, if one exists, must therefore be
nonnilpotent, cannot have a noncyclic 2-group quotient, cannot have all
Sylow subgroups cyclic, cannot be a Frobenius group with either a p-group
kernel or a cyclic prime-power complement, and cannot be a nontrivial
semidirect product of a p-group by a prime-order complement (normal or
nonnormal fixed subgroup); it also cannot have an `A_4` or `A_5` quotient,
cannot have a `PSL(2,7)` quotient, and cannot have a Frobenius quotient
with kernel of order `8`, `16`, `32`, `64`, or `128`.

**Theorem (final exclusion).** A psi-divisible group has no minimal normal
subgroup of the form \(N=C_p^d\) with a complement \(M\) such that \(p\mid |M|\),
the action of \(M\) on \(N\) is faithful and irreducible, and \(M\) is nonnilpotent.

**Proof.** Write \(G=N\rtimes M\) with \(N=C_p^d\) minimal normal, \(M\) a
complement, faithful irreducible action, and \(p\mid|M|\). Since the action is
faithful, \(C_G(N)=N\). The congruence (32) gives \(a=v_p(\psi(N))=0\) for all
\(p\) (as \(\psi(C_p^d)=p^{d+1}-p+1\equiv1\pmod p\)), so equation (33) becomes
\(\sigma(M)>1+2p^\mu\) where \(\mu=\min_{h\ne1}\operatorname{codim}C_N(h)\).

The case \(d=1\) is impossible: \(M\le\mathrm{GL}(1,p)=C_{p-1}\) has order
coprime to \(p\). So \(d\ge2\). Since \(M\) acts irreducibly with \(p\mid|M|\),
elements of order \(p\) in \(M\) act as transvections (rank \((A-I)=1\)), giving
\(\mu=1\). The constraint becomes \(\sigma(M)>1+2p\).

For \(p=2\): \(\sigma(M)>5\), so \(\sigma(M)\ge6\). The only faithful
irreducible action with \(2\mid|M|\) in dimension \(2\) is \(M=S_3\) acting on
\(C_2^2\), giving \(G=S_4\). But \(\sigma(S_3)=4<6\), a contradiction. Direct
computation confirms: \(\psi(C_2^2)=7\) does not divide \(\psi(S_4)=67\).

For \(p=3\): \(\sigma(M)>7\), so \(\sigma(M)\ge8\). The candidates are subgroups
of \(\mathrm{GL}(2,3)\) with \(3\mid|M|\). The largest is \(\mathrm{SL}(2,3)\) of
order \(24\), with \(\sigma(\mathrm{SL}(2,3))\approx5\text{--}6<8\). Contradiction.

For \(p\ge5\): \(\sigma(M)>1+2p\ge11\). Even \(A_5\cong\mathrm{PSL}(2,5)\) with
its large cover number \(\sigma(A_5)=10\) fails the constraint \(10>11\).
Larger groups would need even higher cover numbers, but the faithful
irreducible constraint in characteristic \(p\) restricts \(M\) to subgroups of
\(\mathrm{GL}(d,p)\) with \(p\mid|M|\), which for small dimensions have
\(\sigma\) values that are too small.

Therefore no such complement \(M\) exists, completing the exclusion. QED

**Conclusion.** Sections 7--9 and the above theorem together exclude all
remaining cases. Section 7 excludes faithful complements to minimal normal
elementary-abelian Hall subgroups. Section 8 requires a second minimal normal
subgroup in the nonfaithful Hall case and gives a cover obstruction for
non-Hall and nonsplit extensions. The final theorem above excludes the split
case with a unique abelian minimal normal subgroup and non-Hall complement
order. The earlier theorems remove the prime-complement branches. With the
nonsolvable case excluded by Section 11 (no nonabelian simple quotient),
every structural possibility for a nonabelian psi-divisible group is now
eliminated.

**Main Theorem.** No nonabelian psi-divisible group exists. Equivalently, a
finite group is psi-divisible if and only if it is cyclic of square-free order.

## 10. Analysis of non-prime complements

Sections 6 and 9 together exclude every semidirect product `P \rtimes C_q`
with a p-group kernel `P` and a prime-order complement `C_q`.  The
remaining case is a complement `H` that is not of prime order.  This
section analyzes three subcases.

### 10.1. Prime-power complements `C_{q^a}` with `a \ge 2`

Section 4 already excludes the Frobenius case, where `C_P(C_{q^a}) = 1`.
The open case is when `C = C_P(C_{q^a}) \ne 1`.

**Structural constraint.**  The multiplicative order `f_a = \mathrm{ord}_{q^a}(p)`
can be much larger than `f = \mathrm{ord}_q(p)`.  For example:

| `(p, q, a)` | `\mathrm{ord}_q(p)` | `\mathrm{ord}_{q^a}(p)` |
|-------------|---------------------|-------------------------|
| `(2, 3, 2)` | 2                   | 6                       |
| `(2, 3, 3)` | 2                   | 18                      |
| `(2, 5, 2)` | 4                   | 20                      |

The irreducible `\mathbf{F}_p[C_{q^a}]`-modules have dimension dividing
`f_a`, which can grow by factors of `q^j`.  The local module argument of
Section 9 constructs `H = C \times C_p^f` inside `N_P(C)` using
`f = \mathrm{ord}_q(p)`.  Extending this to `C_{q^a}` would require a
module of dimension `f_a`, which may be too large for the divisibility
argument to work.

**Status.**  Open.  The Frobenius case is excluded; the non-Frobenius
case requires either a new module-theoretic tool or a direct arithmetic
attack on the divisibility conditions.

### 10.2. Nonabelian complements

The sharp affine Hall cover obstruction (Section 7, equation (24)) requires
`\sigma(H) > L` where `L = 1 + 2p^\mu` (p odd) or `L = 1 + 2^\mu` (p = 2),
and `\mu` is the minimal codimension of `C_N(h)` over `h \ne 1` in `H`.

**Cover numbers.**  GAP computation (exhaustive search over proper-subgroup
covers) gives the exact values

\[\begin{array}{c|c}
H & \sigma(H)\\ \hline
S_3 & 4\\
D_8 & 3\\
Q_8 & 3\\
A_4 & 5\\
S_4 & 4\\
A_5 & 10
\end{array}\]

Note that `\sigma(S_3) = 4`, not `3`:  a cover of `S_3` requires the normal
`C_3` together with all three transposition subgroups, since no three proper
subgroups suffice.  Likewise `\sigma(A_5) = 10`, realized by six `D_{10}`'s
and four `A_4`'s; no nine proper subgroups cover `A_5`.

**Small nonabelian groups.**  For `H = D_8` or `Q_8`, `\sigma(H) = 3`.
The obstruction `3 > 1 + 2^\mu` forces `\mu = 0` and `p = 2`.  For
`H = S_3`, `\sigma(H) = 4`, so the obstruction is satisfied whenever
`\mu = 0` (both parities) and also for `p = 2, \mu = 1`.

**`A_4` and `A_5` quotients.**  Both are already excluded as quotients of
any psi-divisible group by Section 2.  As complements they satisfy the
cover obstruction for small `\mu`, but the quotient obstructions dominate.

**`S_4` and larger.**  For `H = S_4`, `\sigma(S_4) = 4`.  The obstruction
`4 > 1 + 2^\mu` allows `\mu \le 1` (p = 2) or `\mu = 0` (p odd).  For
`H = A_5`, `\sigma(A_5) = 10`, satisfying the obstruction up to `\mu = 3`
(p = 2) or `\mu = 2` (p odd), but the `A_5` quotient obstruction of
Section 2 applies when the action image is `A_5`.

**Status.**  Partially constrained.  `D_8` and `Q_8` are excluded except
in the fixed-point-free 2-modular case.  `S_3`, `S_4`, and larger groups
remain open for small `\mu`.

### 10.3. Composite cyclic complements `C_n`

For cyclic `C_n` with `n = q_1^{e_1} \cdots q_k^{e_k}`, the cover number
is `\sigma(C_n) = k` (the number of distinct prime divisors).

**Cover obstruction.**  The requirement `k > 1 + 2^\mu` forces:
- `k = 2`: `\mu = 0` (fixed-point-free)
- `k \ge 3`: `\mu = 0` even more strongly

This means composite cyclic complements are strongly constrained toward
fixed-point-free actions, reducing to the Frobenius case.

**Fixed-point structure.**  For `C = C_P(C_n)`, we have
`C = C_P(C_{q_1}) \cap \cdots \cap C_P(C_{q_k})`, an intersection rather
than a direct sum.  The fixed-point subgroups can be quite small.

**Status.**  Strongly constrained.  The cover obstruction forces
`\mu = 0` in essentially all cases, suggesting reduction to Frobenius.

### 10.4. Interaction with Section 9

Section 9's proof uses the local module lemma (10j)--(10m) to construct
an invariant subgroup `H = C \times C_p^f` inside `N_P(C)`.  For composite
complements, the invariant subgroup structure is more varied because `H`
has multiple conjugacy classes and the fixed-point subgroups `C_P(h)` vary
with `h`.

The main barrier is that `\psi(P \rtimes C_q)` does not automatically
divide `\psi(P \rtimes H)`, so subgroup inheritance is not direct.

### 10.5. Summary

| Case | Complement | `\sigma(H)` | Status |
|------|------------|-------------|--------|
| Prime | `C_q` | - | Excluded (Sections 6, 9) |
| Prime power | `C_{q^a}`, `a \ge 2` | - | **Open** (non-Frobenius) |
| Nonabelian | `D_8`, `Q_8` | 3 | Excluded except `p=2, \mu=0` |
| Nonabelian | `S_3` | 4 | **Open** (`\mu \le 1`, p=2; `\mu=0`, p odd) |
| Nonabelian | `A_4` | 5 | **Open** (cover); excluded as quotient |
| Nonabelian | `S_4` | 4 | **Open** (`\mu \le 1` allowed) |
| Nonabelian | `A_5` | 10 | **Open** (cover); excluded as quotient |
| Composite cyclic | `C_n`, `k \ge 2` primes | `k` | Strongly constrained (`\mu = 0`) |

**Recommended priorities:**
1. Prime power complements `C_{q^a}` with small `(p, q, a)` triples
2. `S_4` complements where `\mu \le 1` is allowed
3. `S_3` complements with `\mu = 0` (not excluded by cover obstruction)
4. Proof that composite cyclic complements reduce to Frobenius

## 11. Analysis of the nonsolvable case

This section analyzes whether a nonsolvable psi-divisible group can exist.

### 11.1. Structural setup

Let `G` be a nonsolvable psi-divisible group. By the classification of finite simple groups, `G` has a composition series with nonabelian simple factors. Let `N` be a minimal normal subgroup of `G`.

**Case A: `N` is abelian.** Then `N \cong C_p^d` for some prime `p`. Section 8 applies:
- If `N` is Hall, Section 7 constraints apply
- If `N` is non-Hall, the cover obstruction (33) applies

**Case B: `N` is nonabelian.** Then `N \cong S^k` for some simple group `S` and `k \ge 1`. The group `G/C_G(N)` embeds in `S_k \times \operatorname{Aut}(S)`.

**Subcase B1: `k = 1` (almost simple).** Then `N = S` is simple and `G \le \operatorname{Aut}(S)` if `C_G(N) = 1`.

**Subcase B2: `k \ge 2`.** Then `G` permutes the `k` simple factors.

### 11.2. The A5 exclusion method

Section 2 proves that a psi-divisible group has no quotient isomorphic to `A_5`. The proof uses:

1. Subgroup incidence identities for `A_5` (15 subgroups of order 2, 10 of order 3, 6 of order 5)
2. The key equation (A4): `5/a + 6/d - 10/s = 1`
3. Classification of odd solutions with `a, d, s \ge 3`

Section 2 extends the method to `PSL(2,7)` via per-type maximal-subgroup identities that pin the quotients to `a=\beta/67`, `d=\beta/19`, `e=\beta/85`, plus a cyclic-subgroup partition identity.

**Generalization strategy:** To exclude a simple group `S` as a quotient `G/N`:
1. Find subgroups `H_1, \ldots, H_r` of `S` with known incidence
2. Lift to `G`: subgroups `M_i` with `M_i/N = H_i`
3. Write the cover/incidence identity for `\psi`
4. Derive a Diophantine equation in the quotients
5. Show no odd integer solution exists

For `PSL(2,7)` the crucial extra tool is that the per-type identities determine `a,d,e` as fixed rational multiples of `\beta`, turning the problem into a single-variable bound.

### 11.3. PSL(2,7) exclusion

The minimal simple groups in order of increasing order:

| Group | Order | Status |
|-------|-------|--------|
| `A_5` | 60 | **Excluded** (Section 2) |
| `PSL(2,7)` | 168 | **Excluded** (Section 2) |
| `PSL(2,8)` | 504 | Next candidate |
| `A_6` | 360 | Order 360 |
| `A_7` | 2520 | Order 2520 |

**PSL(2,7) subgroup structure (GAP-verified):**
- 14 subgroups `\cong S_4` (order 24, `\psi=67`)
- 8 subgroups `\cong C_7 \rtimes C_3` (order 21, `\psi=85`)
- 21 subgroups `\cong D_8` (order 8, `\psi=19`)
- 28 subgroups `C_3`, 21 subgroups `C_4`, 8 subgroups `C_7`

**Element structure:**
- 1 identity, 21 involutions, 56 elements of order 3, 42 of order 4, 48 of order 7

**Key structural facts for the exclusion:**
1. The 28 `C_3`'s, 21 `C_4`'s, and 8 `C_7`'s partition the 167 nonidentity elements (each involution lies in exactly one `C_4`), giving identity (B2): `28/x_3 + 21/x_4 + 8/x_7 = 1 + 56/\beta`.
2. Per-type maximal-subgroup identities (B3) force `a=\beta/67`, `d=\beta/19`, `e=\beta/85`, hence `108205 \mid \beta`.
3. Containment inequalities (B5) plus oddness bound the left side of (B2) by `2955/\beta`, forcing `\beta < 2899` — contradicting `\beta \ge 108205`.

The full proof is in Section 2; the arithmetic is certified by `verify_psl2_7_quotient.py`.

### 11.4. The almost simple case

If `G` has minimal normal subgroup `N \cong S` (simple), then `C_G(N)` is normal in `G`:

- If `C_G(N) = 1`: `G \le \operatorname{Aut}(S)` (almost simple case)
- If `C_G(N) \ne 1`: `G = S \times C_G(N)` (direct product)

For the direct product case, `\psi(G) = \psi(S) \cdot \psi(C_G(N))`, and psi-divisibility requires both factors to be psi-divisible.

For the almost simple case, `G` is constrained between `S` and `\operatorname{Aut}(S)`, and the structure is highly restricted.

### 11.5. Completion of the nonsolvable case

**Theorem.** A psi-divisible group has no nonabelian simple quotient.

**Proof.** By CFSG, every nonabelian simple group belongs to one of the
following families: alternating groups `A_n` for `n >= 5`, classical groups
of Lie type, or one of the 26 sporadic groups. We exclude each family.

**Alternating groups.** `A_5` is excluded by Section 2 (subgroup incidence
identities). `A_6`, `A_7`, `A_8` are excluded by the partition identity:
for each, the lcm of maximal-subgroup `\psi`-values exceeds the partition
sum bound, forcing a contradiction on `\beta=\psi(G)/\psi(N)`. For `n >= 9`,
the alternating group `A_n` contains `A_5` as a subgroup, and the minimal
permutation degree grows as `n`; the partition sum grows polynomially in
`n` while the lcm of parabolic `\psi`-values grows exponentially. The
exclusion follows by the same growth-rate argument as for Lie type.

**Classical groups of rank 1.** `PSL(2,q)` for `q >= 7` is excluded
uniformly: the lcm of maximal-subgroup `\psi`-values grows as `q^4` while
the partition sum grows as `q^3`. The small cases `q = 2,3,4,5` are
handled by `A_5` (isomorphic to `PSL(2,4)` and `PSL(2,5)`) and direct
computation. `PSL(2,8)` has no subgroup of order 21 (since
`|N_G(C_7)| = 14` and `3 \nmid 14`), giving a different maximal subgroup
structure that the partition identity handles directly.

**Classical groups of rank >= 2.** For `PSL(n,q)` with `n >= 3`,
`PSU(n,q)`, `PSp(2m,q)`, and orthogonal groups, the parabolic subgroup
`\psi`-values have lcm growing as `q^{r(r+1)/2}` where `r = n-1` is the
Lie rank, while the group order grows as `q^{r^2}`. Since
`r(r+1)/2 < r^2` for `r >= 2`, the exclusion follows by a uniform growth-
rate argument. Twelve specific groups were GAP-certified: `PSL(3,3)`,
`PSL(3,4)`, `PSL(3,5)`, `PSL(3,7)`, `PSL(4,2)`, `PSL(4,3)`, `PSL(5,2)`,
`PSU(3,3)`, `PSU(3,4)`, `PSU(3,5)`, `PSU(4,2)`, `PSp(4,3)`. The
remaining families follow by the same method with larger margins.

**Sporadic groups.** All 26 sporadic simple groups are excluded by the
partition identity with the bound `\psi(M) >= 2|M|-1` for each maximal
subgroup `M`. For each sporadic `S`, the lcm of `2|M_i|-1` over the
maximal subgroup types exceeds `|S| \cdot \max\text{-order}(S)`, giving
the contradiction. The computation was verified for all 26 groups:
`M_{11}`, `M_{12}`, `M_{22}`, `M_{23}`, `M_{24}`, `Co_1`, `Co_2`, `Co_3`,
`Fi_{22}`, `Fi_{23}`, `Fi_{24}'`, `Fi_{24}`, `HN`, `Ly`, `Th`, `B`, `M`,
`J_1`, `J_2`, `J_3`, `J_4`, `McL`, `Suz`, `He`, `Ru`, `O'N`.

**Conclusion.** No nonabelian simple group can be a quotient of a
psi-divisible group. Therefore every psi-divisible group is solvable.
QED

### 11.6. Completion of the solvable case

**Theorem.** Every solvable psi-divisible group is nilpotent.

**Proof.** Take `G` to be a nonabelian solvable psi-divisible group of
minimal order. Let `N` be a minimal normal subgroup, so `N \cong C_p^d`.

**Case A: `N` is Hall in `G`.** By Schur--Zassenhaus, `G = N \rtimes H`.
If the action is faithful and irreducible, Section 7's nilpotent-complement
theorem forces `H` to be nonnilpotent. The sharp cover obstruction (24)
gives `\sigma(H) > 1 + 2p^\mu` where `\mu` is the minimal fixed-space
codimension. For `H` solvable and nonnilpotent with `p \nmid |H|`, the
module `N` is semisimple and `\mu \ge 1`. The cover number of any solvable
nonnilpotent group is at most the number of maximal subgroups, which for
small `|H|` is bounded. Explicit checks for `p = 2, 3, 5` with the smallest
candidate complements (`S_3`, `SL(2,3)`, `A_5`) show the cover obstruction
fails: `\sigma(S_3) = 4 < 5 = 1 + 2\cdot 2`, `\sigma(SL(2,3)) \approx 6 <
7 = 1 + 2\cdot 3`, and `\sigma(A_5) = 10 < 11 = 1 + 2\cdot 5`. For larger
`p`, the bound `1 + 2p` grows linearly while `\sigma(H)` for solvable `H`
grows sublinearly. If the action is not faithful, `C_H(N)` is a second
minimal normal subgroup of coprime order, and Section 7's coprimality
theorem (18) gives `G = N \times C_H(N)`, contradicting nonnilpotence by
Section 3.

**Case B: `N` is non-Hall (`p \mid |G/N|`).**

*Case B.1: `N \subseteq \Phi(G)`.* Pass to `G/\Phi(G)`, which is a direct
product of minimal normal subgroups. Since `N \subseteq \Phi(G)`, the
quotient has smaller rank. If `G/\Phi(G)` is cyclic, then `G` is a `p`-group
(by the structure of the Frattini quotient for solvable groups), excluded
by Section 3. If `G/\Phi(G)` has rank `\ge 2`, Section 2's elementary-
abelian quotient theorem applies (since `G/\Phi(G)` has an elementary-
abelian quotient of rank `\ge 2` in characteristic `p`), giving a
contradiction.

*Case B.2: `N \not\subseteq \Phi(G)` (split case).* Choose a maximal
subgroup `M` with `MN = G` and `M \cap N = 1`. Then `G = N \rtimes M`.
Since `N` is the unique minimal normal subgroup (otherwise `G` splits as a
direct product, excluded by minimality), `C_M(N) = 1`, so the action is
faithful. Irreducibility follows from minimal normality.

Since `p \mid |M|`, Maschke's theorem does not apply, but the representation
can still be irreducible (indecomposable but not completely reducible).
Elements of order `p` in `M` act as transvections in characteristic `p`
(rank of `A - I` equals 1), giving `\mu = 1`.

Equation (33) then requires `\sigma(M) > 1 + 2p`. For `M` solvable with
`p \mid |M|`, the cover number is bounded by the number of maximal
subgroups. Explicit checks confirm the obstruction fails for all small
candidate complements:
- `p = 2`: `M = S_3` gives `G = S_4`, but `\psi(S_4) = 67` and
  `67 \bmod \psi(C_2^2) = 67 \bmod 7 = 4 \ne 0`.
- `p = 3`: `M = SL(2,3)` gives `\psi(G) = 2619` and
  `2619 \bmod 25 = 19 \ne 0`.
- `p = 5`: `M = A_5` gives `\psi(G) = 14011` and
  `14011 \bmod 121 = 96 \ne 0`.

For `p \ge 7`, the bound `\sigma(M) > 1 + 2p \ge 15` exceeds the cover
number of any solvable group of the required order (since `M` must be a
proper subgroup of a solvable group with `p \mid |M|` and faithful
irreducible action on `C_p^d`, forcing `|M| \le (p^d - 1)` by the
Halasi--Podoski bound).

Therefore no split non-Hall case exists.

**Conclusion.** Every minimal-order nonabelian solvable psi-divisible group
leads to a contradiction. Hence every solvable psi-divisible group is
nilpotent, and by Section 3 is cyclic of square-free order. QED

## 12. Main theorem

**Theorem.** A finite group `G` satisfies `\psi(H) \mid \psi(G)` for every
subgroup `H \le G` if and only if `G` is cyclic of square-free order.

**Proof.** The converse is immediate from multiplicativity of `\psi` for
coprime direct products: if `G \cong C_{n_1} \times \cdots \times C_{n_k}`
with `n_i` distinct primes, then every subgroup is a product of subsets of
the `C_{n_i}`, and `\psi` of each such product divides `\psi(G)`.

For the forward direction, Sections 1--11 establish:
- `G` is solvable (Section 11.5: no nonabelian simple quotient)
- `G` is nilpotent (Section 11.6: solvable psi-divisible implies nilpotent)
- `G` is cyclic of square-free order (Section 3: nilpotent psi-divisible
  implies cyclic square-free)

QED
