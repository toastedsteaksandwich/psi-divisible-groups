# Structural obstructions for psi-divisible groups

For a finite group `G`, write

\[
  \psi(G)=\sum_{x\in G} o(x).
\]

The arguments below are exact; they do not use the finite-group search in
`search.g`.  They do not yet settle the full nonabelian problem.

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

The same equation also excludes Frobenius quotients whose kernel has order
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

The same congruence becomes global when covers of the complement are lifted
to `G`.  Let `sigma(X)` denote the least number of proper subgroups covering
a noncyclic finite group `X`.

**Proposition (affine Hall cover obstruction).** Suppose that `G` is
nonabelian and

\[
 G=N\rtimes H,qquad N=C_p^d,qquad (p,|H|)=1,
\]

where `N` is minimal normal in the psi-divisible group `G` and `H` acts
faithfully.  Then `H` is noncyclic and

\[
 \sigma(H)>\begin{cases}2p+1,&p\text{ odd},\\3,&p=2.\end{cases} \tag{22}
\]

In particular, if `H` has an elementary-abelian quotient of rank at least
two in characteristic `r`, then `r>2p` when `p` is odd (and `r>2` when
`p=2`).  The same conclusion applies in particular to some Sylow prime
`r` whenever `H` is nilpotent.

**Proof.** For every subgroup `J<H`, the subgroup `NJ` is proper in `G`.
The argument proving (21), applied one coset at a time inside `NJ`, gives

\[
 \psi(NJ)\equiv1\pmod p,
 \qquad T=\psi(G)\equiv1\pmod p.
\]

Indeed the identity coset contributes `psi(N)=1` modulo `p`, while every
coset `Nj` with `j!=1` is a union of `N`-conjugacy classes of size
`[N:C_N(j)]`, a positive power of `p`: faithfulness makes every such
centralizer proper.  Since `psi(NJ)|T`, the quotient

\[
 q_J=T/\psi(NJ)
\]

is an odd integer greater than one and is `1` modulo `p`.  Thus
`q_J>=2p+1` for odd `p`, and `q_J>=3` for `p=2`.

Now let `J_1,...,J_s` be a cover of `H` by proper subgroups.  The subgroups
`NJ_i` cover `G`.  Moreover the weighted cover inequality is strict:

\[
 T<\sum_{i=1}^s\psi(NJ_i),
\]

because every element is counted at least once and all elements of the
common subgroup `N` are counted `s>=2` times.  If `L=2p+1` for odd `p`
and `L=3` for `p=2`, then each summand is at most `T/L`.  Hence
`T<sT/L`, so `s>L`, proving (22).

It remains only to justify that `H` is coverable.  If `H` were cyclic, its
faithful irreducible action on the minimal normal module `N` would be
fixed-point-free: after adjoining the eigenvalues of a generator, every
eigenvalue has order `|H|`, so no nonidentity power has eigenvalue `1`.
Then `G` would be a Frobenius group with p-group kernel, already excluded
above.  Thus `H` is noncyclic.

Finally a quotient `C_r^e` with `e>=2` maps onto `C_r^2`.  The inverse
images of its `r+1` one-dimensional subspaces cover `H`, so
`r+1>=sigma(H)>L`.  This gives the asserted bounds on `r`.  If `H` is
nilpotent and noncyclic, at least one Sylow `r`-subgroup is noncyclic; its
Frattini quotient, after killing the other Sylow factors, supplies such an
elementary-abelian quotient.  QED

**Corollary.** A minimal-order nonabelian psi-divisible group has no
nontrivial normal abelian Hall subgroup `N` satisfying (18).  Otherwise
the theorem and minimality make both direct factors cyclic of square-free
order, and their coprime direct product is cyclic of square-free order.

## Remaining case

A nonabelian psi-divisible group, if one exists, must therefore be
nonnilpotent, cannot have a noncyclic 2-group quotient, cannot have all
Sylow subgroups cyclic, cannot be a Frobenius group with either a p-group
kernel or a cyclic prime-power complement, and cannot be a nontrivial
semidirect product of an abelian p-group by a prime-order complement; it
also cannot have an `A_4` or `A_5` quotient or a Frobenius quotient
with kernel of order `8`, `16`, `32`, `64`, or `128`.  The general case
with a noncyclic minimal normal p-subgroup and a larger complement, the
exceptional nonnormal-fixed-subgroup branch in (7), and the nonsolvable case
remain to be resolved.  The theorem above removes the entire normal
fixed-subgroup branch for prime complements; the counterexample (16) shows
why divisibility and fixed-point structure alone cannot remove the remaining
branch without also using the arithmetic in (7) and the normalizer equation
(10).  Equations (10f)--(10i) reduce that equation to a constrained
factorization of `W`, while (10j)--(10m) compute an actual local group ratio
whenever `ord_q(p)` is odd, even inside a larger normalizer quotient.  The
even-degree local modules and the remaining exact divisibility conditions
are still open.
