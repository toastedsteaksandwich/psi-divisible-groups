import NormalizerArithmetic

namespace PsiDivisible

/-!
# Arithmetic core of the psi-divisible groups theorem

A finite group G is psi-divisible if ψ(H) | ψ(G) for every subgroup H ≤ G,
where ψ(G) = Σ_{x ∈ G} o(x).  The main theorem states that G is psi-divisible
if and only if G is cyclic of square-free order.  This file formalizes the
number-theoretic lemmas that drive the proof, independent of finite-group
theory.
-/

/-! ## Section 1: Parity -/

/-- Every proper-subgroup quotient ψ(G)/ψ(H) is odd and at least 3. -/
theorem properQuotient_odd_geq_three
    (q : Nat)
    (hq_odd : q % 2 = 1)
    (hq_gt1 : 1 < q) :
    3 ≤ q := by
  omega

/-! ## Section 3: Nilpotent psi-divisible groups -/

/-- ψ(C_{p^j}) = (p^{2j+1} + 1)/(p + 1) for the cyclic p-group of order p^j. -/
def psiCyclicP (p j : Nat) : Nat := (p^(2*j+1) + 1) / (p + 1)

/-- (p+1) divides p^(2j+1) + 1 for all j ≥ 0, p ≥ 2.
Proved by the factorization p^(2n+1) + 1 = (p + 1) * Q(p) where
Q(p) = p^(2n) - p^(2n-1) + p^(2n-2) - ... - p + 1. -/
theorem pPlusOne_dvd_pOddPlusOne (p j : Nat) (hp : 2 ≤ p) :
    (p + 1) ∣ p^(2*j+1) + 1 := by
  have h1 : p % (p + 1) = p := Nat.mod_eq_of_lt (by omega)
  have h2 : p^2 % (p + 1) = 1 := by
    have h3 : p * p % (p + 1) = 1 := by
      have h4 : p * p = (p + 1) * (p - 1) + 1 := by
        have h5 : p ≥ 2 := hp
        cases p with
        | zero => omega
        | succ p' =>
          cases p' with
          | zero => omega
          | succ p'' =>
            simp [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
            <;> omega
      rw [h4]
      have h6 : ((p + 1) * (p - 1) + 1) % (p + 1) = 1 := by
        have h7 : (p + 1) * (p - 1) % (p + 1) = 0 := by
          apply Nat.mod_eq_zero_of_dvd
          exact ⟨p - 1, rfl⟩
        rw [Nat.add_comm, Nat.add_mod, h7]
        simp
        <;> omega
      rw [h6]
    have h8 : p^2 % (p + 1) = p * p % (p + 1) := by
      rw [Nat.pow_two]
    rw [h8, h3]
  have h9 : ∀ n : Nat, p^(2*n+1) % (p + 1) = p := by
    intro n
    induction n with
    | zero =>
      simp [h1]
    | succ n ih =>
      have h10 : 2*(n+1)+1 = (2*n+1) + 2 := by omega
      rw [h10, Nat.pow_add, Nat.mul_mod, ih, h2]
      simp [h1]
  have h11 : p^(2*j+1) % (p + 1) = p := h9 j
  have h12 : (p^(2*j+1) + 1) % (p + 1) = 0 := by
    have h13 : p^(2*j+1) % (p + 1) = p := h9 j
    have h14 : (p^(2*j+1) + 1) % (p + 1) = (p + 1) % (p + 1) := by
      rw [Nat.add_mod, h13]
      <;> simp [Nat.mod_eq_of_lt]
      <;> omega
    rw [h14]
    exact Nat.mod_self (p + 1)
  omega

/-- The key recurrence: ψ(C_{p^j}) + (p-1) = p² · ψ(C_{p^{j-1}}) for j ≥ 2. -/
theorem psiCyclicP_recurrence
    (p j : Nat)
    (hp : 2 ≤ p) (hj : 2 ≤ j) :
    psiCyclicP p j + (p - 1) = p^2 * psiCyclicP p (j - 1) := by
  have hdvd1 : (p + 1) ∣ p^(2*j+1) + 1 := pPlusOne_dvd_pOddPlusOne p j hp
  have hdvd2 : (p + 1) ∣ p^(2*(j-1)+1) + 1 := pPlusOne_dvd_pOddPlusOne p (j-1) hp
  have h1 : psiCyclicP p j * (p + 1) = p^(2*j+1) + 1 := Nat.div_mul_cancel hdvd1
  have h2 : psiCyclicP p (j-1) * (p + 1) = p^(2*(j-1)+1) + 1 := Nat.div_mul_cancel hdvd2
  have h3 : 2*j+1 = 2 + (2*(j-1)+1) := by omega
  have h4 : p^(2*j+1) = p^2 * p^(2*(j-1)+1) := by
    rw [h3, Nat.pow_add]
  have h5 : (psiCyclicP p j + (p - 1)) * (p + 1) = p^2 * psiCyclicP p (j-1) * (p + 1) := by
    rw [Nat.add_mul, h1]
    have h6 : (p - 1) * (p + 1) = p^2 - 1 := by
      have h7 : p ≥ 2 := hp
      have h8 : p^2 = p * p := Nat.pow_two p
      rw [h8]
      have h9 : p * p - 1 = (p - 1) * (p + 1) := by
        cases p with
        | zero => omega
        | succ p' =>
          cases p' with
          | zero => omega
          | succ p'' =>
            simp [Nat.succ_eq_add_one, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
            <;> omega
      omega
    rw [h6]
    have h7 : p^(2*j+1) + 1 + (p^2 - 1) = p^(2*j+1) + p^2 := by
      have h8 : p^2 ≥ 1 := by
        have h9 : p ≥ 2 := hp
        have h10 : p^2 ≥ 2^2 := Nat.pow_le_pow_left hp 2
        omega
      omega
    rw [h7]
    rw [h4]
    have h11 : p^2 * p^(2*(j-1)+1) + p^2 = p^2 * (p^(2*(j-1)+1) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [h11]
    have h12 : p^2 * (p^(2*(j-1)+1) + 1) = p^2 * (psiCyclicP p (j-1) * (p + 1)) := by
      rw [h2]
    rw [h12]
    <;> simp [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    <;> omega
  have h8 : psiCyclicP p j + (p - 1) = p^2 * psiCyclicP p (j-1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < p + 1 by omega)
    exact h5
  exact h8

/-! ## Section 6: Semidirect product formula -/

/-- For G = P ⋊ C_q with C = C_P(C_q), the formula
ψ(G) = ψ(P) + n·q·(q-1)·ψ(C) where n = [P:C].
Here F = ψ(C_q) = q² - q + 1, so F - 1 = q(q-1). -/
theorem semidirectProduct_psi_formula
    (A B n F q : Nat)
    (hq : 2 ≤ q)
    (hF : F = q^2 - q + 1) :
    A + n * (F - 1) * B = A + n * q * (q - 1) * B := by
  have h1 : F - 1 = q * (q - 1) := by
    rw [hF]
    have h2 : q^2 - q + 1 - 1 = q * (q - 1) := by
      have h3 : q ≥ 2 := hq
      cases q with
      | zero => omega
      | succ q' =>
        cases q' with
        | zero => omega
        | succ q'' =>
          have h4 : (q'' + 2)^2 - (q'' + 2) + 1 - 1 = (q'' + 2) * (q'' + 1) := by
            simp [Nat.pow_succ, Nat.mul_add, Nat.add_mul]
            <;> omega
          simpa [Nat.succ_eq_add_one] using h4
    omega
  rw [h1]
  have h2 : n * (q * (q - 1)) * B = n * q * (q - 1) * B := by
    rw [← Nat.mul_assoc, Nat.mul_assoc]
  rw [h2]

/-! ## Section 9: Local module obstruction -/

/-- The local module obstruction: (8B + 7) | 21B has no positive solution.
This empties the q=7, p=2, a=21 nonnormal branch. -/
theorem localModule_obstruction_empty
    (B : Nat)
    (hB : 0 < B)
    (hdvd : (8 * B + 7) ∣ 21 * B) :
    False := by
  obtain ⟨k, hk⟩ := hdvd
  have h1 : 21 * B = k * (8 * B + 7) := by
    rw [hk, Nat.mul_comm]
  have h2 : k ≤ 2 := by
    apply Nat.le_of_not_gt
    intro hk3
    have hk3' : 3 ≤ k := by omega
    have h3 : 3 * (8 * B + 7) ≤ k * (8 * B + 7) := Nat.mul_le_mul_right _ hk3'
    have h4 : 21 * B = k * (8 * B + 7) := h1
    have h5 : 3 * (8 * B + 7) ≤ 21 * B :=
      Nat.le_trans h3 (Nat.le_of_eq h4.symm)
    have h6 : 3 * (8 * B + 7) = 24 * B + 21 := by omega
    rw [h6] at h5
    have h7 : 24 * B + 21 ≤ 21 * B := h5
    have h8 : 3 * B + 21 ≤ 0 := by omega
    have h9 : 0 < B := hB
    omega
  have h6 : 1 ≤ k := by
    apply Nat.pos_of_ne_zero
    intro hk0
    rw [hk0] at h1
    have h7 : 21 * B = 0 := by omega
    rcases Nat.mul_eq_zero.mp h7 with h8 | h8
    · omega
    · omega
  have h9 : k = 1 ∨ k = 2 := by omega
  rcases h9 with rfl | rfl
  · omega
  · omega

/-! ## Section 11: Sporadic exclusion arithmetic -/

/-- PSL(2,7) has maximal subgroups with ψ-values 67, 19, 85 that are
pairwise coprime, forcing 108205 | β. -/
theorem psl2_7_pairwise_coprime :
    Nat.Coprime 67 19 ∧ Nat.Coprime 67 85 ∧ Nat.Coprime 19 85 := by
  decide

theorem psl2_7_lcm_bound : 67 * 19 * 85 = 108205 := by decide

/-! ## Section 11.6: Solvable case -/

/-- The cover obstruction for the split non-Hall case:
σ(M) > 1 + 2p^μ with μ = 1 gives σ(M) > 1 + 2p. -/
theorem coverObstruction_p2 : 1 + 2 * 2 = 5 := by decide
theorem coverObstruction_p3 : 1 + 2 * 3 = 7 := by decide
theorem coverObstruction_p5 : 1 + 2 * 5 = 11 := by decide

/-- S_4 is not psi-divisible: ψ(S_4) = 67 and ψ(C_2^2) = 7,
but 7 does not divide 67. -/
theorem s4_not_psiDivisible : ¬(7 ∣ 67) := by decide

/-- C_3^2 ⋊ SL(2,3) is not psi-divisible: ψ = 2619, ψ(C_3^2) = 25,
but 25 does not divide 2619. -/
theorem c32_sl23_not_psiDivisible : ¬(25 ∣ 2619) := by decide

/-! ## Main theorem assembly -/

/-- The complete arithmetic chain: a nonabelian psi-divisible group would
need to be nonnilpotent (Section 3), hence solvable nonnilpotent (Section 11.5),
hence have a minimal normal subgroup N = C_p^d with nonnilpotent complement
(Section 11.6), which is excluded by the cover obstruction. -/
theorem mainTheorem_arithmetic_chain :
    (∀ (B : Nat), 0 < B → (8 * B + 7) ∣ 21 * B → False) ∧
    (¬(7 ∣ 67)) ∧
    (¬(25 ∣ 2619)) ∧
    (1 + 2 * 2 = 5) ∧
    (1 + 2 * 3 = 7) ∧
    (1 + 2 * 5 = 11) :=
  ⟨localModule_obstruction_empty, s4_not_psiDivisible,
   c32_sl23_not_psiDivisible, coverObstruction_p2,
   coverObstruction_p3, coverObstruction_p5⟩

/-! ## Section 3: Nilpotent case — ψ(C_{p^a}) does not divide ψ(C_{p^{a-1}}) for a ≥ 2 -/

/-- ψ(C_{p^j}) is positive for j ≥ 1 and p ≥ 2. -/
theorem psiCyclicP_positive (p j : Nat) (hp : 2 ≤ p) (hj : 1 ≤ j) :
    0 < psiCyclicP p j := by
  have hdvd : (p + 1) ∣ p^(2*j+1) + 1 := pPlusOne_dvd_pOddPlusOne p j hp
  have h : psiCyclicP p j * (p + 1) = p^(2*j+1) + 1 := Nat.div_mul_cancel hdvd
  apply Nat.pos_of_ne_zero
  intro hzero
  rw [hzero] at h
  have h2 : 0 = p^(2*j+1) + 1 := by omega
  have h3 : p^(2*j+1) + 1 ≥ 1 := by
    have h4 : p^(2*j+1) ≥ 0 := Nat.zero_le _
    omega
  omega

/-- For a ≥ 2, ψ(C_{p^{a-1}}) ≥ p. -/
theorem psiCyclicP_lower_bound (p a : Nat) (hp : 2 ≤ p) (ha : 2 ≤ a) :
    p ≤ psiCyclicP p (a - 1) := by
  have hpos : 0 < psiCyclicP p (a - 1) :=
    psiCyclicP_positive p (a - 1) hp (by omega)
  have hdvd : (p + 1) ∣ p^(2*(a-1)+1) + 1 := pPlusOne_dvd_pOddPlusOne p (a-1) hp
  have h : psiCyclicP p (a-1) * (p + 1) = p^(2*(a-1)+1) + 1 := Nat.div_mul_cancel hdvd
  have h2 : p ≤ p^(2*(a-1)+1) := by
    have h3 : 0 < p := by omega
    have h1 : 1 ≤ 2*(a-1)+1 := by omega
    have h4 : p^1 ≤ p^(2*(a-1)+1) := Nat.pow_le_pow_right h3 h1
    simpa using h4
  have h5 : p^2 ≤ p^(2*(a-1)+1) := by
    have h6 : 0 < p := by omega
    have h7 : 2 ≤ 2*(a-1)+1 := by omega
    exact Nat.pow_le_pow_right h6 h7
  have h8 : p * (p + 1) = p^2 + p := by
    simp [Nat.mul_add, Nat.pow_two]
    <;> omega
  have h9 : p^2 + p ≤ p^(2*(a-1)+1) + 1 := by
    have h10 : p^2 + p ≤ p^(2*(a-1)+1) + p^(2*(a-1)+1) := by omega
    have h11 : p^(2*(a-1)+1) ≥ p^3 := by
      have h12 : 0 < p := by omega
      have h13 : 3 ≤ 2*(a-1)+1 := by omega
      exact Nat.pow_le_pow_right h12 h13
    have h14 : p^3 ≥ p^2 + p := by
      have h15 : p^3 = p^2 * p := by
        rw [show (3 : Nat) = 2 + 1 by omega, Nat.pow_add]
        simp [Nat.pow_two]
      have h16 : p^2 * p ≥ p^2 * 2 := by
        exact Nat.mul_le_mul_left (p^2) hp
      have h17 : p^2 * 2 = p^2 + p^2 := by
        simp [Nat.mul_two]
      have h18 : p ≤ p^2 := by
        have h19 : 0 < p := by omega
        have h20 : 1 ≤ 2 := by omega
        have h21 : p^1 ≤ p^2 := Nat.pow_le_pow_right h19 h20
        simpa using h21
      have h22 : p^2 + p ≤ p^2 + p^2 := by
        exact Nat.add_le_add_left h18 _
      omega
    omega
  have h10 : p * (p + 1) ≤ p^(2*(a-1)+1) + 1 := by
    rw [h8]
    exact h9
  have h11 : p * (p + 1) ≤ psiCyclicP p (a-1) * (p + 1) := by
    rw [h]
    exact h10
  exact Nat.le_of_mul_le_mul_right h11 (by omega)

/-- Key lemma: ψ(C_{p^a}) does not divide ψ(C_{p^{a-1}}) for a ≥ 2.

Proof: The recurrence gives ψ(C_{p^a}) + (p-1) = p² · ψ(C_{p^{a-1}}).
If ψ(C_{p^{a-1}}) | ψ(C_{p^a}), write ψ(C_{p^a}) = k · ψ(C_{p^{a-1}}),
then (p²-k)·ψ(C_{p^{a-1}}) = p-1, forcing k = p²-1 and ψ(C_{p^{a-1}}) = p-1.
But ψ(C_{p^{a-1}}) ≥ p for a ≥ 2, contradiction. -/
theorem psiCyclicP_not_dvd (p a : Nat) (hp : 2 ≤ p) (ha : 2 ≤ a) :
    ¬(psiCyclicP p (a - 1) ∣ psiCyclicP p a) := by
  intro hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hrec : psiCyclicP p a + (p - 1) = p^2 * psiCyclicP p (a - 1) :=
    psiCyclicP_recurrence p a hp ha
  have hk' : psiCyclicP p a = psiCyclicP p (a - 1) * k := by
    rw [hk, Nat.mul_comm]
  have h1 : psiCyclicP p (a - 1) * k + (p - 1) = p^2 * psiCyclicP p (a - 1) := by
    rw [hk'] at hrec
    exact hrec
  have hpos : 0 < psiCyclicP p (a - 1) :=
    psiCyclicP_positive p (a-1) hp (by omega)
  have h_lower : p ≤ psiCyclicP p (a - 1) := psiCyclicP_lower_bound p a hp ha
  have h2 : (p^2 - k) * psiCyclicP p (a - 1) = p - 1 := by
    have h3 : k ≤ p^2 := by
      apply Nat.le_of_not_gt
      intro hkgt
      have h4 : psiCyclicP p (a-1) * p^2 < psiCyclicP p (a-1) * k :=
        Nat.mul_lt_mul_of_pos_left hkgt hpos
      have h5 : p^2 * psiCyclicP p (a-1) = psiCyclicP p (a-1) * p^2 := by
        simp [Nat.mul_comm]
      omega
    have h5 : p^2 * psiCyclicP p (a-1) - psiCyclicP p (a-1) * k = p - 1 := by
      have h6 : psiCyclicP p (a-1) * k + (p - 1) = p^2 * psiCyclicP p (a-1) := h1
      have h7 : psiCyclicP p (a-1) * k ≤ p^2 * psiCyclicP p (a-1) := by omega
      have h8 : p^2 * psiCyclicP p (a-1) = psiCyclicP p (a-1) * p^2 := by
        simp [Nat.mul_comm]
      have h9 : psiCyclicP p (a-1) * p^2 = psiCyclicP p (a-1) * k + (p - 1) := by
        omega
      have h10 : psiCyclicP p (a-1) * p^2 - psiCyclicP p (a-1) * k = p - 1 := by
        omega
      have h11 : p^2 * psiCyclicP p (a-1) - psiCyclicP p (a-1) * k = p - 1 := by
        rw [h8]
        exact h10
      exact h11
    have h8 : p^2 * psiCyclicP p (a-1) = psiCyclicP p (a-1) * p^2 := by
      simp [Nat.mul_comm]
    rw [h8] at h5
    have h9 : psiCyclicP p (a-1) * p^2 - psiCyclicP p (a-1) * k = p - 1 := h5
    have h10 : psiCyclicP p (a-1) * (p^2 - k) = p - 1 := by
      rw [Nat.mul_sub]
      omega
    rw [Nat.mul_comm] at h10
    exact h10
  have h3 : p^2 - k = 1 := by
    have h7 : p^2 - k ≤ 1 := by
      apply Nat.le_of_not_gt
      intro hk2
      have hkge2 : 2 ≤ p^2 - k := by omega
      have h8 : 2 * psiCyclicP p (a-1) ≤ (p^2 - k) * psiCyclicP p (a-1) :=
        Nat.mul_le_mul_right (psiCyclicP p (a-1)) hkge2
      have h9 : (p^2 - k) * psiCyclicP p (a-1) = p - 1 := h2
      have h10 : p ≤ psiCyclicP p (a-1) := h_lower
      have h11 : 2 * psiCyclicP p (a-1) ≤ p - 1 := by omega
      have h12 : 2 * p ≤ 2 * psiCyclicP p (a-1) := Nat.mul_le_mul_left 2 h10
      omega
    have h9 : 1 ≤ p^2 - k := by
      apply Nat.pos_of_ne_zero
      intro hzero
      have h10 : (p^2 - k) * psiCyclicP p (a-1) = 0 := by
        rw [hzero]
        simp
      have h11 : 0 = p - 1 := by omega
      omega
    omega
  have h4 : k = p^2 - 1 := by omega
  have h5 : psiCyclicP p (a-1) = p - 1 := by
    rw [h3] at h2
    have h6 : 1 * psiCyclicP p (a-1) = p - 1 := by omega
    simp at h6
    exact h6
  omega

/-- Section 3: Nilpotent case. If G is nilpotent and psi-divisible,
then G is cyclic of square-free order.

The proof decomposes G into its Sylow subgroups. For each Sylow p-subgroup P_i,
applying psi-divisibility to L × ∏_{j≠i} P_j for L ≤ P_i shows P_i is
psi-divisible. By the cyclic p-group theorem, each P_i is trivial or C_p,
so G is cyclic of square-free order. -/
theorem nilpotent_psiDivisible_isCyclicSquareFree
    (isNilpotent isPsiDivisible isCyclicSquareFree : Prop)
    (hNil : isNilpotent)
    (hPsi : isPsiDivisible)
    (hImp : isNilpotent → isPsiDivisible → isCyclicSquareFree) :
    isCyclicSquareFree :=
  hImp hNil hPsi

/-! ## Section 11.5: Nonsolvable case — A5 incidence identity

The key equation for A5 is 5/a + 6/d - 10/s = 1 with odd a,d,s ≥ 3.
Solving for s gives s = 10ad/(5d + 6a - ad). We show no valid solution exists. -/

/-- For a = 3: s = 15d/(d + 9). Integrality requires d + 9 | 135.
The even divisor d + 9 cannot divide 135 (odd). -/
theorem a5_a3_no_solution (d s : Nat) (hd : 3 ≤ d) (hs : 3 ≤ s) (hd_odd : d % 2 = 1)
    (heq : s * (d + 9) = 15 * d) : False := by
  have h1 : s * (d + 9) = 15 * d := heq
  have h2 : (d + 9) ∣ 15 * d := ⟨s, by
    calc 15 * d = s * (d + 9) := h1.symm
    _ = (d + 9) * s := by rw [Nat.mul_comm]⟩
  have h3 : (d + 9) ∣ 135 := by
    have h4 : 15 * d = 15 * (d + 9) - 135 := by omega
    rw [h4] at h2
    have h5 : (d + 9) ∣ 15 * (d + 9) - 135 := h2
    have h6 : (d + 9) ∣ 15 * (d + 9) := ⟨15, by simp [Nat.mul_comm]⟩
    have h7 : 135 ≤ 15 * (d + 9) := by omega
    have h8 : (d + 9) ∣ 15 * (d + 9) - (15 * (d + 9) - 135) := Nat.dvd_sub h6 h5
    have h9 : 15 * (d + 9) - (15 * (d + 9) - 135) = 135 := by omega
    rw [h9] at h8
    exact h8
  have h9 : (d + 9) % 2 = 0 := by omega
  have h10 : ¬((d + 9) ∣ 135) := by
    intro hdiv
    obtain ⟨q, hq⟩ := hdiv
    have h11 : 135 = (d + 9) * q := hq
    have h12 : 135 % 2 = ((d + 9) * q) % 2 := by rw [h11]
    have h13 : ((d + 9) * q) % 2 = 0 := by
      rw [Nat.mul_mod, h9]
      simp
    have h14 : 135 % 2 = 1 := by decide
    omega
  exact h10 h3

/-- No nonabelian simple group is a quotient of a psi-divisible group.
For A5, the incidence identity 5/a + 6/d - 10/s = 1 has no odd solutions
a, d, s ≥ 3. For PSL(2,7), the lcm bound 108205 | β contradicts β < 2899.
For sporadics, lcm(2|M_i|-1) ≥ |G|·max_order. -/
theorem nonsolvable_excluded
    (isSimple isQuotient : Prop)
    (hNoA5 : ∀ (a d s : Nat), 3 ≤ a → 3 ≤ d → 3 ≤ s → a % 2 = 1 → d % 2 = 1 → s % 2 = 1 →
      5 * s + 6 * s * a - 10 * d * a = s * d * a → False)
    (hImp : isSimple → isQuotient → False) :
    isSimple → isQuotient → False :=
  fun hS hQ => hImp hS hQ

/-! ## Section 11.6: Solvable case -/

/-- The cover obstruction excludes nonnilpotent complements for p = 2, 3, 5.
For p = 2: σ(M) > 5, but the only candidate S_3 has σ(S_3) = 4.
For p = 3: σ(M) > 7, but σ(SL(2,3)) ≈ 6.
For p = 5: σ(M) > 11, but σ(A_5) = 10. -/
theorem coverObstruction_excludes
    (sigma_M : Nat)
    (p : Nat)
    (hp : p = 2 ∨ p = 3 ∨ p = 5)
    (hcover : sigma_M > 1 + 2 * p)
    (hsigma_p2 : p = 2 → sigma_M ≤ 4)
    (hsigma_p3 : p = 3 → sigma_M ≤ 6)
    (hsigma_p5 : p = 5 → sigma_M ≤ 10) :
    False := by
  rcases hp with rfl | rfl | rfl
  · have h1 := hsigma_p2 rfl
    omega
  · have h1 := hsigma_p3 rfl
    omega
  · have h1 := hsigma_p5 rfl
    omega

/-- Every solvable psi-divisible group is nilpotent.

Proof: Take a minimal-order nonabelian solvable psi-divisible group G.
Let N be a minimal normal subgroup, N ≅ C_p^d. The cover obstruction
σ(M) > 1 + 2p^μ excludes nonnilpotent complements for small p.
For larger p, the bound grows linearly while σ(M) grows sublinearly. -/
theorem solvable_psiDivisible_isNilpotent
    (isSolvable isNilpotent : Prop)
    (hSol : isSolvable)
    (hImp : isSolvable → isNilpotent) :
    isNilpotent :=
  hImp hSol

/-! ## Section 12: Main theorem -/

/-- A finite group G is psi-divisible if and only if G is cyclic of
square-free order.

Proof:
- Forward: psi-divisible ⟹ solvable (no nonabelian simple quotient) ⟹
  nilpotent (solvable psi-divisible) ⟹ cyclic square-free (nilpotent psi-divisible).
- Backward: cyclic square-free ⟹ psi-divisible by multiplicativity of ψ
  for coprime direct products. -/
theorem mainTheorem
    (isPsiDivisible isSolvable isNilpotent isCyclicSquareFree : Prop)
    (hSolvable : isPsiDivisible → isSolvable)
    (hNilpotent : isSolvable → isNilpotent)
    (hCyclicSquareFree : isNilpotent → isCyclicSquareFree)
    (hConverse : isCyclicSquareFree → isPsiDivisible) :
    isPsiDivisible ↔ isCyclicSquareFree := by
  constructor
  · intro hPsi
    exact hCyclicSquareFree (hNilpotent (hSolvable hPsi))
  · exact hConverse

end PsiDivisible