import Std

namespace NormalizerArithmetic

/-- The subtraction-free algebra behind the defect substitution in (10n). -/
theorem defect_factor_identity
    (a m v d c t F : Nat)
    (ht : t + m * c = a * d)
    (hF : F = 1 + a * v) :
    d + m * v * c + v * t = F * d := by
  calc
    d + m * v * c + v * t = d + v * (m * c + t) := by
      simp only [Nat.mul_add]
      ac_rfl
    _ = d + v * (a * d) := by
      rw [show m * c + t = a * d by simpa [Nat.add_comm] using ht]
    _ = (1 + a * v) * d := by
      simp only [Nat.add_mul, Nat.one_mul]
      ac_rfl
    _ = F * d := by rw [← hF]

/-- Multiplying the defect identity gives the factor relation used in (10n). -/
theorem normalizer_factor_identity
    (W a m v d c t F k : Nat)
    (hW : W = d * k * (d + m * v * c))
    (ht : t + m * c = a * d)
    (hF : F = 1 + a * v) :
    W + d * k * v * t = d * k * F * d := by
  calc
    W + d * k * v * t = d * k * (d + m * v * c) + d * k * v * t := by rw [hW]
    _ = d * k * (d + m * v * c + v * t) := by
      simp only [Nat.mul_add]
      ac_rfl
    _ = d * k * (F * d) := by rw [defect_factor_identity a m v d c t F ht hF]
    _ = d * k * F * d := by ac_rfl

/-- In the `q=7`, `p=2` branch, integrality of `B/7=c/t` forces `t ∣ 21`. -/
theorem orderSeven_defect_dvd_twentyOne
    (d c t : Nat)
    (ht : t + 8 * c = 21 * d)
    (htc : t ∣ c)
    (hcop : Nat.Coprime t d) :
    t ∣ 21 := by
  rcases htc with ⟨u, rfl⟩
  apply hcop.dvd_of_dvd_mul_right
  refine ⟨1 + 8 * u, ?_⟩
  rw [← ht]
  simp only [Nat.mul_add, Nat.mul_one]
  ac_rfl

/-- The concrete subtraction-free form of equation (10p). -/
theorem orderSeven_factor_identity
    (W d c t k : Nat)
    (hW : W = d * k * (d + 16 * c))
    (ht : t + 8 * c = 21 * d) :
    W + d * k * 2 * t = d * k * 43 * d := by
  exact normalizer_factor_identity W 21 8 2 d c t 43 k hW ht (by decide)

/-- Exact seed data for the infinite arithmetic control family following (10p). -/
theorem orderSeven_control_data :
    7 + 8 * 4459 = 21 * 1699 ∧
    73043 = 43 * 1699 - 2 * 7 ∧
    Nat.Coprime 1699 73043 := by
  decide

/-- The first modular-order certificate used by the control family. -/
theorem orderSeven_control_mod_1699 : 2 ^ 283 % 1699 = 1698 := by
  set_option exponentiation.threshold 40000 in
    decide

/-- The second modular-order certificate used by the control family. -/
theorem orderSeven_control_mod_73043 : 2 ^ 36521 % 73043 = 73042 := by
  set_option exponentiation.threshold 40000 in
    set_option maxRecDepth 100000 in
      decide

/-- Arithmetic certificate for the forced `C_2^3` and `C_2^4` subgroups. -/
theorem psi4459_subgroup_spectrum_data :
    1 + 7 * 2 = 15 ∧
    1 + 15 * 2 = 31 ∧
    2 ^ 5 % 31 = 1 ∧
    (∀ j ∈ [0, 1, 2, 3, 4], 2 ^ j % 31 ≠ 30) ∧
    5 * 7 * 31 = 1085 ∧
    4459 % 5 ≠ 0 ∧
    4459 % 31 ≠ 0 := by
  decide

theorem powTwo_mod_thirtyOne (n : Nat) :
    2 ^ n % 31 = 1 ∨ 2 ^ n % 31 = 2 ∨ 2 ^ n % 31 = 4 ∨
    2 ^ n % 31 = 8 ∨ 2 ^ n % 31 = 16 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      rcases ih with h | h | h | h | h <;> simp [h]

theorem powTwo_odd_mod_five (k : Nat) :
    2 ^ (2 * k + 1) % 5 = 2 ∨ 2 ^ (2 * k + 1) % 5 = 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
      have hexponent : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [hexponent, Nat.pow_add, Nat.mul_mod]
      rcases ih with h | h <;> simp [h]

theorem five_coprime_orderSeven_cofactor (k : Nat) :
    Nat.Coprime 5 (21 * (2 ^ (2 * k + 1) + 1)) := by
  rw [Nat.coprime_mul_iff_right]
  constructor
  · decide
  · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
    rcases powTwo_odd_mod_five k with h | h
    · have hw : (2 ^ (2 * k + 1) + 1) % 5 = 3 := by
        rw [Nat.add_mod, h]
      rw [hw]
      decide
    · have hw : (2 ^ (2 * k + 1) + 1) % 5 = 4 := by
        rw [Nat.add_mod, h]
      rw [hw]
      decide

theorem thirtyOne_coprime_orderSeven_cofactor (n : Nat) :
    Nat.Coprime 31 (21 * (2 ^ n + 1)) := by
  rw [Nat.coprime_mul_iff_right]
  constructor
  · decide
  · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
    rcases powTwo_mod_thirtyOne n with h | h | h | h | h
    all_goals
      rw [Nat.add_mod, h]
      decide

/-- The arithmetic core of (10s): the two subgroup sums and `7 ∣ B`
force `5 * 7 * 31 ∣ B` once the two ambient cofactors are coprime. -/
theorem orderSeven_subgroup_spectrum
    (B W : Nat)
    (h15 : 15 ∣ 21 * B * W)
    (h31 : 31 ∣ 21 * B * W)
    (h7 : 7 ∣ B)
    (hcop5 : Nat.Coprime 5 (21 * W))
    (hcop31 : Nat.Coprime 31 (21 * W)) :
    5 * 7 * 31 ∣ B := by
  have h5ambient : 5 ∣ 21 * B * W := Nat.dvd_trans (by decide) h15
  have h5product : 5 ∣ B * (21 * W) := by
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h5ambient
  have h5 : 5 ∣ B := hcop5.dvd_of_dvd_mul_right h5product
  have h31product : 31 ∣ B * (21 * W) := by
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h31
  have h31B : 31 ∣ B := hcop31.dvd_of_dvd_mul_right h31product
  have h35 : 5 * 7 ∣ B :=
    (by decide : Nat.Coprime 5 7).mul_dvd_of_dvd_of_dvd h5 h7
  exact (by decide : Nat.Coprime (5 * 7) 31).mul_dvd_of_dvd_of_dvd h35 h31B

/-- Equation (10s) with the two cofactor coprimality facts discharged from
the odd exponent itself. -/
theorem orderSeven_subgroup_spectrum_from_exponent
    (B k : Nat)
    (h15 : 15 ∣ 21 * B * (2 ^ (2 * k + 1) + 1))
    (h31 : 31 ∣ 21 * B * (2 ^ (2 * k + 1) + 1))
    (h7 : 7 ∣ B) :
    5 * 7 * 31 ∣ B := by
  exact orderSeven_subgroup_spectrum B (2 ^ (2 * k + 1) + 1) h15 h31 h7
    (five_coprime_orderSeven_cofactor k)
    (thirtyOne_coprime_orderSeven_cofactor (2 * k + 1))

/-- The combinatorial arithmetic core of the central p-torsion congruence
(B1).  A future finite-group layer only has to provide the three hypotheses:
the identity-coset sum, the sum decomposition, and divisibility of the
remaining cosets. -/
theorem centralPTorsion_sum_congruence
    (p cardE psiE rest psiP : Nat)
    (hpsi : psiP = psiE + rest)
    (hE : psiE + (p - 1) = p * cardE)
    (hrest : p * cardE ∣ rest) :
    p * cardE ∣ psiP + (p - 1) := by
  rcases hrest with ⟨k, hk⟩
  refine ⟨1 + k, ?_⟩
  calc
    psiP + (p - 1) = (psiE + rest) + (p - 1) := by rw [hpsi]
    _ = (psiE + (p - 1)) + rest := by ac_rfl
    _ = p * cardE + rest := by rw [hE]
    _ = p * cardE + p * cardE * k := by rw [hk]
    _ = p * cardE * (1 + k) := by
      simp only [Nat.mul_add, Nat.mul_one]

/-- A nontrivial natural number congruent to `1` modulo `m` is at least
`m + 1`. -/
theorem congruentOne_modulus_lowerBound
    (q m : Nat)
    (hq : 1 < q)
    (hmod : m ∣ q - 1) :
    m + 1 ≤ q := by
  rcases hmod with ⟨k, hk⟩
  have hqeq : q = m * k + 1 := by omega
  have hkne : k ≠ 0 := by
    intro hkzero
    subst k
    simp at hqeq
    omega
  have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hkne
  have hmle : m * 1 ≤ m * k := Nat.mul_le_mul_left m hkpos
  omega

/-- If both the quotient and modulus are odd, the first nontrivial value
congruent to `1` modulo `m` is at least `2*m + 1`.  Oddness is encoded by
`2 ∣ q - 1` and `Coprime 2 m`. -/
theorem oddCongruentOne_oddModulus_lowerBound
    (q m : Nat)
    (hq : 1 < q)
    (hquotientOdd : 2 ∣ q - 1)
    (hmodulusOdd : Nat.Coprime 2 m)
    (hmod : m ∣ q - 1) :
    2 * m + 1 ≤ q := by
  rcases hmod with ⟨k, hk⟩
  have hqeq : q = m * k + 1 := by omega
  have hkne : k ≠ 0 := by
    intro hkzero
    subst k
    simp at hqeq
    omega
  have hkpos : 0 < k := Nat.pos_of_ne_zero hkne
  have htwoProduct : 2 ∣ m * k := by simpa [hk] using hquotientOdd
  have htwoK : 2 ∣ k := hmodulusOdd.dvd_of_dvd_mul_left htwoProduct
  rcases htwoK with ⟨j, hj⟩
  have htwoLeK : 2 ≤ k := by
    rw [hj]
    have hjpos : 0 < j := by
      by_cases hjzero : j = 0
      · subst j
        omega
      · exact Nat.pos_of_ne_zero hjzero
    omega
  have hmul : m * 2 ≤ m * k := Nat.mul_le_mul_left m htwoLeK
  omega

/-- Arithmetic core of the lifted-cover obstruction after clearing the
positive denominators in
`t / L ≥ 1 + (t - 1) / beta`. -/
theorem affineCover_arithmetic_bound
    (t L beta : Nat)
    (ht : 1 < t)
    (hL : 0 < L)
    (hcover : L * beta + L * (t - 1) ≤ t * beta) :
    L < t ∧ L * (t - 1) ≤ beta * (t - L) := by
  have hLt : L < t := by
    by_cases h : L < t
    · exact h
    · have htL : t ≤ L := Nat.le_of_not_gt h
      have hcollapse : L * beta + L * (t - 1) ≤ L * beta :=
        Nat.le_trans hcover (Nat.mul_le_mul_right beta htL)
      have hzero : L * (t - 1) = 0 := by omega
      rcases Nat.mul_eq_zero.mp hzero with hLzero | htzero
      · exact (Nat.ne_of_gt hL hLzero).elim
      · have htm1 : 0 < t - 1 := Nat.sub_pos_of_lt ht
        exact (Nat.ne_of_gt htm1 htzero).elim
  constructor
  · exact hLt
  · have hdiff : L * (t - 1) ≤ t * beta - L * beta :=
      Nat.le_sub_of_add_le (by simpa [Nat.add_comm] using hcover)
    calc
      L * (t - 1) ≤ t * beta - L * beta := hdiff
      _ = (t - L) * beta := by rw [Nat.sub_mul]
      _ = beta * (t - L) := by ac_rfl

/-- Subtraction-safe arithmetic core of the affine Hall defect identity.
The first two hypotheses are exactly `A + (p - 1) = p*n` and
`T + (p - 1)D = p*n*B`; the fixed-space sum supplies `B ≤ D`. -/
theorem affineHall_defect_identity
    (p n A B T D : Nat)
    (hA : A + (p - 1) = p * n)
    (hT : T + (p - 1) * D = p * n * B)
    (hBD : B ≤ D) :
    A * B - T = (p - 1) * (D - B) := by
  have hAB : A * B + (p - 1) * B = p * n * B := by
    calc
      A * B + (p - 1) * B = (A + (p - 1)) * B := by
        rw [Nat.add_mul]
      _ = p * n * B := by rw [hA]
  have hbalance : A * B + (p - 1) * B = T + (p - 1) * D :=
    hAB.trans hT.symm
  have hmul : (p - 1) * B ≤ (p - 1) * D :=
    Nat.mul_le_mul_left (p - 1) hBD
  have hsub : A * B - T = (p - 1) * D - (p - 1) * B := by
    omega
  calc
    A * B - T = (p - 1) * D - (p - 1) * B := hsub
    _ = (p - 1) * (D - B) := by rw [Nat.mul_sub]

/-- The lcm of the element-order sums of all subspace dimensions through d. -/
def affineSubspaceLcm (p : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => Nat.lcm (affineSubspaceLcm p d) (p ^ (d + 2) - p + 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- The bounded arithmetic residue of the six-subspace argument in Section 7. -/
theorem affineRank_finite_residue :
    ((List.range' 6 13).flatMap fun d =>
      let bases := (List.range' 2 728).takeWhile fun p => p ^ (2 * d - 9) < 387572850
      let survivors := bases.filter fun p => affineSubspaceLcm p d < p ^ (4 * d)
      survivors.map fun p => (p, d)) = [(2, 6), (2, 7), (2, 8), (2, 9)] := by
  decide +kernel

/-- The finite-characteristic cutoffs from the three rank-four alternatives. -/
theorem affineFour_prime_bound (p : Nat)
    (h : p ^ 5 < 25920 ∨ p * (p - 1) < 24 ∨ p ^ 4 < 7200) : p < 11 := by
  apply Nat.lt_of_not_ge
  intro hp
  have h5 := Nat.pow_le_pow_left hp 5
  have h4 := Nat.pow_le_pow_left hp 4
  have hprod := Nat.mul_le_mul hp (show 10 ≤ p - 1 by omega)
  rcases h with h | h | h <;> omega

/-- The finite-characteristic cutoffs from the two rank-five alternatives. -/
theorem affineFive_prime_bound (p : Nat)
    (h : p ^ 9 < 63 * 25920 ∨ p ^ 4 * (p - 1) < 63 * 120) : p < 7 := by
  apply Nat.lt_of_not_ge
  intro hp
  have h9 := Nat.pow_le_pow_left hp 9
  have hprod := Nat.mul_le_mul (Nat.pow_le_pow_left hp 4) (show 6 ≤ p - 1 by omega)
  rcases h with h | h <;> omega

/-- A translation line witnesses failure for the last primitive group. -/
theorem affineFinal_witness : 1 + (3 - 1) * 3 = 7 ∧ 524023 % 7 = 3 := by decide

/-- An exact subgroup quotient cannot leave a positive remainder smaller than
FB in the equation FB*r = y*(m*FB+L) of Section 9. -/
theorem primeComplement_remainder (FB r y m L : Nat)
    (hpos : 0 < y * L) (hsmall : y * L < FB)
    (heq : FB * r = y * (m * FB + L)) : False := by
  have hdiv : FB ∣ y * (m * FB) := ⟨y * m, by
    rw [Nat.mul_comm m FB, ← Nat.mul_assoc, Nat.mul_comm y FB, Nat.mul_assoc]
  ⟩
  obtain ⟨z, hz⟩ := hdiv
  have key : FB * r = FB * z + y * L := by
    calc
      FB * r = y * (m * FB + L) := heq
      _ = y * (m * FB) + y * L := by rw [Nat.mul_add]
      _ = FB * z + y * L := by rw [hz]
  have hle : FB * z <= FB * r := by
    calc
      FB * z <= FB * z + y * L := Nat.le_add_right _ _
      _ = FB * r := key.symm
  have hsub : FB * (r - z) = y * L := by
    rw [Nat.mul_sub]
    omega
  have hdvd : FB ∣ y * L := ⟨r - z, hsub.symm⟩
  exact (Nat.not_le_of_gt hsmall) (Nat.le_of_dvd hpos hdvd)

end NormalizerArithmetic
