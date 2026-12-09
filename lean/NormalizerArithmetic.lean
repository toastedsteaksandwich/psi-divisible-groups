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

/-- Exact numerical data used to reduce a hypothetical `psi(C)=4459`. -/
theorem psi4459_reduction_data :
    4459 + 1 = 4 * 1115 ∧
    (4459 + 1) % 8 ≠ 0 ∧
    3 * 4459 - 1 = 2 ^ 6 * 209 ∧
    1 + 63 * 64 < 4459 ∧
    2 * 4096 - 1 > 4459 ∧
    4459 - (2 * 2048 - 1) = 364 := by
  decide

/-- The five cyclic-maximal order-128 controls all miss `4459`. -/
theorem psi4459_order128_controls :
    2731 + 2732 = 5463 ∧
    2731 + 64 * 2 = 2859 ∧
    2731 + 32 * 2 + 32 * 4 = 2923 ∧
    2731 + 64 * 4 = 2987 ∧
    4459 ∉ ([5463, 2859, 2923, 2987] : List Nat) := by
  decide

/-- Arithmetic certificates for the cyclic-subgroup spectrum obstruction. -/
theorem psi4459_subgroup_spectrum_data :
    8 * 683 + 7 = 5471 ∧
    2 ^ 547 % 5471 = 1 ∧
    4459 % 5471 ≠ 0 ∧
    21 % 5471 ≠ 0 ∧
    8 * 171 + 7 = 5 ^ 3 * 11 ∧
    4459 % 5 ≠ 0 ∧
    21 % 5 ≠ 0 ∧
    8 * 43 + 7 = 3 ^ 3 * 13 ∧
    4459 % 3 ≠ 0 ∧
    21 % 9 ≠ 0 := by
  set_option exponentiation.threshold 1000 in
    set_option maxRecDepth 10000 in
      decide

end NormalizerArithmetic
