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

end NormalizerArithmetic
