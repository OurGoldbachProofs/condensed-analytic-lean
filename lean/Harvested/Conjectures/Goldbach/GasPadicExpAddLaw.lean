import Mathlib

namespace Conjectures.Goldbach.GasPadicExpAddLaw_aux

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def ratio (z : ℚ_[p]) : ℝ :=
  ‖z‖ * (p : ℝ) ^ (1 / ((p : ℝ) - 1))

theorem ratio_nonneg (z : ℚ_[p]) : 0 ≤ ratio z := by
  unfold ratio
  positivity

theorem ratio_lt {z : ℚ_[p]}
    (hz : ‖z‖ < (p : ℝ) ^ (-((1 : ℝ) / ((p : ℝ) - 1)))) :
    ratio z < 1 := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  rw [Real.rpow_neg hp0.le, ← one_div] at hz
  exact (lt_div_iff₀ (by positivity)).mp hz

theorem bound (z : ℚ_[p]) (n : ℕ) :
    ‖z ^ (n + 1) / ((n + 1).factorial : ℚ_[p])‖ ≤ ‖z‖ * ratio z ^ n := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hn : (p - 1) * multiplicity p (n + 1).factorial ≤ n :=
    Nat.le_of_lt_succ (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p n.succ_ne_zero)
  have hn' : ((p : ℝ) - 1) * (multiplicity p (n + 1).factorial : ℝ) ≤ n := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.out.one_lt.le]
    exact_mod_cast hn
  have hpow : (p : ℝ) ^ multiplicity p (n + 1).factorial ≤
      ((p : ℝ) ^ (1 / ((p : ℝ) - 1))) ^ n := by
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hp1.le
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (sub_pos.mpr hp1), mul_comm]
    exact hn'
  rw [norm_div, norm_pow, Padic.norm_eq_zpow_neg_valuation
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), Padic.valuation_natCast,
    zpow_neg, zpow_natCast, div_inv_eq_mul, pow_succ', ratio, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

theorem summable_terms {z : ℚ_[p]} (hz : ratio z < 1) :
    Summable (fun n : ℕ => ‖z ^ n / (n.factorial : ℚ_[p])‖) := by
  apply (summable_nat_add_iff 1).mp
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (bound z)
    ((summable_geometric_of_lt_one (ratio_nonneg z) hz).mul_left ‖z‖)

theorem isometry {x : ℚ_[p]} (hx : ratio x < 1) :
    ‖(∑' n : ℕ, x ^ n / (n.factorial : ℚ_[p])) - 1‖ = ‖x‖ := by
  rw [← (summable_terms hx).of_norm.sum_add_tsum_nat_add 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one]
  by_cases h : x = 0
  · simp [h, zero_pow]
  apply Padic.norm_eq_of_norm_sub_lt_right
  rw [show ∀ a : ℚ_[p], 1 + x + a - 1 - x = a by intro a; abel]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le
    (C := ‖x‖ * ratio x) ?_) (mul_lt_of_lt_one_right (norm_pos_iff.mpr h) hx)
  intro n
  exact (bound x (n + 1)).trans (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one (ratio_nonneg x) hx.le n.succ_ne_zero) (norm_nonneg _))

end Conjectures.Goldbach.GasPadicExpAddLaw_aux

open Conjectures.Goldbach.GasPadicExpAddLaw_aux

theorem Conjectures.Goldbach.GasPadicExpAddLaw : (∀ (p : ℕ) [Fact p.Prime] (x y : ℚ_[p]), ‖x‖ < (p : ℝ) ^ (-((1 : ℝ) / ((p : ℝ) - 1))) → ‖y‖ < (p : ℝ) ^ (-((1 : ℝ) / ((p : ℝ) - 1))) → let expP (z : ℚ_[p]) : ℚ_[p] := ∑' n : ℕ, z ^ n / (Nat.factorial n : ℚ_[p]); expP (x + y) = expP x * expP y ∧ ‖expP x - 1‖ = ‖x‖) := by
  intro p hp x y hx hy
  dsimp only
  refine ⟨?_, isometry (ratio_lt hx)⟩
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_terms (ratio_lt hx)) (summable_terms (ratio_lt hy))]
  apply tsum_congr
  intro n
  rw [(Commute.all x y).add_pow', Finset.sum_div]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [nsmul_eq_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hkl, Nat.cast_add_choose]
  field_simp [Nat.factorial_ne_zero]
