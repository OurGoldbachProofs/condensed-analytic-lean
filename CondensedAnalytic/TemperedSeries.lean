import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Algebra.Order.AbsoluteValue.Int

/-!
# Gaseous Tempered Power and Laurent Series (`ℤ[[q]]_temp`, `ℤ((q))_temp`)

Core definitions for Clausen–Scholze's arithmetic gaseous ring `ℤ[[q]]_temp` (integer power series
with polynomial-growth coefficients) and punctured global gaseous curve `ℤ((q))_temp`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CondensedAnalytic

/-- Polynomial-growth (tempered) predicate on integer formal power series `ℤ⟦X⟧`. -/
def IsTempered (f : PowerSeries ℤ) : Prop :=
  ∃ N k : ℕ, ∀ m : ℕ, |PowerSeries.coeff m f| ≤ (N : ℤ) * ((m : ℤ) + 1) ^ k

/-- Polynomial-growth (tempered) predicate on integer formal Laurent series `ℤ⸨X⸩`. -/
def IsTemperedLaurent (f : LaurentSeries ℤ) : Prop :=
  ∃ L N k : ℕ,
    (∀ n : ℤ, n < -(L : ℤ) → f.coeff n = 0) ∧
    (∀ m : ℕ, |f.coeff (m : ℤ)| ≤ (N : ℤ) * ((m : ℤ) + 1) ^ k)

/-- Multiplicative upper bound helper used in gaseous remainder growth estimates. -/
theorem nat_add_add_one_pow_le (k n t : ℕ) :
    (n + t + 1) ^ k ≤ ((n + 1) * (t + 1)) ^ k := by
  apply Nat.pow_le_pow_left
  have h2 : (n + 1) * (t + 1) = n * t + (n + t + 1) := by ring
  omega

theorem isTempered_zero : IsTempered (0 : PowerSeries ℤ) := by
  refine ⟨0, 0, fun m => ?_⟩
  simp

theorem isTempered_one : IsTempered (1 : PowerSeries ℤ) := by
  refine ⟨1, 0, fun m => ?_⟩
  by_cases hm : m = 0
  · subst hm; simp
  · simp [PowerSeries.coeff_one, hm]

theorem isTempered_X : IsTempered (PowerSeries.X : PowerSeries ℤ) := by
  refine ⟨1, 0, fun m => ?_⟩
  by_cases hm : m = 1
  · subst hm; simp
  · simp [PowerSeries.coeff_X, hm]

theorem isTempered_neg {f : PowerSeries ℤ} (hf : IsTempered f) : IsTempered (-f) := by
  rcases hf with ⟨N, k, hN⟩
  refine ⟨N, k, fun m => ?_⟩
  simpa [map_neg, abs_neg] using hN m

theorem isTempered_add {f g : PowerSeries ℤ} (hf : IsTempered f) (hg : IsTempered g) :
    IsTempered (f + g) := by
  rcases hf with ⟨N₁, k₁, h₁⟩
  rcases hg with ⟨N₂, k₂, h₂⟩
  refine ⟨N₁ + N₂, max k₁ k₂, fun m => ?_⟩
  have hm1 : (1 : ℤ) ≤ (m : ℤ) + 1 := by omega
  have hk₁ : ((m : ℤ) + 1) ^ k₁ ≤ ((m : ℤ) + 1) ^ max k₁ k₂ :=
    pow_le_pow_right₀ hm1 (le_max_left _ _)
  have hk₂ : ((m : ℤ) + 1) ^ k₂ ≤ ((m : ℤ) + 1) ^ max k₁ k₂ :=
    pow_le_pow_right₀ hm1 (le_max_right _ _)
  have hN₁ : (0 : ℤ) ≤ N₁ := Nat.cast_nonneg _
  have hN₂ : (0 : ℤ) ≤ N₂ := Nat.cast_nonneg _
  calc
    |PowerSeries.coeff m (f + g)| = |PowerSeries.coeff m f + PowerSeries.coeff m g| := by
      rw [map_add]
    _ ≤ |PowerSeries.coeff m f| + |PowerSeries.coeff m g| := abs_add_le _ _
    _ ≤ (N₁ : ℤ) * ((m : ℤ) + 1) ^ k₁ + (N₂ : ℤ) * ((m : ℤ) + 1) ^ k₂ := add_le_add (h₁ m) (h₂ m)
    _ ≤ (N₁ : ℤ) * ((m : ℤ) + 1) ^ max k₁ k₂ + (N₂ : ℤ) * ((m : ℤ) + 1) ^ max k₁ k₂ :=
      add_le_add (mul_le_mul_of_nonneg_left hk₁ hN₁) (mul_le_mul_of_nonneg_left hk₂ hN₂)
    _ = ((N₁ + N₂ : ℕ) : ℤ) * ((m : ℤ) + 1) ^ max k₁ k₂ := by push_cast; ring

end CondensedAnalytic
