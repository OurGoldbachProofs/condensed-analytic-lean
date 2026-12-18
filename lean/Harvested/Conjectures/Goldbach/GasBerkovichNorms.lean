import Mathlib

theorem Conjectures.Goldbach.GasBerkovichNorms : ((∀ t : ℝ, 0 < t → t ≤ 1 → (∀ a b : ℤ, (|(a * b : ℤ)| : ℝ) ^ t = (|a| : ℝ) ^ t * (|b| : ℝ) ^ t) ∧ (∀ a b : ℤ, (|(a + b : ℤ)| : ℝ) ^ t ≤ (|a| : ℝ) ^ t + (|b| : ℝ) ^ t)) ∧ (∀ (p : ℕ) [Fact p.Prime] (t : ℝ), 0 < t → (∀ a b : ℤ, (‖((a * b : ℤ) : ℚ_[p])‖ : ℝ) ^ t = (‖(a : ℚ_[p])‖ : ℝ) ^ t * (‖(b : ℚ_[p])‖ : ℝ) ^ t) ∧ (∀ a b : ℤ, (‖((a + b : ℤ) : ℚ_[p])‖ : ℝ) ^ t ≤ max ((‖(a : ℚ_[p])‖ : ℝ) ^ t) ((‖(b : ℚ_[p])‖ : ℝ) ^ t)))) := by
  constructor
  · intro t ht0 ht1
    constructor
    · intro a b
      have hcast : ((a * b : ℤ) : ℝ) = (a : ℝ) * (b : ℝ) := by push_cast; ring
      rw [hcast, abs_mul]
      exact Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
    · intro a b
      have h1 : (|(a + b : ℤ)| : ℝ) ≤ (|a| : ℝ) + (|b| : ℝ) := by
        push_cast
        exact abs_add_le _ _
      calc (|(a + b : ℤ)| : ℝ) ^ t
          ≤ ((|a| : ℝ) + (|b| : ℝ)) ^ t := Real.rpow_le_rpow (by positivity) h1 ht0.le
        _ ≤ (|a| : ℝ) ^ t + (|b| : ℝ) ^ t :=
            Real.rpow_add_le_add_rpow (by positivity) (by positivity) ht0.le ht1
  · intro p _ t ht0
    constructor
    · intro a b
      have hcast : ((a * b : ℤ) : ℚ_[p]) = (a : ℚ_[p]) * (b : ℚ_[p]) := by push_cast; ring
      rw [hcast, norm_mul]
      exact Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
    · intro a b
      have hcast : ((a + b : ℤ) : ℚ_[p]) = (a : ℚ_[p]) + (b : ℚ_[p]) := by push_cast; ring
      rw [hcast]
      have h := IsUltrametricDist.norm_add_le_max (a : ℚ_[p]) (b : ℚ_[p])
      calc (‖(a : ℚ_[p]) + (b : ℚ_[p])‖ : ℝ) ^ t
          ≤ (max ‖(a : ℚ_[p])‖ ‖(b : ℚ_[p])‖ : ℝ) ^ t :=
            Real.rpow_le_rpow (norm_nonneg _) h ht0.le
        _ ≤ max ((‖(a : ℚ_[p])‖ : ℝ) ^ t) ((‖(b : ℚ_[p])‖ : ℝ) ^ t) := by
            rcases le_total ‖(a : ℚ_[p])‖ ‖(b : ℚ_[p])‖ with hle | hle
            · rw [max_eq_right hle]; exact le_max_right _ _
            · rw [max_eq_left hle]; exact le_max_left _ _

