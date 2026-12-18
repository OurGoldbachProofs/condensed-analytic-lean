import Mathlib

theorem Conjectures.Goldbach.GasBerkovichPowerFlowAction : ((∀ (R : Type) [CommRing R] (v : R → ℝ), v 0 = 0 → v 1 = 1 → (∀ x, 0 ≤ v x) → (∀ x y, v (x * y) = v x * v y) → (∀ x y, v (x + y) ≤ max (v x) (v y)) → ∀ t : ℝ, 0 < t → (v 0) ^ t = 0 ∧ (v 1) ^ t = 1 ∧ (∀ x, 0 ≤ (v x) ^ t) ∧ (∀ x y, (v (x * y)) ^ t = (v x) ^ t * (v y) ^ t) ∧ (∀ x y, (v (x + y)) ^ t ≤ max ((v x) ^ t) ((v y) ^ t))) ∧ (∀ t : ℝ, 0 < t → ((∀ a b : ℤ, (|(a + b : ℤ)| : ℝ) ^ t ≤ (|a| : ℝ) ^ t + (|b| : ℝ) ^ t) ↔ t ≤ 1))) := by
  constructor
  · intro R _ v hv0 hv1 hvnn hvmul hvadd t ht
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hv0, Real.zero_rpow ht.ne']
    · rw [hv1, Real.one_rpow]
    · intro x
      exact Real.rpow_nonneg (hvnn x) t
    · intro x y
      rw [hvmul x y, Real.mul_rpow (hvnn x) (hvnn y)]
    · intro x y
      calc
        (v (x + y)) ^ t ≤ (max (v x) (v y)) ^ t :=
          Real.rpow_le_rpow (hvnn _) (hvadd x y) ht.le
        _ = max ((v x) ^ t) ((v y) ^ t) :=
          Real.rpow_max (hvnn x) (hvnn y) ht.le
  · intro t ht
    constructor
    · intro h
      have h2 := h 1 1
      norm_num [Real.one_rpow] at h2
      have h2' : (2 : ℝ) ^ t ≤ (2 : ℝ) := by
        simpa using h2
      have hlog : Real.log ((2 : ℝ) ^ t) ≤ Real.log (2 : ℝ) :=
        Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) t) h2'
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
      have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      nlinarith
    · intro ht1 a b
      have habs : |(((a + b : ℤ) : ℝ))| ≤ |(a : ℝ)| + |(b : ℝ)| := by
        have h := abs_add_le (a : ℝ) (b : ℝ)
        simpa [Int.cast_add] using h
      have hmain : |(((a + b : ℤ) : ℝ))| ^ t ≤ |(a : ℝ)| ^ t + |(b : ℝ)| ^ t := by
        calc
          |(((a + b : ℤ) : ℝ))| ^ t ≤ (|(a : ℝ)| + |(b : ℝ)|) ^ t :=
            Real.rpow_le_rpow (abs_nonneg _) habs ht.le
          _ ≤ |(a : ℝ)| ^ t + |(b : ℝ)| ^ t :=
            Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) ht.le ht1
      simpa [Int.cast_abs] using hmain
