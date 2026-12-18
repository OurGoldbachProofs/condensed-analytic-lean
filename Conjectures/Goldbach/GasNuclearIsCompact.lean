import Mathlib

open scoped Topology

theorem Conjectures.Goldbach.GasNuclearIsCompact :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : E →L[ℝ] E) (φ : ℕ → (E →L[ℝ] ℝ)) (y : ℕ → E), Summable (fun n : ℕ => ‖φ n‖ * ‖y n‖) → (∀ x : E, f x = ∑' n : ℕ, φ n x • y n) → IsCompactOperator f) := by
  intro E _ _ _ f φ y hsum hfx
  let T : ℕ → (E →L[ℝ] E) := fun n => (φ n).smulRight (y n)
  have hT_norm : ∀ n : ℕ, ‖T n‖ ≤ ‖φ n‖ * ‖y n‖ := fun n => by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun x => ?_
    simp only [T, ContinuousLinearMap.smulRight_apply, norm_smul]
    calc ‖φ n x‖ * ‖y n‖ ≤ (‖φ n‖ * ‖x‖) * ‖y n‖ :=
          mul_le_mul_of_nonneg_right ((φ n).le_opNorm x) (norm_nonneg _)
      _ = (‖φ n‖ * ‖y n‖) * ‖x‖ := by ring
  have hT_sum : Summable T := Summable.of_norm_bounded hsum hT_norm
  have hf_eq : f = ∑' n : ℕ, T n := by
    ext x
    rw [hfx x]
    change (∑' n : ℕ, (φ n) x • y n) = (ContinuousLinearMap.apply ℝ E x) (∑' n : ℕ, T n)
    rw [(ContinuousLinearMap.apply ℝ E x).map_tsum hT_sum]
    rfl
  have h_tendsto : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, T n) Filter.atTop (𝓝 f) := by
    rw [hf_eq]
    exact hT_sum.hasSum.tendsto_sum_nat
  have hT_comp : ∀ n : ℕ, IsCompactOperator (T n) := fun n => by
    have h1 : IsCompactOperator (φ n) := isCompactOperator_of_locallyCompactSpace_dom (φ n)
    have hc : Continuous (fun r : ℝ => r • y n) := continuous_id.smul continuous_const
    exact h1.continuous_comp hc
  have hF_comp : ∀ N : ℕ, IsCompactOperator ⇑(∑ n ∈ Finset.range N, T n) := by
    intro N
    induction N with
    | zero =>
      rw [Finset.sum_range_zero]
      exact (isCompactOperator_zero : IsCompactOperator (0 : E →L[ℝ] E))
    | succ N ih =>
      rw [Finset.sum_range_succ]
      exact ih.add (hT_comp N)
  exact isCompactOperator_of_tendsto h_tendsto (Filter.Eventually.of_forall hF_comp)
