import Mathlib

theorem Conjectures.Goldbach.GasBoundedDiskCauchyTempered : (∀ (f : ℂ → ℂ) (M : ℝ), 0 ≤ M → DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) → (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) → ∃ P : PowerSeries ℂ, (∀ m : ℕ, ‖PowerSeries.coeff m P‖ ≤ M) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun m : ℕ => PowerSeries.coeff m P * z ^ m) (f z)) := by
  intro f M _hM hf hbdd
  refine ⟨PowerSeries.mk (fun m => ((m.factorial : ℂ))⁻¹ * iteratedDeriv m f 0), ?_, ?_⟩
  · -- Cauchy's estimate on circles of radius `R → 1` bounds every Taylor coefficient.
    intro m
    have hbound : ∀ R : ℝ, 0 < R → R < 1 →
        ‖iteratedDeriv m f 0‖ ≤ (m.factorial : ℝ) * M / R ^ m := by
      intro R hR0 hR1
      have hdiff : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) R) :=
        (hf.mono (subset_trans Metric.closure_ball_subset_closedBall
          (Metric.closedBall_subset_ball hR1))).diffContOnCl
      have hC : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ M := by
        intro z hz
        have hzn : ‖z‖ = R := by
          have h' := hz
          rw [Metric.mem_sphere] at h'
          simpa [dist_eq_norm] using h'
        have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, hzn]
          exact hR1
        exact hbdd z hz1
      exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hR0 hdiff hC
    have hmain : ‖iteratedDeriv m f 0‖ ≤ (m.factorial : ℝ) * M := by
      have htend : Filter.Tendsto
          (fun k : ℕ => ‖iteratedDeriv m f 0‖ * (1 - 1 / ((k : ℝ) + 1)) ^ m)
          Filter.atTop (nhds ‖iteratedDeriv m f 0‖) := by
        have h0 : Filter.Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1) : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h1 : Filter.Tendsto (fun k : ℕ => (1 - 1 / ((k : ℝ) + 1) : ℝ)) Filter.atTop (nhds 1) := by
          simpa using (tendsto_const_nhds.sub h0)
        have h2 := h1.pow m
        have h3 := h2.const_mul ‖iteratedDeriv m f 0‖
        simpa using h3
      refine le_of_tendsto htend ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hR0 : 0 < 1 - 1 / ((k : ℝ) + 1) := by
        have : (1 : ℝ) / ((k : ℝ) + 1) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith
        linarith
      have hR1 : 1 - 1 / ((k : ℝ) + 1) < 1 := by
        have : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
        linarith
      have h := hbound _ hR0 hR1
      rw [le_div_iff₀ (pow_pos hR0 m)] at h
      simpa using h
    have hcoef : ‖PowerSeries.coeff m (PowerSeries.mk
        (fun m => ((m.factorial : ℂ))⁻¹ * iteratedDeriv m f 0))‖
        = ‖iteratedDeriv m f 0‖ / (m.factorial : ℝ) := by
      rw [PowerSeries.coeff_mk, norm_mul, norm_inv]
      have hf' : ‖((m.factorial : ℂ))‖ = (m.factorial : ℝ) := by simp
      rw [hf']
      field_simp
    rw [hcoef, div_le_iff₀ (by exact_mod_cast Nat.factorial_pos m)]
    simpa [mul_comm] using hmain
  · -- The Taylor series does reproduce `f` on the disc.
    intro z hz
    have h := Complex.hasSum_taylorSeries_on_ball (c := 0) (r := 1) hf hz
    simpa [PowerSeries.coeff_mk, smul_eq_mul, sub_zero, mul_assoc, mul_comm, mul_left_comm]
      using h
