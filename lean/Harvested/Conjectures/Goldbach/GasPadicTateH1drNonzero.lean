import Mathlib

theorem Conjectures.Goldbach.GasPadicTateH1drNonzero : (∀ (p : ℕ) [Fact p.Prime], let f : PowerSeries ℚ_[p] := PowerSeries.mk (fun m : ℕ => if m + 1 = p ^ (Nat.log p (m + 1)) then (p : ℚ_[p]) ^ (Nat.log p (m + 1)) else 0); Filter.Tendsto (fun m : ℕ => ‖PowerSeries.coeff m f‖) Filter.atTop (nhds 0) ∧ (¬ ∃ F : PowerSeries ℚ_[p], Filter.Tendsto (fun m : ℕ => ‖PowerSeries.coeff m F‖) Filter.atTop (nhds 0) ∧ PowerSeries.derivative F = f) ∧ (∀ r : ℝ, 0 < r → r < 1 → ∃ F : PowerSeries ℚ_[p], Filter.Tendsto (fun m : ℕ => ‖PowerSeries.coeff m F‖ * r ^ m) Filter.atTop (nhds 0) ∧ PowerSeries.derivative F = f)) := by
  intro p hp f
  have hp1 : 1 < p := hp.out.one_lt
  have hpos : 0 < p := hp.out.pos
  have hf (m : ℕ) : PowerSeries.coeff m f =
      if m + 1 = p ^ Nat.log p (m + 1) then (p : ℚ_[p]) ^ Nat.log p (m + 1) else 0 := by
    simp only [f, PowerSeries.coeff_mk]
  refine ⟨?_, ?_, ?_⟩
  · have hl : Filter.Tendsto (fun m : ℕ => Nat.log p (m + 1)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop.2 fun b => ?_
      filter_upwards [Filter.eventually_ge_atTop (p ^ b)] with m hm
      exact (Nat.le_log_iff_pow_le hp1 (Nat.succ_ne_zero m)).2 (hm.trans (Nat.le_succ m))
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (norm_nonneg (p : ℚ_[p])) (Padic.norm_p_lt_one (p := p))).comp hl
    apply squeeze_zero (fun _ => norm_nonneg _) _ ht
    intro m
    rw [hf]
    simp only [Function.comp_apply]
    split
    · exact le_of_eq (norm_pow _ _)
    · rw [norm_zero]
      positivity
  · rintro ⟨F, hF, hd⟩
    have ones (k : ℕ) : PowerSeries.coeff (p ^ k) F = 1 := by
      have h := congrArg (PowerSeries.coeff (p ^ k - 1)) hd
      have hs : p ^ k - 1 + 1 = p ^ k := Nat.sub_add_cancel (pow_pos hpos k)
      rw [PowerSeries.coeff_derivative, hf, hs, Nat.log_pow hp1, ite_eq_left rfl,
        ← Nat.cast_add_one, hs, Nat.cast_pow] at h
      have hn : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hpos.ne')
      exact mul_right_cancel₀ hn (h.trans (one_mul _).symm)
    have hz := hF.comp (tendsto_pow_atTop_atTop_of_one_lt hp1)
    have he : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, ones, norm_one] using hz
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds he)
  · intro r hr hr1
    let F : PowerSeries ℚ_[p] := PowerSeries.mk fun m =>
      if m = p ^ Nat.log p m then 1 else 0
    have hF (m : ℕ) : PowerSeries.coeff m F = if m = p ^ Nat.log p m then 1 else 0 := by
      simp only [F, PowerSeries.coeff_mk]
    refine ⟨F, ?_, ?_⟩
    · apply squeeze_zero (fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hr.le m)) _
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1)
      intro m
      rw [hF]
      split
      · simp
      · simp only [norm_zero, zero_mul]
        exact pow_nonneg hr.le _
    · ext m
      rw [PowerSeries.coeff_derivative, hf, hF, ← Nat.cast_add_one]
      split
      · rename_i hm
        rw [one_mul, congrArg (Nat.cast : ℕ → ℚ_[p]) hm, Nat.cast_pow]
      · rw [zero_mul]
