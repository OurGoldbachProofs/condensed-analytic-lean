import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

theorem Conjectures.Goldbach.GasScholzeRealTropicalLimit : (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Filter.Tendsto (fun s : ℝ => (a ^ (1 / s) + b ^ (1 / s)) ^ s) (nhdsWithin 0 (Set.Ioi 0)) (nhds (max a b))) := by
  intro a b ha hb
  have hu : Filter.Tendsto (fun s : ℝ => (2 : ℝ) ^ s * max a b)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (max a b)) := by
    have h := (Real.continuousAt_const_rpow (a := 2) (b := 0) two_ne_zero).tendsto
    simpa only [Real.rpow_zero, one_mul] using
      (h.mul_const (max a b)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have bounds : ∀ s : ℝ, 0 < s →
      max a b ≤ (a ^ (1 / s) + b ^ (1 / s)) ^ s ∧
      (a ^ (1 / s) + b ^ (1 / s)) ^ s ≤ (2 : ℝ) ^ s * max a b := by
    intro s hs
    rw [one_div]
    let x := a ^ s⁻¹
    let y := b ^ s⁻¹
    have hx : 0 ≤ x := Real.rpow_nonneg ha _
    have hy : 0 ≤ y := Real.rpow_nonneg hb _
    have hm : 0 ≤ max x y := hx.trans (le_max_left _ _)
    have he : (max x y) ^ s = max a b := by
      rw [Real.rpow_max hx hy hs.le]
      exact congrArg₂ max (Real.rpow_inv_rpow ha hs.ne') (Real.rpow_inv_rpow hb hs.ne')
    constructor
    · rw [← he]
      exact Real.rpow_le_rpow hm (max_le (le_add_of_nonneg_right hy)
        (le_add_of_nonneg_left hx)) hs.le
    · calc
        (x + y) ^ s ≤ (2 * max x y) ^ s := by
          apply Real.rpow_le_rpow (add_nonneg hx hy) _ hs.le
          rw [two_mul]
          exact add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = _ := by rw [Real.mul_rpow zero_le_two hm, he]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (bounds s hs).1
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (bounds s hs).2
