import Mathlib

theorem Conjectures.Goldbach.GasHomRealIntZero : ((∀ (S : LightProfinite.{0}) (f : S × ℝ → ℤ), Continuous f → (∀ s x y, f (s, x + y) = f (s, x) + f (s, y)) → ∀ s x, f (s, x) = 0) ∧ (¬ ∃ a : ℕ → ℝ, Filter.Tendsto a Filter.atTop (nhds 0) ∧ ∀ n : ℕ, a n - a (n + 1) = ((n : ℝ) + 1)⁻¹)) := by
  constructor
  · intro S f hcont hadd s x
    have h2 : ∀ n : ℕ, f (s, x) = (2 : ℤ) ^ n * f (s, x / (2 : ℝ) ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          have hsplit : x / (2 : ℝ) ^ n = x / (2 : ℝ) ^ (n + 1) + x / (2 : ℝ) ^ (n + 1) := by
            rw [pow_succ]
            field_simp
            ring
          calc f (s, x) = (2 : ℤ) ^ n * f (s, x / (2 : ℝ) ^ n) := ih
            _ = (2 : ℤ) ^ n * (f (s, x / (2 : ℝ) ^ (n + 1)) + f (s, x / (2 : ℝ) ^ (n + 1))) := by
                rw [hsplit, hadd]
            _ = (2 : ℤ) ^ (n + 1) * f (s, x / (2 : ℝ) ^ (n + 1)) := by
                rw [pow_succ]
                ring
    by_contra hx
    have hpos : 0 < (f (s, x)).natAbs := Int.natAbs_pos.mpr hx
    have hdvd : (2 : ℕ) ^ ((f (s, x)).natAbs + 1) ∣ (f (s, x)).natAbs := by
      have h := h2 ((f (s, x)).natAbs + 1)
      have hd : (2 : ℤ) ^ ((f (s, x)).natAbs + 1) ∣ f (s, x) := ⟨f (s, x / (2 : ℝ) ^ ((f (s, x)).natAbs + 1)), h⟩
      have := Int.natAbs_dvd_natAbs.mpr hd
      simpa using this
    have hle := Nat.le_of_dvd hpos hdvd
    have hlt : (f (s, x)).natAbs < (2 : ℕ) ^ ((f (s, x)).natAbs + 1) := by
      have h := Nat.lt_two_pow_self (n := (f (s, x)).natAbs + 1)
      omega
    omega
  · rintro ⟨a, ha0, hrec⟩
    have htel : ∀ N : ℕ, a 0 - a N = ∑ i ∈ Finset.range N, (1 : ℝ) / (i + 1) := by
      intro N
      have h := Finset.sum_range_sub' (f := a) N
      rw [← h]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hrec i]
      ring
    have h1 : Filter.Tendsto (fun N => a 0 - a N) Filter.atTop (nhds (a 0)) := by
      simpa using (tendsto_const_nhds.sub ha0)
    have h2 := Real.tendsto_sum_range_one_div_nat_succ_atTop
    have hfun : (fun N => a 0 - a N) = fun N => ∑ i ∈ Finset.range N, (1 : ℝ) / (i + 1) := funext htel
    rw [hfun] at h1
    have hbig := h2.eventually (Filter.eventually_gt_atTop (a 0 + 1))
    have hsmall := h1.eventually (eventually_lt_nhds (by linarith : a 0 < a 0 + 1))
    obtain ⟨N, hNbig, hNsmall⟩ := (hbig.and hsmall).exists
    linarith

