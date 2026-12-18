import Mathlib

theorem Conjectures.Goldbach.GasLpEscapesGaseous : (∀ p : ℝ, 0 < p → p < 1 → Summable (fun n : ℕ => |((n : ℝ) + 1) ^ (-(2 / p))| ^ p) ∧ ∀ l : ℝ, 0 < l → l < 1 → ¬ ∃ C : ℝ, ∀ n : ℕ, |((n : ℝ) + 1) ^ (-(2 / p))| ≤ C * l ^ n) := by
  intro p hp0 hp1
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  -- The `p`-th power of the weight is exactly `((n+1)^2)⁻¹`, a `p`-series term.
  have hterm : (fun n : ℕ => |((n : ℝ) + 1) ^ (-(2 / p))| ^ p)
      = fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹ := by
    funext n
    rw [abs_of_nonneg (Real.rpow_nonneg (hpos n).le _), ← Real.rpow_mul (hpos n).le]
    rw [show -(2 / p) * p = -2 by field_simp, Real.rpow_neg (hpos n).le, Real.rpow_two]
  constructor
  · rw [hterm]
    have hg : Summable (fun m : ℕ => (((m : ℝ)) ^ 2)⁻¹) := by simp
    have h := (summable_nat_add_iff (f := fun m : ℕ => (((m : ℝ)) ^ 2)⁻¹) 1).2 hg
    simpa [Nat.cast_add, Nat.cast_one] using h
  · -- Part two: polynomial decay cannot be dominated by geometric decay.
    intro l hl0 hl1
    rintro ⟨C, hC⟩
    have hC1 : 1 ≤ C := by
      have h0 := hC 0
      simpa [Real.one_rpow] using h0
    have hC0 : 0 ≤ C := le_trans zero_le_one hC1
    -- Raise the bound to the power `p`: it becomes `(n+1)^(-2) ≤ C^p (l^p)^n`.
    have key : ∀ n : ℕ, 1 ≤ C ^ p * (l ^ p) ^ n * ((n : ℝ) + 1) ^ 2 := by
      intro n
      have hb : ((n : ℝ) + 1) ^ (-(2 / p)) ≤ C * l ^ n := by
        have := hC n
        rwa [abs_of_pos (Real.rpow_pos_of_pos (hpos n) _)] at this
      have hrp := Real.rpow_le_rpow (Real.rpow_pos_of_pos (hpos n) _).le hb hp0.le
      rw [← Real.rpow_mul (hpos n).le, Real.mul_rpow hC0 (pow_nonneg hl0.le n)] at hrp
      rw [show -(2 / p) * p = -2 by field_simp] at hrp
      have hln : (l ^ n : ℝ) ^ p = (l ^ p) ^ n := by
        have h1 : (l ^ n : ℝ) = l ^ ((n : ℝ)) := (Real.rpow_natCast l n).symm
        have h2 : (l ^ p) ^ n = (l ^ p) ^ ((n : ℝ)) := (Real.rpow_natCast (l ^ p) n).symm
        rw [h1, h2, ← Real.rpow_mul hl0.le, ← Real.rpow_mul hl0.le]
        congr 1
        ring
      rw [hln] at hrp
      have hone : ((n : ℝ) + 1) ^ (-2 : ℝ) * ((n : ℝ) + 1) ^ 2 = 1 := by
        rw [Real.rpow_neg (hpos n).le, Real.rpow_two]
        field_simp
      have hmul := mul_le_mul_of_nonneg_right hrp (sq_nonneg ((n : ℝ) + 1))
      rw [hone] at hmul
      simpa [mul_assoc] using hmul
    have hr_pos : 0 < l ^ p := Real.rpow_pos_of_pos hl0 p
    have hr_lt : |l ^ p| < 1 := by
      rw [abs_of_pos hr_pos]
      exact (Real.rpow_lt_one_iff hl0.le).2 (Or.inr (Or.inr ⟨hl1, hp0⟩))
    have hA : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (l ^ p) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hr_lt
    -- Squeeze `(l^p)^n (n+1)^2` between `0` and `4 · n^2 (l^p)^n`.
    have hB : Filter.Tendsto (fun n : ℕ => ((l ^ p) ^ n) * ((n : ℝ) + 1) ^ 2) Filter.atTop
        (nhds 0) := by
      refine squeeze_zero' (f := fun n : ℕ => ((l ^ p) ^ n) * ((n : ℝ) + 1) ^ 2)
        (g := fun n : ℕ => 4 * ((n : ℝ) ^ 2 * (l ^ p) ^ n)) ?_ ?_ ?_
      · filter_upwards with n
        positivity
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hsq : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
        calc ((l ^ p) ^ n) * ((n : ℝ) + 1) ^ 2
            ≤ ((l ^ p) ^ n) * (4 * (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (pow_nonneg hr_pos.le n)
          _ = 4 * ((n : ℝ) ^ 2 * (l ^ p) ^ n) := by ring
      · simpa [mul_comm, mul_left_comm, mul_assoc] using hA.const_mul 4
    have hfin : Filter.Tendsto (fun n : ℕ => C ^ p * (((l ^ p) ^ n) * ((n : ℝ) + 1) ^ 2))
        Filter.atTop (nhds 0) := by
      have := hB.const_mul (C ^ p)
      simpa using this
    have hev1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ C ^ p * (((l ^ p) ^ n) * ((n : ℝ) + 1) ^ 2) := by
      filter_upwards with n
      have := key n
      simpa [mul_assoc] using this
    have hev2 : ∀ᶠ n : ℕ in Filter.atTop, C ^ p * (((l ^ p) ^ n) * ((n : ℝ) + 1) ^ 2) < 1 :=
      hfin.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
    linarith
