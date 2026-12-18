import Mathlib

theorem Conjectures.Goldbach.GasModPFiber : (∀ (p : ℕ) [Fact p.Prime], (∀ h : PowerSeries (ZMod p), ∃ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ ∀ n : ℕ, ((PowerSeries.coeff n f : ℤ) : ZMod p) = PowerSeries.coeff n h) ∧ (∀ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) → ((∀ n : ℕ, ((PowerSeries.coeff n f : ℤ) : ZMod p) = 0) ↔ ∃ g : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n g| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ f = (p : PowerSeries ℤ) * g))) := by
  intro p hp
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.out.pos
  constructor
  · intro h
    let f : PowerSeries ℤ := PowerSeries.mk (fun n => ((PowerSeries.coeff n h).val : ℤ))
    refine ⟨f, ⟨p, 0, fun n => ?_⟩, fun n => ?_⟩
    · simp only [f, PowerSeries.coeff_mk, pow_zero, mul_one]
      have hlt : (PowerSeries.coeff n h).val < p := ZMod.val_lt _
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast hlt.le
    · simp only [f, PowerSeries.coeff_mk, Int.cast_natCast, ZMod.natCast_zmod_val]
  · intro f ⟨N, k, hN⟩
    constructor
    · intro hzero
      let g : PowerSeries ℤ := PowerSeries.mk (fun n => PowerSeries.coeff n f / (p : ℤ))
      have hdvd : ∀ n : ℕ, (p : ℤ) ∣ PowerSeries.coeff n f := fun n =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (hzero n)
      refine ⟨g, ⟨N, k, fun n => ?_⟩, ?_⟩
      · simp only [g, PowerSeries.coeff_mk]
        have hmul : (p : ℤ) * (PowerSeries.coeff n f / (p : ℤ)) = PowerSeries.coeff n f :=
          Int.mul_ediv_cancel' (hdvd n)
        have h1 : |PowerSeries.coeff n f / (p : ℤ)| ≤ |PowerSeries.coeff n f| := by
          have hp1 : (1 : ℤ) ≤ |(p : ℤ)| := by
            rw [abs_of_pos hp_pos]
            exact_mod_cast hp.out.one_lt.le
          calc |PowerSeries.coeff n f / (p : ℤ)|
              = 1 * |PowerSeries.coeff n f / (p : ℤ)| := (one_mul _).symm
            _ ≤ |(p : ℤ)| * |PowerSeries.coeff n f / (p : ℤ)| :=
                mul_le_mul_of_nonneg_right hp1 (abs_nonneg _)
            _ = |(p : ℤ) * (PowerSeries.coeff n f / (p : ℤ))| := (abs_mul _ _).symm
            _ = |PowerSeries.coeff n f| := by rw [hmul]
        exact h1.trans (hN n)
      · ext n
        have hC : (p : PowerSeries ℤ) = PowerSeries.C (p : ℤ) := by simp
        rw [hC, PowerSeries.coeff_C_mul]
        simp only [g, PowerSeries.coeff_mk]
        exact (Int.mul_ediv_cancel' (hdvd n)).symm
    · rintro ⟨g, _, rfl⟩ n
      have hC : (p : PowerSeries ℤ) = PowerSeries.C (p : ℤ) := by simp
      rw [hC, PowerSeries.coeff_C_mul]
      simp
