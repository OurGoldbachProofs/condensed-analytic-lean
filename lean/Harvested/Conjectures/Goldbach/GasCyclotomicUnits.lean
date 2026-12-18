import Mathlib

theorem Conjectures.Goldbach.GasCyclotomicUnits : (∀ d : ℕ, 1 ≤ d → ∃ g : PowerSeries ℤ, (∃ N k : ℕ, ∀ m : ℕ, |PowerSeries.coeff m g| ≤ (N : ℤ) * ((m : ℤ) + 1) ^ k) ∧ (1 - PowerSeries.X ^ d) * g = 1) := by
  intro d hd
  let g : PowerSeries ℤ := PowerSeries.mk (fun m => if d ∣ m then 1 else 0)
  refine ⟨g, ⟨1, 0, fun m => ?_⟩, ?_⟩
  · simp only [g, PowerSeries.coeff_mk, pow_zero, mul_one, Nat.cast_one]
    split_ifs <;> norm_num
  · ext m
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
    simp only [g, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hmd : d ≤ m
    · rw [if_pos hmd]
      by_cases h0 : m = 0
      · omega
      · rw [if_neg h0]
        have hiff : d ∣ m ↔ d ∣ (m - d) := by
          constructor
          · intro h
            exact Nat.dvd_sub_self_right.mpr (Or.inl h)
          · intro h
            have hsum := dvd_add h (dvd_refl d)
            rwa [Nat.sub_add_cancel hmd] at hsum
        by_cases hdvd : d ∣ m
        · rw [if_pos hdvd, if_pos (hiff.mp hdvd), sub_self]
        · rw [if_neg hdvd, if_neg (mt hiff.mpr hdvd), sub_self]
    · rw [if_neg hmd, sub_zero]
      by_cases h0 : m = 0
      · subst h0
        simp
      · rw [if_neg h0]
        have hnd : ¬ d ∣ m := fun h => hmd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h)
        rw [if_neg hnd]
