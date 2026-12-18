import Mathlib

namespace Conjectures.Goldbach

theorem GasHabiroCyclotomicDiv : (∀ m r n : ℕ, 1 ≤ m → r * m ≤ n → (Polynomial.cyclotomic m ℤ) ^ r ∣ ∏ k ∈ Finset.Icc 1 n, (1 - Polynomial.X ^ k : Polynomial ℤ)) ∧ (∀ m n : ℕ, 1 ≤ m → m ≤ n → Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))) (∏ k ∈ Finset.Icc 1 n, (1 - Polynomial.X ^ k : Polynomial ℤ)) = 0) := by
  constructor
  · intro m r n hm hn
    let s := (Finset.Icc 1 r).image (fun j => j * m)
    have hs : s.card = r := by
      dsimp [s]
      rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.mul_right_cancel hm h)]
      simp [Nat.card_Icc]
    have hsub : s ⊆ Finset.Icc 1 n := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hj₁ hm, (Nat.mul_le_mul_right m hj₂).trans hn⟩
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    rw [← hs, ← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro k hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
    apply dvd_sub_comm.mp
    apply (Polynomial.cyclotomic.dvd_X_pow_sub_one m ℤ).trans
    rw [Nat.mul_comm j m, pow_mul]
    simpa using sub_dvd_pow_sub_pow (Polynomial.X ^ m : Polynomial ℤ) 1 j
  · intro m n hm hn
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hm, hn⟩)
    simp [map_sub, (Complex.isPrimitiveRoot_exp m (by omega)).pow_eq_one]

end Conjectures.Goldbach
