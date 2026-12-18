import Mathlib

theorem Conjectures.Goldbach.GasWeylAlgebraChar0VsCharp :
    (∀ (K : Type) [Field K] [CharZero K] (V : Type) [AddCommGroup V] [Module K V]
      [FiniteDimensional K V] (A B : Module.End K V), A * B - B * A = 1 → Subsingleton V) ∧
    (∀ (p : ℕ) [Fact p.Prime], ∃ A B : Matrix (Fin p) (Fin p) (ZMod p), A * B - B * A = 1) := by
  constructor
  · intro K _ _ V _ _ _ A B h
    have ht : LinearMap.trace K V (A * B - B * A) = LinearMap.trace K V (1 : Module.End K V) := by
      rw [h]
    rw [map_sub, LinearMap.trace_mul_comm K A B, sub_self, LinearMap.trace_one K V] at ht
    have h0 : Module.finrank K V = 0 := by
      exact_mod_cast ht.symm
    exact (Module.finrank_zero_iff (R := K) (M := V)).mp h0
  · intro p hp
    haveI : Fact p.Prime := hp
    have hp2 : 2 ≤ p := hp.out.two_le
    let B : Matrix (Fin p) (Fin p) (ZMod p) := fun i j =>
      if (i : ℕ) = (j : ℕ) + 1 then 1 else 0
    let A : Matrix (Fin p) (Fin p) (ZMod p) := fun i j =>
      if (j : ℕ) = (i : ℕ) + 1 then (j : ℕ) else 0
    refine ⟨A, B, ?_⟩
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      by_cases h0 : (i : ℕ) = 0
      · have hAB : (∑ k : Fin p, A i k * B k i) = 1 := by
          rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin p)]
          · simp [A, B, h0]
          · intro k _ hk
            have hk1 : (k : ℕ) ≠ 1 := by
              intro hh
              exact hk (Fin.ext hh)
            simp only [A, B]
            simp [h0, hk1]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        have hBA : (∑ k : Fin p, B i k * A k i) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          simp only [A, B]
          have hk1 : (i : ℕ) ≠ (k : ℕ) + 1 := by omega
          simp [hk1]
        rw [hAB, hBA]
        simp
      · by_cases hlast : (i : ℕ) = p - 1
        · have hAB : (∑ k : Fin p, A i k * B k i) = 0 := by
            apply Finset.sum_eq_zero
            intro k _
            simp only [A, B]
            have hk1 : (k : ℕ) ≠ (i : ℕ) + 1 := by omega
            simp [hk1]
          have hBA : (∑ k : Fin p, B i k * A k i) = ((i : ℕ) : ZMod p) := by
            have hi1 : 0 < (i : ℕ) := by omega
            have hc : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
            rw [Finset.sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin p)]
            · simp [A, B, hc]
            · intro k _ hk
              have hk1 : (i : ℕ) ≠ (k : ℕ) + 1 := by
                intro hh
                exact hk (Fin.ext (by omega : (k : ℕ) = (i : ℕ) - 1))
              simp only [A, B]
              simp [hk1]
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
          rw [hAB, hBA]
          have hx : ((i : ℕ) : ZMod p) + 1 = 0 := by
            rw [← Nat.cast_one, ← Nat.cast_add]
            have h : (i : ℕ) + 1 = p := by omega
            rw [h]
            exact CharP.cast_eq_zero (ZMod p) p
          have hx2 : ((i : ℕ) : ZMod p) = -1 := eq_neg_of_add_eq_zero_left hx
          rw [hx2]
          ring
        · have hi0 : 0 < (i : ℕ) := by omega
          have hil : (i : ℕ) + 1 < p := by omega
          have hAB : (∑ k : Fin p, A i k * B k i) = (((i : ℕ) + 1 : ℕ) : ZMod p) := by
            rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, hil⟩ : Fin p)]
            · simp [A, B]
            · intro k _ hk
              have hk1 : (k : ℕ) ≠ (i : ℕ) + 1 := by
                intro hh
                exact hk (Fin.ext hh)
              simp only [A, B]
              simp [hk1]
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
          have hBA : (∑ k : Fin p, B i k * A k i) = ((i : ℕ) : ZMod p) := by
            have hc : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
            rw [Finset.sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin p)]
            · simp [A, B, hc]
            · intro k _ hk
              have hk1 : (i : ℕ) ≠ (k : ℕ) + 1 := by
                intro hh
                exact hk (Fin.ext (by omega : (k : ℕ) = (i : ℕ) - 1))
              simp only [A, B]
              simp [hk1]
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
          rw [hAB, hBA]
          push_cast
          ring
    · have hneq : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      have hAB0 : (∑ k : Fin p, A i k * B k j) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        simp only [A, B]
        by_cases h1 : (k : ℕ) = (i : ℕ) + 1
        · have h2 : ¬ ((k : ℕ) = (j : ℕ) + 1) := by omega
          rw [if_pos h1, if_neg h2]
          simp
        · rw [if_neg h1]
          simp
      have hBA0 : (∑ k : Fin p, B i k * A k j) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        simp only [A, B]
        by_cases h1 : (i : ℕ) = (k : ℕ) + 1
        · have h2 : ¬ ((j : ℕ) = (k : ℕ) + 1) := by omega
          rw [if_pos h1, if_neg h2]
          simp
        · rw [if_neg h1]
          simp
      rw [hAB0, hBA0, if_neg hij]
      simp
