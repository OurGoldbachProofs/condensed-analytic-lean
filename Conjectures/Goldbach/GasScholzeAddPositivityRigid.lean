import Mathlib

namespace Conjectures.Goldbach.GasScholzeAddPositivityRigid_aux

lemma mulEquiv_int_zero (φ : ℤ ≃* ℤ) : φ 0 = 0 := by
  have h0 : φ 0 * φ 0 = φ 0 := by rw [← map_mul, zero_mul]
  have hfac : φ 0 * (φ 0 - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hz | ho
  · exact hz
  · have h1 : φ 0 = φ 1 := by rw [map_one]; linarith
    exact absurd (φ.injective h1) (by decide)

lemma mulEquiv_int_neg_one (φ : ℤ ≃* ℤ) : φ (-1) = -1 := by
  have hsq : φ (-1) ^ 2 = 1 := by
    rw [sq, ← map_mul]
    norm_num
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · have h : φ (-1) = φ 1 := by rw [map_one, h1]
    exact absurd (φ.injective h) (by decide)
  · exact hm1

lemma mulEquiv_int_neg (φ : ℤ ≃* ℤ) (x : ℤ) : φ (-x) = -φ x := by
  rw [show -x = (-1 : ℤ) * x by ring, map_mul, mulEquiv_int_neg_one, neg_one_mul]

lemma abs_symm_le (φ : ℤ ≃* ℤ)
    (h : ∀ a b : ℤ, |φ.symm (φ a + φ b)| ≤ |a| + |b|) (x : ℤ) :
    |φ.symm x| ≤ |x| := by
  have hnat : ∀ m : ℕ, |φ.symm (m : ℤ)| ≤ (m : ℤ) := by
    intro m
    induction m with
    | zero => simp [mulEquiv_int_zero]
    | succ m ih =>
      have heq : ((m + 1 : ℕ) : ℤ) = φ (φ.symm (m : ℤ)) + φ 1 := by
        rw [φ.apply_symm_apply, map_one]
        push_cast
        ring
      conv_lhs => rw [heq]
      have hle := h (φ.symm (m : ℤ)) 1
      rw [show |(1 : ℤ)| = 1 by decide] at hle
      push_cast
      linarith
  rcases Int.natAbs_eq x with hx | hx
  · have h0 : 0 ≤ x := hx ▸ Int.natCast_nonneg _
    rw [abs_of_nonneg h0, hx]
    exact hnat x.natAbs
  · conv_lhs => rw [hx, mulEquiv_int_neg, abs_neg]
    have := hnat x.natAbs
    have habs : (x.natAbs : ℤ) = |x| := (Int.abs_eq_natAbs x).symm
    linarith

lemma abs_eq_of_subadd (φ : ℤ ≃* ℤ)
    (h : ∀ a b : ℤ, |φ.symm (φ a + φ b)| ≤ |a| + |b|) (n : ℤ) :
    |φ n| = |n| := by
  have hsymm : ∀ x : ℤ, |φ.symm x| ≤ |x| := abs_symm_le φ h
  let N : ℤ := |n|
  let S : Finset ℤ := Finset.Icc (-N) N
  have hmemS : ∀ z : ℤ, z ∈ S ↔ |z| ≤ N := fun z => by
    simp only [S, Finset.mem_Icc, abs_le]
  have himg_sub : S.image φ.symm ⊆ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    exact (hmemS _).mpr ((hsymm z).trans ((hmemS z).mp hz))
  have himg_eq : S.image φ.symm = S := by
    apply Finset.eq_of_subset_of_card_le himg_sub
    rw [Finset.card_image_of_injective S φ.symm.injective]
  have hnS : n ∈ S := (hmemS n).mpr le_rfl
  rw [← himg_eq, Finset.mem_image] at hnS
  rcases hnS with ⟨y, hyS, hy⟩
  have hφn : φ n = y := by
    have := congrArg φ hy
    simpa using this.symm
  have hle1 : |φ n| ≤ |n| := by rw [hφn]; exact (hmemS y).mp hyS
  have hle2 : |n| ≤ |φ n| := by
    have := hsymm (φ n)
    simpa using this
  exact le_antisymm hle1 hle2

end Conjectures.Goldbach.GasScholzeAddPositivityRigid_aux

theorem Conjectures.Goldbach.GasScholzeAddPositivityRigid :
    (∀ φ : ℤ ≃* ℤ, (∀ a b : ℤ, |φ.symm (φ a + φ b)| ≤ |a| + |b|) → (∀ a b : ℤ, 0 < a → 0 < b → 0 < φ.symm (φ a + φ b)) → φ = MulEquiv.refl ℤ) := by
  intro φ hsub hpos
  have habs : ∀ x : ℤ, |φ.symm x| = |x| := fun x => by
    have hx := Conjectures.Goldbach.GasScholzeAddPositivityRigid_aux.abs_eq_of_subadd φ hsub (φ.symm x)
    simpa using hx.symm
  have hnat : ∀ m : ℕ, 0 < m → φ.symm (m : ℤ) = (m : ℤ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · simp
      · have ihm := ih hm_pos
        have hgt : 0 < φ.symm ((m + 1 : ℕ) : ℤ) := by
          have heq : ((m + 1 : ℕ) : ℤ) = φ (φ.symm (m : ℤ)) + φ 1 := by
            rw [φ.apply_symm_apply, map_one]
            push_cast
            ring
          rw [heq]
          apply hpos
          · rw [ihm]; exact_mod_cast hm_pos
          · norm_num
        have ha := habs ((m + 1 : ℕ) : ℤ)
        rw [abs_of_pos hgt, abs_of_nonneg (Int.natCast_nonneg _)] at ha
        exact ha
  have hsymm_id : ∀ x : ℤ, φ.symm x = x := by
    intro x
    rcases Int.natAbs_eq x with hx | hx
    · rcases eq_or_ne x.natAbs 0 with hz | hnz
      · have hx0 : x = 0 := by rw [hx, hz]; rfl
        rw [hx0, Conjectures.Goldbach.GasScholzeAddPositivityRigid_aux.mulEquiv_int_zero]
      · rw [hx]
        exact hnat x.natAbs (Nat.pos_of_ne_zero hnz)
    · rcases eq_or_ne x.natAbs 0 with hz | hnz
      · have hx0 : x = 0 := by rw [hx, hz]; rfl
        rw [hx0, Conjectures.Goldbach.GasScholzeAddPositivityRigid_aux.mulEquiv_int_zero]
      · rw [hx, Conjectures.Goldbach.GasScholzeAddPositivityRigid_aux.mulEquiv_int_neg,
          hnat x.natAbs (Nat.pos_of_ne_zero hnz)]
  ext x
  have hx := hsymm_id (φ x)
  simpa using hx.symm
