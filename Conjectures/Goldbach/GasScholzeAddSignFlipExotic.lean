import Mathlib

theorem Conjectures.Goldbach.GasScholzeAddSignFlipExotic : (∃ φ : ℤ ≃* ℤ, φ.symm (φ 1 + φ 1) = -2 ∧ ∀ a b : ℤ, |φ.symm (φ a + φ b)| ≤ |a| + |b|) := by
  let f : ℤ →* ℤ :=
    { toFun := fun z => (-1 : ℤ) ^ ArithmeticFunction.cardFactors z.natAbs * z
      map_one' := by
        simp
      map_mul' := by
        intro x y
        by_cases hx : x = 0
        · subst x
          simp
        by_cases hy : y = 0
        · subst y
          simp
        have hx' : x.natAbs ≠ 0 := by
          simpa [Int.natAbs_eq_zero] using hx
        have hy' : y.natAbs ≠ 0 := by
          simpa [Int.natAbs_eq_zero] using hy
        simp only [Int.natAbs_mul]
        rw [ArithmeticFunction.cardFactors_mul hx' hy', pow_add]
        ring }
  have hfabs_nat : ∀ z : ℤ, (f z).natAbs = z.natAbs := by
    intro z
    simp [f, Int.natAbs_mul, Int.natAbs_pow]
  have hfabs : ∀ z : ℤ, |f z| = |z| := by
    intro z
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, hfabs_nat z]
  have hf2 : ∀ z : ℤ, f (f z) = z := by
    intro z
    by_cases hz : z = 0
    · subst z
      simp [f]
    have hz' : z.natAbs ≠ 0 := by
      simpa [Int.natAbs_eq_zero] using hz
    have hna : (f z).natAbs = z.natAbs := hfabs_nat z
    have hsq : ((-1 : ℤ) ^ ArithmeticFunction.cardFactors z.natAbs) *
        ((-1 : ℤ) ^ ArithmeticFunction.cardFactors z.natAbs) = 1 := by
      rw [← pow_add]
      have h2 : ArithmeticFunction.cardFactors z.natAbs +
          ArithmeticFunction.cardFactors z.natAbs =
          2 * ArithmeticFunction.cardFactors z.natAbs := by omega
      rw [h2, pow_mul]
      norm_num
    change (-1 : ℤ) ^ ArithmeticFunction.cardFactors ((f z).natAbs) * (f z) = z
    rw [hna]
    change ((-1 : ℤ) ^ ArithmeticFunction.cardFactors z.natAbs) *
        (((-1 : ℤ) ^ ArithmeticFunction.cardFactors z.natAbs) * z) = z
    rw [← mul_assoc, hsq, one_mul]
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have h := congrArg f hxy
      simpa [hf2] using h
    · intro y
      exact ⟨f y, hf2 y⟩
  let φ : ℤ ≃* ℤ := MulEquiv.ofBijective f hbij
  have hsymm : ∀ y : ℤ, φ.symm y = f y := by
    intro y
    apply φ.injective
    rw [φ.apply_symm_apply]
    change y = f (f y)
    exact (hf2 y).symm
  refine ⟨φ, ?_, ?_⟩
  · rw [hsymm]
    have hφ1 : φ 1 = 1 := by
      change f 1 = 1
      simp [f]
    rw [hφ1]
    norm_num [f]
  · intro a b
    rw [hsymm]
    calc
      |f (f a + f b)| = |f a + f b| := hfabs _
      _ ≤ |f a| + |f b| := abs_add_le _ _
      _ = |a| + |b| := by rw [hfabs a, hfabs b]
