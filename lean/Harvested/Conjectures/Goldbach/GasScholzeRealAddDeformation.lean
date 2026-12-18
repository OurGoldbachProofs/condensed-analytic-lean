import Mathlib

theorem Conjectures.Goldbach.GasScholzeRealAddDeformation :
    ∀ s : ℝ, 0 < s → ∃ φ : ℝ ≃* ℝ,
      (∀ x : ℝ, 0 ≤ x → φ x = x ^ (1 / s)) ∧
      (∀ x : ℝ, φ (-x) = -φ x) ∧
      (φ.symm (φ 1 + φ 1) = (2 : ℝ) ^ s) ∧
      (∀ a b : ℝ, 0 < a → 0 < b → 0 < φ.symm (φ a + φ b)) ∧
      ((∀ a b : ℝ, |φ.symm (φ a + φ b)| ≤ |a| + |b|) ↔ s ≤ 1) := by
  intro s hs
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hinv : s⁻¹ ≠ 0 := inv_ne_zero hs0
  have h1 : (1 / s) * s = 1 := by field_simp
  have h2 : s * (1 / s) = 1 := by field_simp
  let f : ℝ → ℝ := fun x => if 0 ≤ x then x ^ (1 / s) else -((-x) ^ (1 / s))
  let g : ℝ → ℝ := fun y => if 0 ≤ y then y ^ s else -((-y) ^ s)
  have hfs : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / s)) ^ s = x := by
    intro x hx
    rw [← Real.rpow_mul hx, h1, Real.rpow_one]
  have hgs : ∀ x : ℝ, 0 ≤ x → (x ^ s) ^ (1 / s) = x := by
    intro x hx
    rw [← Real.rpow_mul hx, h2, Real.rpow_one]
  have f_neg : ∀ x : ℝ, f (-x) = -f x := by
    intro x
    by_cases hx : 0 ≤ x
    · rcases eq_or_lt_of_le hx with h | h
      · subst h; simp [f, Real.zero_rpow hinv]
      · have hnx : ¬ (0 ≤ -x) := by linarith
        simp only [f, hx, hnx, if_true, if_false]
        rw [neg_neg]
    · have hnx : 0 ≤ -x := by linarith
      simp only [f, hx, hnx, if_true, if_false]
      simp
  have f_zero : f 0 = 0 := by
    simp [f, Real.zero_rpow hinv]
  have fg : ∀ y : ℝ, f (g y) = y := by
    intro y
    by_cases hy : 0 ≤ y
    · have hgy : g y = y ^ s := by simp [g, hy]
      rw [hgy]
      have hnn : 0 ≤ y ^ s := Real.rpow_nonneg hy s
      simp only [f, hnn, if_true]
      exact hgs y hy
    · have hylt : y < 0 := lt_of_not_ge hy
      have hgy : g y = -((-y) ^ s) := by simp [g, hy]
      rw [hgy]
      have hny : 0 ≤ -y := by linarith
      have hpos : 0 < (-y) ^ s := Real.rpow_pos_of_pos (by linarith) s
      have hnn : ¬ (0 ≤ -((-y) ^ s)) := by linarith
      simp only [f, hnn, if_false]
      rw [neg_neg]
      rw [hgs (-y) hny]
      ring
  have gf : ∀ x : ℝ, g (f x) = x := by
    intro x
    by_cases hx : 0 ≤ x
    · have hfx : f x = x ^ (1 / s) := by simp [f, hx]
      rw [hfx]
      have hnn : 0 ≤ x ^ (1 / s) := Real.rpow_nonneg hx _
      simp only [g, hnn, if_true]
      exact hfs x hx
    · have hfx : f x = -((-x) ^ (1 / s)) := by simp [f, hx]
      rw [hfx]
      have hnx : 0 ≤ -x := by linarith
      have hpos : 0 < (-x) ^ (1 / s) := Real.rpow_pos_of_pos (by linarith) (1 / s)
      have hnn : ¬ (0 ≤ -((-x) ^ (1 / s))) := by linarith
      simp only [g, hnn, if_false]
      rw [neg_neg]
      rw [hfs (-x) hnx]
      ring
  have fmul : ∀ x y : ℝ, f (x * y) = f x * f y := by
    intro x y
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · have hxy : 0 ≤ x * y := mul_nonneg hx hy
        simp only [f, hx, hy, hxy, if_true]
        exact Real.mul_rpow hx hy
      · have hyneg : y < 0 := lt_of_not_ge hy
        rcases eq_or_lt_of_le hx with hx0 | hxpos
        · subst hx0; simp [f, Real.zero_rpow hinv]
        · have hxy : ¬ (0 ≤ x * y) := not_le.mpr (mul_neg_of_pos_of_neg hxpos hyneg)
          simp only [f, hx, hy, hxy, if_true, if_false]
          have hneg : -(x * y) = x * (-y) := by ring
          rw [hneg, Real.mul_rpow hx (by linarith : 0 ≤ -y)]
          ring
    · have hxneg : x < 0 := lt_of_not_ge hx
      by_cases hy : 0 ≤ y
      · rcases eq_or_lt_of_le hy with hy0 | hypos
        · subst hy0; simp [f, Real.zero_rpow hinv]
        · have hxy : ¬ (0 ≤ x * y) := not_le.mpr (mul_neg_of_neg_of_pos hxneg hypos)
          simp only [f, hx, hy, hxy, if_true, if_false]
          have hneg : -(x * y) = (-x) * y := by ring
          rw [hneg, Real.mul_rpow (by linarith : 0 ≤ -x) hy]
          ring
      · have hyneg : y < 0 := lt_of_not_ge hy
        have hxy : 0 ≤ x * y := le_of_lt (mul_pos_of_neg_of_neg hxneg hyneg)
        simp only [f, hx, hy, hxy, if_true, if_false]
        have heq : x * y = (-x) * (-y) := by ring
        rw [heq, Real.mul_rpow (by linarith : 0 ≤ -x) (by linarith : 0 ≤ -y)]
        ring
  let φ : ℝ ≃* ℝ :=
    { toFun := f
      invFun := g
      left_inv := gf
      right_inv := fg
      map_mul' := fmul }
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    show f x = x ^ (1 / s)
    simp [f, hx]
  · intro x
    show f (-x) = -f x
    exact f_neg x
  · show g (f 1 + f 1) = (2 : ℝ) ^ s
    have hf1 : f 1 = 1 := by simp [f]
    rw [hf1]
    norm_num [g]
  · intro a b ha hb
    show 0 < g (f a + f b)
    have hfa : f a = a ^ (1 / s) := by simp [f, le_of_lt ha]
    have hfb : f b = b ^ (1 / s) := by simp [f, le_of_lt hb]
    rw [hfa, hfb]
    have hpa : 0 < a ^ (1 / s) := Real.rpow_pos_of_pos ha _
    have hpb : 0 < b ^ (1 / s) := Real.rpow_pos_of_pos hb _
    have hsum : 0 < a ^ (1 / s) + b ^ (1 / s) := by linarith
    simp only [g, le_of_lt hsum, if_true]
    exact Real.rpow_pos_of_pos hsum s
  · constructor
    · intro H
      have h := H 1 1
      change |g (f 1 + f 1)| ≤ |1| + |1| at h
      have hf1 : f 1 = 1 := by simp [f]
      rw [hf1] at h
      have h2 : g (1 + 1) = (2 : ℝ) ^ s := by norm_num [g]
      rw [h2] at h
      have hpos : (0 : ℝ) < 2 ^ s := Real.rpow_pos_of_pos (by norm_num) s
      have h' : (2 : ℝ) ^ s ≤ 2 := by
        rw [abs_of_pos hpos] at h
        norm_num at h
        exact h
      have h'' : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
        exact h'
      exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h''
    · intro hs1 a b
      have hgabs : ∀ y : ℝ, |g y| = |y| ^ s := by
        intro y
        by_cases hy : 0 ≤ y
        · have hgy : g y = y ^ s := by simp [g, hy]
          rw [hgy, abs_of_nonneg (Real.rpow_nonneg hy s), abs_of_nonneg hy]
        · have hylt : y < 0 := lt_of_not_ge hy
          have hgy : g y = -((-y) ^ s) := by simp [g, hy]
          have hpos : 0 < (-y) ^ s := Real.rpow_pos_of_pos (by linarith) s
          rw [hgy, abs_of_neg (by linarith : -((-y) ^ s) < 0), abs_of_neg hylt]
          ring
      have hfabs : ∀ x : ℝ, |f x| = |x| ^ (1 / s) := by
        intro x
        by_cases hx : 0 ≤ x
        · have hfx : f x = x ^ (1 / s) := by simp [f, hx]
          rw [hfx, abs_of_nonneg (Real.rpow_nonneg hx _), abs_of_nonneg hx]
        · have hxlt : x < 0 := lt_of_not_ge hx
          have hfx : f x = -((-x) ^ (1 / s)) := by simp [f, hx]
          have hpos : 0 < (-x) ^ (1 / s) := Real.rpow_pos_of_pos (by linarith) _
          rw [hfx, abs_of_neg (by linarith : -((-x) ^ (1 / s)) < 0), abs_of_neg hxlt]
          ring
      have habs : |f a + f b| ≤ |f a| + |f b| := by
        rw [abs_le]
        constructor <;> linarith [le_abs_self (f a), neg_abs_le (f a), le_abs_self (f b), neg_abs_le (f b)]
      calc |g (f a + f b)| = |f a + f b| ^ s := hgabs _
        _ ≤ (|f a| + |f b|) ^ s := Real.rpow_le_rpow (abs_nonneg _) habs hs.le
        _ = (|a| ^ (1 / s) + |b| ^ (1 / s)) ^ s := by rw [hfabs a, hfabs b]
        _ ≤ (|a| ^ (1 / s)) ^ s + (|b| ^ (1 / s)) ^ s :=
            Real.rpow_add_le_add_rpow (Real.rpow_nonneg (abs_nonneg a) _)
              (Real.rpow_nonneg (abs_nonneg b) _) hs.le hs1
        _ = |a| + |b| := by rw [hfs |a| (abs_nonneg a), hfs |b| (abs_nonneg b)]
