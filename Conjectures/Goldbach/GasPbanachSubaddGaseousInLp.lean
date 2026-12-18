import Mathlib

theorem Conjectures.Goldbach.GasPbanachSubaddGaseousInLp : (∀ p : ℝ, 0 < p → p < 1 → (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ p ≤ x ^ p + y ^ p) ∧ (∀ (l C : ℝ) (a : ℕ → ℝ), 0 < l → l < 1 → 0 ≤ C → (∀ n : ℕ, |a n| ≤ C * l ^ n) → Summable (fun n : ℕ => |a n| ^ p))) := by
  intro p hp hp1
  constructor
  · intro x y hx hy
    exact Real.rpow_add_le_add_rpow hx hy hp.le hp1.le
  · intro l C a hl hl1 hC ha
    have hlp : 0 ≤ l ^ p := Real.rpow_nonneg hl.le p
    have hlp1 : l ^ p < 1 := (Real.rpow_lt_one_iff_of_pos hl).mpr (Or.inr ⟨hl1, hp⟩)
    refine Summable.of_nonneg_of_le (f := fun n : ℕ => C ^ p * (l ^ p) ^ n) (g := fun n : ℕ => |a n| ^ p) ?_ ?_ ?_
    · intro n
      exact Real.rpow_nonneg (abs_nonneg _) p
    · intro n
      have h1 : |a n| ^ p ≤ (C * l ^ n) ^ p := Real.rpow_le_rpow (abs_nonneg _) (ha n) hp.le
      rw [Real.mul_rpow hC (pow_nonneg hl.le n)] at h1
      have h2 : (l ^ n) ^ p = (l ^ p) ^ n := by
        rw [← Real.rpow_natCast l n, ← Real.rpow_mul hl.le, ← Real.rpow_natCast (l ^ p) n, ← Real.rpow_mul hl.le]
        congr 1
        ring
      rw [h2] at h1
      exact h1
    · exact (summable_geometric_of_lt_one hlp hlp1).mul_left (C ^ p)

