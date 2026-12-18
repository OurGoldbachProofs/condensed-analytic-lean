import Mathlib

theorem Conjectures.Goldbach.GasTwistorAntipodalNoFixed : (let σ : ℂ × ℂ → ℂ × ℂ := fun p => (-(starRingEnd ℂ p.2), starRingEnd ℂ p.1); (∀ p : ℂ × ℂ, σ (σ p) = (-p.1, -p.2)) ∧ (∀ (c : ℂ) (p : ℂ × ℂ), σ (c * p.1, c * p.2) = (starRingEnd ℂ c * (σ p).1, starRingEnd ℂ c * (σ p).2)) ∧ (∀ p : ℂ × ℂ, p ≠ (0, 0) → ¬ ∃ l : ℂ, σ p = (l * p.1, l * p.2))) := by
  intro σ
  have sq : ∀ p, σ (σ p) = (-p.1, -p.2) := by intro p; simp [σ]
  have sm : ∀ (c : ℂ) (p : ℂ × ℂ), σ (c * p.1, c * p.2) = (starRingEnd ℂ c * (σ p).1, starRingEnd ℂ c * (σ p).2) := by
    intro c p
    simp [σ]
  refine ⟨sq, sm, ?_⟩
  rintro p hp ⟨l, hl⟩
  have e := sq p
  rw [hl, sm, hl] at e
  have k : starRingEnd ℂ l * l + 1 ≠ 0 := by
    intro h
    have r := congrArg Complex.re h
    simp [Complex.mul_re] at r
    nlinarith [sq_nonneg l.re, sq_nonneg l.im]
  apply hp
  apply Prod.ext
  · apply (mul_eq_zero.mp (show (starRingEnd ℂ l * l + 1) * p.1 = 0 from by
      rw [add_mul, one_mul, mul_assoc, show starRingEnd ℂ l * (l * p.1) = -p.1 from congrArg Prod.fst e, neg_add_cancel])).resolve_left k
  · apply (mul_eq_zero.mp (show (starRingEnd ℂ l * l + 1) * p.2 = 0 from by
      rw [add_mul, one_mul, mul_assoc, show starRingEnd ℂ l * (l * p.2) = -p.2 from congrArg Prod.snd e, neg_add_cancel])).resolve_left k
