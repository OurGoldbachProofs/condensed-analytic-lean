import Mathlib

theorem Conjectures.Goldbach.GasDeningerRatRigidity : (∀ (φ : ℚ →+* ℚ) (t : ℝ), 0 < t → (∀ x : ℚ, (|φ x| : ℝ) = (|x| : ℝ) ^ t) → φ = RingHom.id ℚ ∧ t = 1) := by
  intro φ t _ht h
  -- `ℚ` is a prime field, so every ring endomorphism of `ℚ` is the identity.
  have hφ : φ = RingHom.id ℚ := RingHom.ext_rat φ (RingHom.id ℚ)
  refine ⟨hφ, ?_⟩
  -- Evaluate the rigidity hypothesis at `2`: this forces `2 = 2 ^ t`, hence `t = 1`.
  have h2 : (2 : ℝ) = (2 : ℝ) ^ t := by
    have := h 2
    rw [hφ] at this
    simpa using this
  have hlog := congrArg Real.log h2
  rw [Real.log_rpow (by norm_num)] at hlog
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith
