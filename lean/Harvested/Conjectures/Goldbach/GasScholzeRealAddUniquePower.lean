import Mathlib

theorem Conjectures.Goldbach.GasScholzeRealAddUniquePower :
    ∀ (φ : ℝ ≃* ℝ), Continuous φ →
      (∀ x : ℝ, 0 < x → 0 < φ x) →
      ∃ α : ℝ, 0 < α ∧ (∀ x : ℝ, 0 ≤ x → φ x = x ^ α) ∧
        (∀ x : ℝ, φ (-x) = -φ x) := by
  intro φ hcont hpos
  have hφ0 : φ 0 = 0 := by
    have h : φ 0 * φ 0 = φ 0 := by rw [← map_mul, zero_mul]
    have hfac : φ 0 * (φ 0 - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact h0
    · have h01 : φ 0 = φ 1 := by rw [map_one]; linarith
      exact absurd (φ.injective h01) (by norm_num)
  have hφ1 : φ 1 = 1 := map_one φ
  have hφneg1 : φ (-1) = -1 := by
    have hsq : (φ (-1)) ^ 2 = 1 := by
      rw [sq, ← map_mul]
      norm_num
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exfalso
      have h01 : φ (-1) = φ 1 := by rw [map_one, h1]
      have := φ.injective h01
      norm_num at this
    · exact hm1
  -- define additive map g(t) = log(phi(exp t))
  let g : ℝ →+ ℝ :=
    { toFun := fun t => Real.log (φ (Real.exp t))
      map_zero' := by
        simp [hφ1]
      map_add' := by
        intro s t
        rw [Real.exp_add, map_mul]
        exact Real.log_mul (ne_of_gt (hpos _ (Real.exp_pos s)))
          (ne_of_gt (hpos _ (Real.exp_pos t))) }
  have hgcont : Continuous (fun t : ℝ => Real.log (φ (Real.exp t))) := by
    apply Continuous.log
    · exact hcont.comp Real.continuous_exp
    · intro t
      exact ne_of_gt (hpos _ (Real.exp_pos t))
  let L : ℝ →L[ℝ] ℝ := g.toRealLinearMap hgcont
  have hLcoef : ∀ t : ℝ, g t = t * L 1 := by
    intro t
    have h1 : g t = L t := congrFun (AddMonoidHom.coe_toRealLinearMap g hgcont) t
    calc g t = L t := h1
      _ = t • L 1 := by
        have hs := L.map_smul t (1 : ℝ)
        simpa using hs
      _ = t * L 1 := by rw [smul_eq_mul]
  -- strict monotonicity of phi
  have hmono_or : StrictMono (φ : ℝ → ℝ) ∨ StrictAnti (φ : ℝ → ℝ) :=
    Continuous.strictMono_of_inj hcont φ.injective
  have hmono : StrictMono (φ : ℝ → ℝ) := by
    rcases hmono_or with hm | ha
    · exact hm
    · exfalso
      have := ha (show (0 : ℝ) < 1 by norm_num)
      rw [hφ0, hφ1] at this
      norm_num at this
  have hαpos : 0 < L 1 := by
    have hαeq : L 1 = Real.log (φ (Real.exp 1)) := by
      have := hLcoef 1
      simp only [one_mul] at this
      rw [← this]
      rfl
    rw [hαeq]
    apply Real.log_pos
    have h1e : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have := hmono h1e
    rwa [hφ1] at this
  -- positivity formula on positives
  have hpow : ∀ x : ℝ, 0 ≤ x → φ x = x ^ (L 1) := by
    intro x hx
    rcases eq_or_lt_of_le hx with hx0 | hxpos
    · subst x
      rw [hφ0]
      exact (Real.zero_rpow (ne_of_gt hαpos)).symm
    · have hxeq : Real.exp (Real.log x) = x := Real.exp_log hxpos
      have hlogφx : Real.log (φ x) = Real.log x * L 1 := by
        have := hLcoef (Real.log x)
        simpa [g, hxeq] using this
      have hφpos : 0 < φ x := hpos x hxpos
      have hxpowpos : 0 < x ^ (L 1) := Real.rpow_pos_of_pos hxpos _
      rw [← Real.exp_log hφpos, ← Real.exp_log hxpowpos]
      congr 1
      rw [hlogφx, Real.log_rpow hxpos]
      ring
  have hsign_pos : ∀ y : ℝ, 0 < y → φ (-y) = -φ y := by
    intro y hy
    calc φ (-y) = φ ((-1) * y) := by rw [neg_one_mul]
      _ = φ (-1) * φ y := map_mul φ (-1) y
      _ = -φ y := by rw [hφneg1]; ring
  refine ⟨L 1, hαpos, hpow, ?_⟩
  intro x
  rcases lt_trichotomy x 0 with hxneg | hx0 | hxpos
  · have h := hsign_pos (-x) (by linarith)
    simp only [neg_neg] at h
    linarith
  · subst x
    simp [hφ0]
  · exact hsign_pos x hxpos
