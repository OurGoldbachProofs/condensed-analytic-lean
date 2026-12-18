import Mathlib

namespace Conjectures.Goldbach.GasMatrixDetExpTrace_aux

open Finset NormedSpace

lemma det_deriv_at_one {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ℂ → Matrix ι ι ℂ) (B : Matrix ι ι ℂ) (h0 : M 0 = 1)
    (h : ∀ i j, HasDerivAt (fun t => M t i j) (B i j) 0) :
    HasDerivAt (fun t => (M t).det) B.trace 0 := by
  classical
  let D := fun σ : Equiv.Perm ι => if σ = 1 then B.trace else 0
  have hs : ∑ σ, D σ = B.trace := by simp [D]
  simp_rw [Matrix.det_apply']
  rw [← hs]
  refine HasDerivAt.fun_sum (A' := D) ?_
  intro σ _
  have hp := HasDerivAt.fun_finsetProd (u := univ)
    (f := fun i t => M t (σ i) i) (f' := fun i => B (σ i) i) (fun i _ => h (σ i) i)
  by_cases hσ : σ = 1
  · subst σ
    simpa [D, h0, Matrix.trace] using hp
  have hz (i : ι) : ∏ j ∈ univ.erase i, M 0 (σ j) j = 0 := by
    have hex : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_contra! hf
      apply hσ
      apply Equiv.Perm.card_support_le_one.mp
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have he (k : ι) (hk : k ∈ σ.support) : k = i :=
        by_contra fun hki => Equiv.Perm.mem_support.mp hk (hf k hki)
      exact (he a ha).trans (he b hb).symm
    obtain ⟨j, hj, hmove⟩ := hex
    exact prod_eq_zero (mem_erase.mpr ⟨hj, mem_univ j⟩) (by rw [h0, Matrix.one_apply_ne hmove])
  simpa [hz, D, hσ] using hp.const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)

lemma solve (f : ℂ → ℂ) (c : ℂ) (h0 : f 0 = 1)
    (hadd : ∀ z w, f (z + w) = f z * f w) (hd : HasDerivAt f c 0) :
    f 1 = Complex.exp c := by
  have hf (z : ℂ) : HasDerivAt f (f z * c) z := by
    have hh : HasDerivAt f c (z - z) := by simpa using hd
    have heq : (fun t => f z * f (t - z)) = f := by
      funext t
      rw [← hadd, add_sub_cancel]
    have hmul := (hh.comp_sub_const z z).const_mul (f z)
    rw [heq] at hmul
    exact hmul
  have hg (z : ℂ) : HasDerivAt (fun t => f t / Complex.exp (t * c)) 0 z := by
    convert (hf z).fun_div ((hasDerivAt_id' z).mul_const c).cexp (Complex.exp_ne_zero _) using 1
    ring
  have he := is_const_of_deriv_eq_zero (fun z => (hg z).differentiableAt)
    (fun z => (hg z).deriv) 1 0
  simpa [h0, div_eq_iff (Complex.exp_ne_zero _)] using he

lemma exp_sum {E : Type} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]
    (A : E) (z w : ℂ) :
    exp ((z + w) • A) = exp (z • A) * exp (w • A) := by
  let +nondep : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℂ E
  rw [add_smul, exp_add_of_commute (((Commute.refl A).smul_left z).smul_right w)]

lemma initial {n : ℕ} (A : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :
    HasDerivAt (fun t : ℂ => LinearMap.det (exp (t • A)).toLinearMap)
      (LinearMap.trace ℂ (Fin n → ℂ) A.toLinearMap) 0 := by
  let M := fun t : ℂ => LinearMap.toMatrix' (exp (t • A)).toLinearMap
  let B := LinearMap.toMatrix' A.toLinearMap
  have h0 : M 0 = 1 := by simp [M, zero_smul ℂ A, exp_zero]
  have hd : HasDerivAt (fun t : ℂ => exp (t • A)) A 0 := by
    simpa [zero_smul ℂ A, exp_zero] using hasDerivAt_exp_smul_const A (0 : ℂ)
  have h (i j : Fin n) : HasDerivAt (fun t => M t i j) (B i j) 0 := by
    have he := hd.clm_apply (hasDerivAt_const (0 : ℂ) (Pi.single j (1 : ℂ)))
    simp only [map_zero, add_zero] at he
    simpa only [M, B, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe] using
      hasDerivAt_pi.mp he i
  have ht : B.trace = LinearMap.trace ℂ (Fin n → ℂ) A.toLinearMap := by
    rw [← Matrix.trace_toLin'_eq]
    simp [B]
  simpa only [M, LinearMap.det_toMatrix', ht] using det_deriv_at_one M B h0 h

end Conjectures.Goldbach.GasMatrixDetExpTrace_aux

open Conjectures.Goldbach.GasMatrixDetExpTrace_aux NormedSpace

theorem Conjectures.Goldbach.GasMatrixDetExpTrace : (∀ (n : ℕ) (A : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)), LinearMap.det (NormedSpace.exp A).toLinearMap = Complex.exp (LinearMap.trace ℂ (Fin n → ℂ) A.toLinearMap)) := by
  intro n A
  let f := fun t : ℂ => LinearMap.det (exp (t • A)).toLinearMap
  have h0 : f 0 = 1 := by simp [f, zero_smul ℂ A, exp_zero]
  have hadd (z w : ℂ) : f (z + w) = f z * f w := by
    dsimp only [f]
    rw [exp_sum A z w,
      ContinuousLinearMap.toLinearMap_mul, map_mul]
  simpa only [f, one_smul] using solve f _ h0 hadd (initial A)
