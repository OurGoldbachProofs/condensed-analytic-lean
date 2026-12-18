import Mathlib

open Matrix

theorem Conjectures.Goldbach.GasTwistorEndomorphismQuaternion : (by
    classical
    let J : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]
    exact ∃ φ : Quaternion ℝ →+* Matrix (Fin 2) (Fin 2) ℂ,
      Function.Injective φ ∧
      (∀ q : Quaternion ℝ, φ q * J = J * (φ q).map (starRingEnd ℂ)) ∧
      (∀ M : Matrix (Fin 2) (Fin 2) ℂ, M * J = J * M.map (starRingEnd ℂ) →
        ∃ q : Quaternion ℝ, φ q = M)) := by
  classical
  change ∃ φ : Quaternion ℝ →+* Matrix (Fin 2) (Fin 2) ℂ,
      Function.Injective φ ∧
      (∀ q : Quaternion ℝ, φ q * !![0, -1; 1, 0] =
        !![0, -1; 1, 0] * (φ q).map (starRingEnd ℂ)) ∧
      (∀ M : Matrix (Fin 2) (Fin 2) ℂ,
        M * !![0, -1; 1, 0] = !![0, -1; 1, 0] * M.map (starRingEnd ℂ) →
        ∃ q : Quaternion ℝ, φ q = M)
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  let C : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]
  let b : QuaternionAlgebra.Basis (R := ℝ) (Matrix (Fin 2) (Fin 2) ℂ) (-1) 0 (-1) :=
  { i := A
    j := B
    k := C
    i_mul_i := by
      ext x y
      fin_cases x <;> fin_cases y <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
          Matrix.one_apply, Complex.I_mul_I] <;> ring
    j_mul_j := by
      ext x y
      fin_cases x <;> fin_cases y <;>
        simp [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
          Matrix.one_apply, Complex.I_mul_I] <;> ring
    i_mul_j := by
      ext x y
      fin_cases x <;> fin_cases y <;>
        simp [A, B, C, Matrix.mul_apply, Fin.sum_univ_two]
    j_mul_i := by
      ext x y
      fin_cases x <;> fin_cases y <;>
        simp [A, B, C, Matrix.mul_apply, Fin.sum_univ_two] <;> ring }
  let φ : Quaternion ℝ →+* Matrix (Fin 2) (Fin 2) ℂ :=
    (b.liftHom : Quaternion ℝ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ).toRingHom
  have hφ : ∀ q : Quaternion ℝ,
      φ q = q.re • (1 : Matrix (Fin 2) (Fin 2) ℂ) + q.imI • A + q.imJ • B + q.imK • C := by
    intro q
    simp [φ, QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift,
      Algebra.algebraMap_eq_smul_one, b, A, B, C]
  have e00 : ∀ q : Quaternion ℝ, (φ q) 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I := by
    intro q
    rw [hφ q]
    simp [A, B, C, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_two]
    try ring
  have e01 : ∀ q : Quaternion ℝ, (φ q) 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I := by
    intro q
    rw [hφ q]
    simp [A, B, C, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_two]
    try ring
  have e10 : ∀ q : Quaternion ℝ, (φ q) 1 0 = -(q.imJ : ℂ) + (q.imK : ℂ) * Complex.I := by
    intro q
    rw [hφ q]
    simp [A, B, C, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_two]
    try ring
  have e11 : ∀ q : Quaternion ℝ, (φ q) 1 1 = (q.re : ℂ) - (q.imI : ℂ) * Complex.I := by
    intro q
    rw [hφ q]
    simp [A, B, C, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_two]
    try ring
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro x y hxy
    have h1 : x.re = y.re := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hxy
      simp [e00] at this
      have hre := congrArg Complex.re this
      simpa [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im] using hre
    have h2 : x.imI = y.imI := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hxy
      simp [e00] at this
      have him := congrArg Complex.im this
      simpa [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im] using him
    have h3 : x.imJ = y.imJ := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hxy
      simp [e01] at this
      have hre := congrArg Complex.re this
      simpa [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im] using hre
    have h4 : x.imK = y.imK := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hxy
      simp [e01] at this
      have him := congrArg Complex.im this
      simpa [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im] using him
    cases x; cases y
    simp_all
  · intro q
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e00, e01, e10, e11, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply] <;>
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> ring
  · intro M hM
    have h00 : (M 0 1 : ℂ) = -star (M 1 0) := by
      have := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 0) hM
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply] using this
    have h01 : (M 0 0 : ℂ) = star (M 1 1) := by
      have := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 1) hM
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply] using this
    have h10 : (M 1 1 : ℂ) = star (M 0 0) := by
      have := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 1 0) hM
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply] using this
    have h11 : (M 1 0 : ℂ) = -star (M 0 1) := by
      have htmp : -(M 1 0) = star (M 0 1) := by
        have := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 1 1) hM
        simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply] using this
      exact neg_eq_iff_eq_neg.mp htmp
    let q : Quaternion ℝ := ⟨(M 0 0).re, (M 0 0).im, (M 0 1).re, (M 0 1).im⟩
    refine ⟨q, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · change (φ q) 0 0 = M 0 0
      simp [q, e00]
    · change (φ q) 0 1 = M 0 1
      simp [q, e01]
    · change (φ q) 1 0 = M 1 0
      rw [e10, h11]
      apply Complex.ext <;>
        simp [q, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
    · change (φ q) 1 1 = M 1 1
      rw [e11, h10]
      apply Complex.ext <;>
        simp [q, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
