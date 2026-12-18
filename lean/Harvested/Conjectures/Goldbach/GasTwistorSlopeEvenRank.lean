import Mathlib

open scoped Quaternion

noncomputable section

theorem Conjectures.Goldbach.GasTwistorSlopeEvenRank :
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] (σ : V →ₛₗ[starRingEnd ℂ] V), (∀ v : V, σ (σ v) = v) → ∃ W : Submodule ℝ V, (∀ v : V, v ∈ W ↔ σ v = v) ∧ Module.finrank ℝ W = Module.finrank ℂ V) ∧ (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] (σ : V →ₛₗ[starRingEnd ℂ] V), (∀ v : V, σ (σ v) = -v) → Even (Module.finrank ℂ V)) := by
  constructor
  · intro V _ _ _ _ _ σ hσ
    haveI : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
    let σR : V →ₗ[ℝ] V :=
      { toFun := fun v => σ v
        map_add' := fun x y => map_add σ x y
        map_smul' := by
          intro r v
          change σ (r • v) = r • σ v
          rw [← IsScalarTower.algebraMap_smul ℂ r v]
          rw [σ.map_smulₛₗ]
          have hr : (starRingEnd ℂ) (algebraMap ℝ ℂ r) = algebraMap ℝ ℂ r := by
            simp
          rw [hr]
          exact IsScalarTower.algebraMap_smul ℂ r (σ v) }
    let p : V →ₗ[ℝ] V := ((1 / 2 : ℝ) • (σR + LinearMap.id))
    have hp_fixed : ∀ v : V, σ (p v) = p v := by
      intro v
      change σR (p v) = p v
      simp only [p, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
      rw [map_smul, map_add]
      have h2 : σR (σR v) = v := hσ v
      rw [h2]
      simp [add_comm]
    let q : V →ₗ[ℝ] V := σR - LinearMap.id
    let W : Submodule ℝ V := LinearMap.ker q
    have hrange : LinearMap.range p = W := by
      apply le_antisymm
      · rintro v ⟨w, rfl⟩
        rw [LinearMap.mem_ker]
        change σ (p w) - p w = 0
        rw [hp_fixed w, sub_self]
      · intro v hv
        refine ⟨v, ?_⟩
        rw [LinearMap.mem_ker] at hv
        have hv' : σ v = v := by
          change σ v - v = 0 at hv
          exact sub_eq_zero.mp hv
        change ((1 / 2 : ℝ) • (σ v + v)) = v
        rw [hv']
        module
    have hI_sigma : ∀ v : V, σ (Complex.I • v) = - (Complex.I • σ v) := by
      intro v
      rw [σ.map_smulₛₗ]
      simp [Complex.conj_I]
    have hker_anti : ∀ z : V, p z = 0 → σ z = -z := by
      intro z hz
      have hz' : σR z + z = 0 := by
        have := congrArg (fun w => (2 : ℝ) • w) hz
        simp only [p, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
          smul_eq_mul, smul_zero] at this
        -- 2 * (1/2 • (σ z + z)) = σ z + z
        rw [smul_smul] at this
        norm_num at this
        exact this
      exact eq_neg_of_add_eq_zero_left hz'
    let e : W ≃ₗ[ℝ] LinearMap.ker p :=
      { toFun := fun w =>
          ⟨Complex.I • (w : V), by
            change p (Complex.I • (w : V)) = 0
            simp only [p, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
            have hw : σ (w : V) = (w : V) := by
              have hw0 : q (w : V) = 0 := w.2
              simpa [q, σR] using sub_eq_zero.mp hw0
            have : σR (Complex.I • (w : V)) + Complex.I • (w : V) = 0 := by
              change σ (Complex.I • (w : V)) + Complex.I • (w : V) = 0
              rw [hI_sigma, hw]
              simp
            rw [this, smul_zero]⟩
        invFun := fun z =>
          ⟨(-Complex.I) • (z : V), by
            change q ((-Complex.I) • (z : V)) = 0
            have hz : σ (z : V) = -(z : V) := hker_anti z z.2
            have hw : σ ((-Complex.I) • (z : V)) = (-Complex.I) • (z : V) := by
              have hneg : (-Complex.I) • (z : V) = -(Complex.I • (z : V)) := by
                rw [neg_smul]
              rw [hneg, map_neg, hI_sigma, hz]
              simp
            change σ ((-Complex.I) • (z : V)) - (-Complex.I) • (z : V) = 0
            exact sub_eq_zero.mpr hw⟩
        map_add' := by
          intro x y
          apply Subtype.ext
          simp [smul_add]
        map_smul' := by
          intro r x
          apply Subtype.ext
          change Complex.I • (r • (x : V)) = r • (Complex.I • (x : V))
          rw [← IsScalarTower.algebraMap_smul ℂ r (x : V)]
          rw [← IsScalarTower.algebraMap_smul ℂ r (Complex.I • (x : V))]
          rw [smul_smul, smul_smul]
          congr 1
          exact mul_comm _ _
        left_inv := by
          intro x
          apply Subtype.ext
          change (-Complex.I) • (Complex.I • (x : V)) = (x : V)
          rw [smul_smul]
          have : (-Complex.I) * Complex.I = (1 : ℂ) := by
            rw [neg_mul, Complex.I_mul_I]
            norm_num
          rw [this]
          exact one_smul ℂ (x : V)
        right_inv := by
          intro z
          apply Subtype.ext
          change Complex.I • ((-Complex.I) • (z : V)) = (z : V)
          rw [smul_smul]
          have : Complex.I * (-Complex.I) = (1 : ℂ) := by
            rw [mul_neg, Complex.I_mul_I]
            norm_num
          rw [this]
          exact one_smul ℂ (z : V) }
    refine ⟨W, ?_, ?_⟩
    · intro v
      change q v = 0 ↔ σ v = v
      simp [q, σR, sub_eq_zero]
    · have hrn := LinearMap.finrank_range_add_finrank_ker p
      rw [hrange] at hrn
      have hker_eq : Module.finrank ℝ W = Module.finrank ℝ (LinearMap.ker p) := e.finrank_eq
      have hcomp : Module.finrank ℝ V = 2 * Module.finrank ℂ V := by
        rw [← Algebra.IsAlgebraic.finrank_mul_finrank (R := ℝ) (S := ℂ) (M := V)]
        rw [Complex.finrank_real_complex]
      rw [← hker_eq] at hrn
      rw [hcomp] at hrn
      omega
  · intro V _ _ _ _ _ σ hσ
    haveI : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
    let J : Module.End ℝ V :=
      { toFun := fun v => σ v
        map_add' := fun x y => map_add σ x y
        map_smul' := by
          intro r v
          change σ (r • v) = r • σ v
          rw [← IsScalarTower.algebraMap_smul ℂ r v]
          rw [σ.map_smulₛₗ]
          have hr : (starRingEnd ℂ) (algebraMap ℝ ℂ r) = algebraMap ℝ ℂ r := by
            simp
          rw [hr]
          exact IsScalarTower.algebraMap_smul ℂ r (σ v) }
    let I : Module.End ℝ V :=
      { toFun := fun v => Complex.I • v
        map_add' := by intro x y; exact smul_add _ _ _
        map_smul' := by
          intro r v
          change Complex.I • (r • v) = r • (Complex.I • v)
          rw [← IsScalarTower.algebraMap_smul ℂ r v]
          rw [← IsScalarTower.algebraMap_smul ℂ r (Complex.I • v)]
          rw [smul_smul, smul_smul]
          congr 1
          exact mul_comm _ _ }
    have hI2 : I * I = (-1 : ℝ) • (1 : Module.End ℝ V) := by
      ext v
      change Complex.I • (Complex.I • v) = (-1 : ℝ) • v
      rw [smul_smul]
      have : Complex.I * Complex.I = (-1 : ℂ) := Complex.I_mul_I
      rw [this]
      change ((-1 : ℂ) • v) = (-1 : ℝ) • v
      norm_num
    have hJ2 : J * J = (-1 : ℝ) • (1 : Module.End ℝ V) := by
      ext v
      change σ (σ v) = (-1 : ℝ) • v
      rw [hσ v]
      norm_num
    have hJI : J * I = - (I * J) := by
      ext v
      change σ (Complex.I • v) = -(Complex.I • σ v)
      rw [σ.map_smulₛₗ]
      simp [Complex.conj_I]
    let qb : QuaternionAlgebra.Basis (Module.End ℝ V) (-1 : ℝ) (0 : ℝ) (-1 : ℝ) :=
      { i := I
        j := J
        k := I * J
        i_mul_i := by simpa using hI2
        j_mul_j := by simpa using hJ2
        i_mul_j := rfl
        j_mul_i := by simpa using hJI }
    let φ : Quaternion ℝ →ₐ[ℝ] Module.End ℝ V := qb.liftHom
    letI : Module (Quaternion ℝ) V := Module.compHom V φ.toRingHom
    haveI : IsScalarTower ℝ (Quaternion ℝ) V :=
      { smul_assoc := by
          intro r q v
          change φ (r • q) v = r • φ q v
          rw [Algebra.smul_def, map_mul]
          change (φ (algebraMap ℝ (Quaternion ℝ) r) * φ q) v = r • φ q v
          rw [φ.commutes r, Module.End.mul_apply]
          change (algebraMap ℝ (Module.End ℝ V) r) (φ q v) = r • (φ q v)
          rw [Algebra.algebraMap_eq_smul_one]
          simp }
    have hfin := Module.finrank_mul_finrank ℝ (Quaternion ℝ) V
    have hH : Module.finrank ℝ (Quaternion ℝ) = 4 := Quaternion.finrank_eq_four
    have hV : Module.finrank ℝ V = 2 * Module.finrank ℂ V := by
      rw [← Algebra.IsAlgebraic.finrank_mul_finrank (R := ℝ) (S := ℂ) (M := V)]
      rw [Complex.finrank_real_complex]
    rw [hH, hV] at hfin
    have hEq : Module.finrank ℂ V = 2 * Module.finrank (Quaternion ℝ) V := by omega
    rw [hEq]
    exact even_two_mul _
