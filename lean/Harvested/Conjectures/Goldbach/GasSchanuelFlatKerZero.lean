import Mathlib

open scoped TensorProduct

theorem Conjectures.Goldbach.GasSchanuelFlatKerZero : (∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B], Function.Surjective (algebraMap A B) → RingHom.ker (algebraMap A B) ≤ Ideal.jacobson (⊥ : Ideal A) → ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.FinitePresentation A M] [Module.Flat A M] (r : ℕ) (u : (Fin r → A) →ₗ[A] M), Function.Surjective u → Function.Injective (LinearMap.lTensor B u) → Function.Bijective u) := by
  intro A B _ _ _ hsurj hJac M _ _ _ _ r u hu hinj
  letI : Module.Projective A M := Module.Flat.projective_of_finitePresentation
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective u (LinearMap.range_eq_top.mpr hu)
  have hg_apply : ∀ z, u (g z) = z := fun z => congrArg (fun l => l z) hg
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have : u (g x) = u (g y) := by rw [hxy]
    simpa [hg_apply] using this
  let Ksub : Submodule A (Fin r → A) := LinearMap.range g
  let C := (Fin r → A) ⧸ Ksub
  haveI : Module.Finite A C := Module.Finite.quotient A Ksub
  let I : Ideal A := RingHom.ker (algebraMap A B)
  have hIle : I ≤ Ring.jacobson A := by
    rw [← Ideal.jacobson_bot]
    exact hJac
  have hcomp : (LinearMap.lTensor B u) ∘ₗ (LinearMap.lTensor B g) = LinearMap.id := by
    rw [← LinearMap.lTensor_comp, hg, LinearMap.lTensor_id]
  have hf_surj : Function.Surjective (LinearMap.lTensor B u) := by
    intro y
    exact ⟨LinearMap.lTensor B g y, by
      have h := congrArg (fun l => l y) hcomp
      simpa using h⟩
  have hgB_surj : Function.Surjective (LinearMap.lTensor B g) := by
    intro y
    refine ⟨LinearMap.lTensor B u y, ?_⟩
    apply hinj
    calc
      LinearMap.lTensor B u (LinearMap.lTensor B g (LinearMap.lTensor B u y))
          = (LinearMap.lTensor B u ∘ₗ LinearMap.lTensor B g) (LinearMap.lTensor B u y) := rfl
      _ = LinearMap.lTensor B u y := by rw [hcomp]; rfl
  have hex : Function.Exact (⇑g) (⇑Ksub.mkQ) := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ]
  have hexB : Function.Exact (LinearMap.lTensor B g) (LinearMap.lTensor B Ksub.mkQ) :=
    lTensor_exact B hex (Submodule.mkQ_surjective Ksub)
  have hker : LinearMap.ker (LinearMap.lTensor B Ksub.mkQ) = ⊤ := by
    rw [Function.Exact.linearMap_ker_eq hexB, LinearMap.range_eq_top.mpr hgB_surj]
  have hCsurj : Function.Surjective (LinearMap.lTensor B Ksub.mkQ) :=
    LinearMap.lTensor_surjective B (Submodule.mkQ_surjective Ksub)
  have hsub : Subsingleton (B ⊗[A] C) := by
    constructor
    intro x y
    obtain ⟨x, rfl⟩ := hCsurj x
    obtain ⟨y, rfl⟩ := hCsurj y
    have hx : x ∈ LinearMap.ker (LinearMap.lTensor B Ksub.mkQ) := by rw [hker]; trivial
    have hy : y ∈ LinearMap.ker (LinearMap.lTensor B Ksub.mkQ) := by rw [hker]; trivial
    rw [show LinearMap.lTensor B Ksub.mkQ x = 0 from hx, show LinearMap.lTensor B Ksub.mkQ y = 0 from hy]
  let e : (A ⧸ I) ≃ₐ[A] B := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A B) hsurj
  let eC : B ⊗[A] C ≃ₗ[A] (A ⧸ I) ⊗[A] C :=
    TensorProduct.congr e.symm.toLinearEquiv (LinearEquiv.refl A C)
  let qC : (A ⧸ I) ⊗[A] C ≃ₗ[A] C ⧸ I • (⊤ : Submodule A C) :=
    TensorProduct.quotTensorEquivQuotSMul C I
  let eqC : B ⊗[A] C ≃ₗ[A] C ⧸ I • (⊤ : Submodule A C) := eC.trans qC
  have hsubq : Subsingleton (C ⧸ I • (⊤ : Submodule A C)) :=
    Equiv.subsingleton eqC.symm.toEquiv
  have hItop : I • (⊤ : Submodule A C) = ⊤ :=
    Submodule.Quotient.subsingleton_iff.mp hsubq
  have hleI : (⊤ : Submodule A C) ≤ I • (⊤ : Submodule A C) := by
    rw [hItop]
  have hmono : I • (⊤ : Submodule A C) ≤ Ring.jacobson A • (⊤ : Submodule A C) :=
    Submodule.smul_mono hIle (le_rfl : (⊤ : Submodule A C) ≤ ⊤)
  have hle : (⊤ : Submodule A C) ≤ Ring.jacobson A • (⊤ : Submodule A C) :=
    hleI.trans hmono
  have htopbot : (⊤ : Submodule A C) = ⊥ :=
    Submodule.FG.eq_bot_of_le_jacobson_smul Module.Finite.fg_top hle
  have hCsub : Subsingleton C := by
    constructor
    intro x y
    have hx : x = 0 := by
      have : x ∈ (⊥ : Submodule A C) := by rw [← htopbot]; trivial
      simpa using this
    have hy : y = 0 := by
      have : y ∈ (⊥ : Submodule A C) := by rw [← htopbot]; trivial
      simpa using this
    rw [hx, hy]
  have hrange : LinearMap.range g = ⊤ :=
    Submodule.Quotient.subsingleton_iff.mp hCsub
  have hg_surj : Function.Surjective g := LinearMap.range_eq_top.mp hrange
  refine ⟨?_, hu⟩
  intro x y hxy
  obtain ⟨a, rfl⟩ := hg_surj x
  obtain ⟨b, rfl⟩ := hg_surj y
  have : a = b := by
    simpa [hg_apply] using hxy
  rw [this]
