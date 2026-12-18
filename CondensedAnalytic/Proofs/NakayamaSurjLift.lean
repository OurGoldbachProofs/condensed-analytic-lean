/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CondensedAnalytic.Wave3Assembly
import Mathlib.RingTheory.Nakayama
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Self-Conquered Boss: Scholze `RealLocalLanglands.pdf` Prop. VI.1.7 (first half)

Task `L-goldbach-gas-nakayama-surj-lift` (Wave 3B, sub-task 5a). Along a surjective ring map
`A → B` whose kernel lies in the Jacobson radical of `A`, every `B`-linear surjection
`B ⊗[A] M ↠ N` with `M` a finitely generated `A`-module lifts to a surjection `A^r ↠ M`.

The proof is the classical Nakayama argument:
1. surjectivity of `A → B` makes `m ↦ 1 ⊗ₜ m : M → B ⊗[A] M` surjective, so each `uB (e_i)` lifts to
   some `m_i ∈ M`;
2. `Pi.basisFun A (Fin r)` builds `u : A^r → M` with `u (Pi.single i 1) = m_i`;
3. `lTensor B u` is surjective because it factors through the surjective `uB` via the comparison
   map `B^r → B ⊗[A] A^r`;
4. exactness of `B ⊗[A] (-)` then forces `B ⊗[A] coker u = 0`, i.e. `I • coker u = coker u` where
   `I = ker (A → B)`;
5. Nakayama's lemma (`Submodule.eq_bot_of_le_smul_of_le_jacobson`) gives `coker u = 0`.

References: P. Scholze, *Real Local Langlands* (Ch. VI, Prop. VI.1.7,
<https://people.mpim-bonn.mpg.de/scholze/RealLocalLanglands.pdf>).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace CondensedAnalytic.Proofs

open scoped TensorProduct

section SurjectiveRightUnit

variable {A B M : Type} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M]

/-- If `algebraMap A B` is surjective, the right unit `m ↦ 1 ⊗ₜ m` of `B ⊗[A] M` is surjective.
Indeed every pure tensor is `b ⊗ₜ m = 1 ⊗ₜ (a • m)` for any preimage `a` of `b`. -/
theorem tmul_one_surjective (hsurj : Function.Surjective (algebraMap A B)) :
    Function.Surjective (TensorProduct.mk A B M (1 : B)) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b m =>
      obtain ⟨a, rfl⟩ := hsurj b
      refine ⟨a • m, ?_⟩
      rw [TensorProduct.mk_apply, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb]⟩

end SurjectiveRightUnit

section BaseChangeGeneration

variable {A B M : Type} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M]

/-- Given a `B`-linear `uB : B^r →ₗ[B] B ⊗[A] M` and an `A`-linear `u : A^r →ₗ[A] M` whose
generators match on the nose after base change (`1 ⊗ₜ u(eᵢ) = uB(eᵢ)`), the base change
`B ⊗[A] u : B ⊗[A] A^r →ₗ[A] B ⊗[A] M` is surjective.

The point is that if `uB` is surjective then `1 ⊗ₜ m` lies in the range of `B ⊗[A] u` for every
`m : M`, and the range is closed under the `A`-action, which together with the surjectivity of
`algebraMap A B` covers every pure tensor. -/
theorem lTensor_surjective_of_lift (r : ℕ) (u : (Fin r → A) →ₗ[A] M)
    (hsurj : Function.Surjective (algebraMap A B))
    (uB : (Fin r → B) →ₗ[B] TensorProduct A B M)
    (huB : Function.Surjective uB)
    (hl : ∀ i, TensorProduct.tmul A (1 : B) (u (Pi.single i (1 : A))) = uB (Pi.single i (1 : B))) :
    Function.Surjective (LinearMap.lTensor B u) := by
  classical
  have hgen : ∀ m : M, ∃ w : B ⊗[A] (Fin r → A), LinearMap.lTensor B u w = (1 : B) ⊗ₜ[A] m := by
    intro m
    obtain ⟨v, hv⟩ := huB ((1 : B) ⊗ₜ[A] m)
    have hv_decomp : v = ∑ i : Fin r, v i • Pi.single i (1 : B) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hkey : (1 : B) ⊗ₜ[A] m = ∑ i : Fin r, v i • uB (Pi.single i (1 : B)) := by
      conv_lhs => rw [← hv]
      rw [hv_decomp, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      congr 1
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    have hterm : ∀ i : Fin r,
        LinearMap.lTensor B u (v i ⊗ₜ[A] Pi.single i (1 : A)) = v i • uB (Pi.single i (1 : B)) :=
      fun i => by
        rw [LinearMap.lTensor_tmul, ← hl i, ← TensorProduct.tmul_eq_smul_one_tmul]
    refine ⟨∑ i : Fin r, v i ⊗ₜ[A] Pi.single i (1 : A), ?_⟩
    rw [map_sum]
    trans ∑ i : Fin r, v i • uB (Pi.single i (1 : B))
    · exact Finset.sum_congr rfl fun i _ => hterm i
    · exact hkey.symm
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b m =>
      obtain ⟨a, rfl⟩ := hsurj b
      obtain ⟨w, hw⟩ := hgen m
      refine ⟨a • w, ?_⟩
      rw [map_smul, hw, TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]
  | add x y hx hy =>
      obtain ⟨x', hx'⟩ := hx
      obtain ⟨y', hy'⟩ := hy
      exact ⟨x' + y', by rw [map_add, hx', hy']⟩

end BaseChangeGeneration

section NakayamaSurjLift

open Module

/-- Sub-task 5a (`L-goldbach-gas-nakayama-surj-lift`), first half of Scholze's
*Real Local Langlands* Prop. VI.1.7.

Along a surjective ring map `A → B` whose kernel is contained in the Jacobson radical of `A`,
and for a finitely generated `A`-module `M`, every `B`-linear surjection `B^r ↠ B ⊗[A] M` lifts to
an `A`-linear surjection `A^r ↠ M` which agrees on the standard generators after base change. -/
theorem nakayama_surj_lift :
    ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B],
    Function.Surjective (algebraMap A B) →
    RingHom.ker (algebraMap A B) ≤ Ideal.jacobson (⊥ : Ideal A) →
    ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] (r : ℕ)
      (uB : (Fin r → B) →ₗ[B] TensorProduct A B M),
      Function.Surjective uB →
      ∃ u : (Fin r → A) →ₗ[A] M, Function.Surjective u ∧
        ∀ i : Fin r, TensorProduct.tmul A (1 : B) (u (Pi.single i 1)) = uB (Pi.single i 1) := by
  intro A B _ _ _ hsurj hjac M _ _ _ r uB huB
  classical
  -- The kernel ideal of `A → B`.
  set I : Ideal A := RingHom.ker (algebraMap A B) with hI
  -- Every element of `B ⊗[A] M` is `1 ⊗ₜ m` for some `m`.
  have hright : Function.Surjective (TensorProduct.mk A B M (1 : B)) :=
    tmul_one_surjective hsurj
  -- Lift each `uB (eᵢ)` to `mᵢ ∈ M`.
  set m : Fin r → M := fun i => Classical.choose (hright (uB (Pi.single i (1 : B)))) with hm_def
  have hm : ∀ i, (1 : B) ⊗ₜ[A] (m i) = uB (Pi.single i (1 : B)) :=
    fun i => Classical.choose_spec (hright (uB (Pi.single i (1 : B))))
  -- Build `u : A^r → M` with `u (eᵢ) = mᵢ`.
  set b : Module.Basis (Fin r) A (Fin r → A) := Pi.basisFun A (Fin r) with hb_def
  set u : (Fin r → A) →ₗ[A] M := b.constr A m with hu_def
  have hu_single : ∀ i : Fin r, u (Pi.single i (1 : A)) = m i := by
    intro i
    have hbi : b i = Pi.single i (1 : A) := Pi.basisFun_apply A (Fin r) i
    rw [← hbi]
    exact b.constr_basis A m i
  -- Base change of `u` is surjective.
  have hsurju : Function.Surjective (LinearMap.lTensor B u) :=
    lTensor_surjective_of_lift r u hsurj uB huB (fun i => by rw [hu_single i]; exact hm i)
  refine ⟨u, ?_, fun i => by rw [hu_single i]; exact hm i⟩
  -- Cokernel of `u`.
  -- (we work directly with `u.range` below)
  have hCfin : Module.Finite A (M ⧸ u.range) := Module.Finite.quotient A u.range
  -- `B ⊗[A] coker u = 0`.
  have hsub : Subsingleton (B ⊗[A] (M ⧸ u.range)) := by
    have hex : Function.Exact (⇑u.range.subtype) (⇑u.range.mkQ) :=
      LinearMap.exact_subtype_mkQ u.range
    have hexB : Function.Exact (⇑(LinearMap.lTensor B u.range.subtype))
        (⇑(LinearMap.lTensor B u.range.mkQ)) :=
      lTensor_exact B hex (Submodule.mkQ_surjective u.range)
    have hsubU : Function.Surjective (LinearMap.lTensor B u.range.subtype) := by
      have hcomp : LinearMap.lTensor B u =
          (LinearMap.lTensor B u.range.subtype).comp (LinearMap.lTensor B u.rangeRestrict) := by
        rw [← LinearMap.lTensor_comp, LinearMap.subtype_comp_rangeRestrict]
      have hcomp' : Function.Surjective ⇑((LinearMap.lTensor B u.range.subtype).comp
          (LinearMap.lTensor B u.rangeRestrict)) := hcomp ▸ hsurju
      exact Function.Surjective.of_comp (f := ⇑(LinearMap.lTensor B u.range.subtype)) hcomp'
    have hker : LinearMap.ker (LinearMap.lTensor B u.range.mkQ) = ⊤ := by
      rw [Function.Exact.linearMap_ker_eq hexB, LinearMap.range_eq_top.mpr hsubU]
    have hzero : ∀ z : B ⊗[A] (M ⧸ u.range), z = 0 := by
      intro z
      obtain ⟨w, rfl⟩ :=
        LinearMap.lTensor_surjective B (Submodule.mkQ_surjective u.range) z
      have hw : w ∈ LinearMap.ker (LinearMap.lTensor B u.range.mkQ) := by rw [hker]; trivial
      simpa using hw
    exact ⟨fun a c => by rw [hzero a, hzero c]⟩
  -- Identify `B ⊗[A] C` with `C ⧸ I • ⊤`; both are trivial, so `I • ⊤ = ⊤`.
  have hItop : I • (⊤ : Submodule A (M ⧸ u.range)) = ⊤ := by
    have ealg : (A ⧸ I) ≃ₐ[A] B :=
      Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A B) hsurj
    let eC : B ⊗[A] (M ⧸ u.range) ≃ₗ[A] (A ⧸ I) ⊗[A] (M ⧸ u.range) :=
      TensorProduct.congr ealg.toLinearEquiv.symm (LinearEquiv.refl A (M ⧸ u.range))
    have hq : Subsingleton ((M ⧸ u.range) ⧸ I • (⊤ : Submodule A (M ⧸ u.range))) :=
      (eC.trans (TensorProduct.quotTensorEquivQuotSMul (M ⧸ u.range) I)).symm.subsingleton
    exact Submodule.Quotient.subsingleton_iff.mp hq
  -- Nakayama's lemma closes the argument.
  have hle : (⊤ : Submodule A (M ⧸ u.range)) ≤ I • (⊤ : Submodule A (M ⧸ u.range)) := hItop.ge
  have hIjac : I ≤ Ring.jacobson A := by
    rw [← Ideal.jacobson_bot]
    exact hjac
  have hbot : (⊤ : Submodule A (M ⧸ u.range)) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson I ⊤ Module.Finite.fg_top hle hIjac
  have hCsub : Subsingleton (M ⧸ u.range) := by
    constructor
    intro x y
    have hx : x = 0 := by
      have hmem : x ∈ (⊥ : Submodule A (M ⧸ u.range)) := hbot ▸ Submodule.mem_top
      simpa using hmem
    have hy : y = 0 := by
      have hmem : y ∈ (⊥ : Submodule A (M ⧸ u.range)) := hbot ▸ Submodule.mem_top
      simpa using hmem
    rw [hx, hy]
  exact LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp hCsub)

end NakayamaSurjLift

end CondensedAnalytic.Proofs
