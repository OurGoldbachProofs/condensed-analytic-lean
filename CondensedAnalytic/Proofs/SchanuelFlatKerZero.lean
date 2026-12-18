/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CondensedAnalytic.Wave3Assembly
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Self-Conquered Boss: Scholze `RealLocalLanglands.pdf` Prop. VI.1.7 (second half)

Task `L-goldbach-gas-schanuel-flat-ker-zero` (Wave 3B, sub-task 5b). Along a surjective ring map
`A → B` whose kernel lies in the Jacobson radical of `A`, every `A`-linear map
`u : A^r → M` with `M` a flat, finitely presented `A`-module which becomes injective after
`- ⊗[A] B` is already bijective.

The proof is the classical flat-descent argument:
1. `K := ker u` sits in the exact sequence `0 → K → A^r → M` with `M` flat and finitely
   presented, hence `K` is finitely generated (`Module.FinitePresentation.fg_ker`, using that
   `A^r` is a finite free module);
2. flat + finitely presented implies projective (`Module.Flat.projective_of_finitePresentation`),
   so the surjection `A^r ↠ M` splits: there is `s : M → A^r` with `u ∘ s = id`;
3. this splitting exhibits `K` as a direct summand of `A^r` via the projection
   `x ↦ x - s (u x)`, so `K ⊗[A] B → A^r ⊗[A] B` is a split monomorphism;
4. exactness of `- ⊗[A] B` combined with injectivity of `lTensor B u` makes that same map
   zero, hence `B ⊗[A] K` is a subsingleton;
5. rewriting `B ⊗[A] K = 0` as `I • ⊤ = ⊥` on `K` (`TensorProduct.quotTensorEquivQuotSMul`,
   `Ideal.quotientKerAlgEquivOfSurjective`) and applying Nakayama's lemma
   (`Submodule.eq_bot_of_le_smul_of_le_jacobson`) gives `K = ⊥`, i.e. `u` is injective;
   surjectivity was assumed.

References: P. Scholze, *Real Local Langlands* (Ch. VI, Prop. VI.1.7,
<https://people.mpim-bonn.mpg.de/scholze/RealLocalLanglands.pdf>).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace CondensedAnalytic.Proofs

open scoped TensorProduct

section KernelFinitelyGenerated

variable {A : Type} [CommRing A] {M : Type} [AddCommGroup M] [Module A M]

/-- The kernel of a surjection `A^r ↠ M` out of a finite free module into a finitely presented
module is finitely generated. -/
theorem ker_fg_of_finitePresentation (r : ℕ) (u : (Fin r → A) →ₗ[A] M)
    [Module.FinitePresentation A M] (hu : Function.Surjective u) :
    (LinearMap.ker u).FG :=
  Module.FinitePresentation.fg_ker u hu

end KernelFinitelyGenerated

section KernelDirectSummand

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  {M : Type} [AddCommGroup M] [Module A M]

/-- If the surjection `u : A^r ↠ M` splits, then `- ⊗[A] B` of the kernel inclusion
`ker u → A^r` is a split monomorphism. -/
theorem lTensor_ker_subtype_injective_of_split (r : ℕ) (u : (Fin r → A) →ₗ[A] M)
    (s : M →ₗ[A] (Fin r → A)) (hs : u.comp s = LinearMap.id) :
    Function.Injective (LinearMap.lTensor B (LinearMap.ker u).subtype) := by
  classical
  -- Projection of `A^r` onto `ker u` along the splitting.
  have hmem : ∀ x : Fin r → A, x - s (u x) ∈ LinearMap.ker u := by
    intro x
    rw [LinearMap.mem_ker, map_sub]
    have hux : u (s (u x)) = u x := by
      have := congrArg (fun (f : M →ₗ[A] M) => f (u x)) hs
      simpa [LinearMap.comp_apply] using this
    rw [hux, sub_self]
  let p : (Fin r → A) →ₗ[A] LinearMap.ker u :=
    LinearMap.codRestrict (LinearMap.ker u) (LinearMap.id - s.comp u) hmem
  -- The projection is a left inverse to the kernel inclusion.
  have hleft : p.comp (LinearMap.ker u).subtype = LinearMap.id := by
    apply LinearMap.ext
    intro y
    refine Subtype.ext ?_
    have hy : u (y : Fin r → A) = 0 := LinearMap.mem_ker.mp y.2
    simp [p, hy]
  -- Hence its base change is a split monomorphism, in particular injective.
  have hcomp : (LinearMap.lTensor B p).comp (LinearMap.lTensor B (LinearMap.ker u).subtype) =
      LinearMap.id := by
    rw [← LinearMap.lTensor_comp, hleft, LinearMap.lTensor_id]
  intro x y hxy
  have hx : LinearMap.lTensor B p (LinearMap.lTensor B (LinearMap.ker u).subtype x) = x := by
    rw [← LinearMap.comp_apply, hcomp, LinearMap.id_apply]
  have hy : LinearMap.lTensor B p (LinearMap.lTensor B (LinearMap.ker u).subtype y) = y := by
    rw [← LinearMap.comp_apply, hcomp, LinearMap.id_apply]
  rw [← hx, ← hy, hxy]

end KernelDirectSummand

section SchanuelFlatKerZero

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  {M : Type} [AddCommGroup M] [Module A M]

/-- Sub-task 5b (`L-goldbach-gas-schanuel-flat-ker-zero`), second half of Scholze's
*Real Local Langlands* Prop. VI.1.7.

Let `A → B` be a surjective ring map whose kernel lies in the Jacobson radical of `A`, and let
`M` be a flat, finitely presented `A`-module. Then any `A`-linear map `u : A^r → M` which becomes
injective after base change to `B` is already bijective. -/
theorem schanuel_flat_ker_zero_of_flat_of_finitePresentation
    (hsurj : Function.Surjective (algebraMap A B))
    (hjac : RingHom.ker (algebraMap A B) ≤ Ideal.jacobson (⊥ : Ideal A))
    [Module.FinitePresentation A M] [Module.Flat A M]
    (r : ℕ) (u : (Fin r → A) →ₗ[A] M)
    (hu_surj : Function.Surjective u) (hu_inj : Function.Injective (LinearMap.lTensor B u)) :
    Function.Bijective u := by
  classical
  refine ⟨?_, hu_surj⟩
  -- `M`, being flat and finitely presented, is projective.
  have hproj : Module.Projective A M := Module.Flat.projective_of_finitePresentation
  -- The surjection `A^r ↠ M` therefore splits.
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (f := u)
    (g := (LinearMap.id : M →ₗ[A] M)) hu_surj
  -- `ker u` is finitely generated, hence a finite module.
  have hKfg : (LinearMap.ker u).FG := ker_fg_of_finitePresentation r u hu_surj
  have hKfin : Module.Finite A (LinearMap.ker u) := Module.Finite.of_fg hKfg
  -- Right-exactness of `- ⊗[A] B` applied to `ker u → A^r → M`.
  have hexB : Function.Exact (LinearMap.lTensor B (LinearMap.ker u).subtype)
      (LinearMap.lTensor B u) :=
    lTensor_exact B (LinearMap.exact_subtype_ker_map u) hu_surj
  -- Injectivity of `lTensor B u` forces `B ⊗[A] ker u → B ⊗[A] A^r` to be zero.
  have hzero : LinearMap.lTensor B (LinearMap.ker u).subtype = 0 := by
    have hrange : LinearMap.range (LinearMap.lTensor B (LinearMap.ker u).subtype) = ⊥ := by
      rw [← hexB.linearMap_ker_eq, LinearMap.ker_eq_bot.mpr hu_inj]
    exact LinearMap.range_eq_bot.mp hrange
  -- The splitting makes the same map injective, so `B ⊗[A] ker u` is a subsingleton.
  have hinjK : Function.Injective (LinearMap.lTensor B (LinearMap.ker u).subtype) :=
    lTensor_ker_subtype_injective_of_split r u s hs
  have hBsub : Subsingleton (B ⊗[A] LinearMap.ker u) :=
    ⟨fun z w => hinjK (by rw [hzero]; simp)⟩
  -- Identify `B ⊗[A] ker u` with `ker u ⧸ I • ⊤`, where `I = ker (A → B)`.
  set I : Ideal A := RingHom.ker (algebraMap A B) with hI
  have hItop : I • (⊤ : Submodule A (LinearMap.ker u)) = ⊤ := by
    have ealg : (A ⧸ I) ≃ₐ[A] B :=
      Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A B) hsurj
    let eC : B ⊗[A] LinearMap.ker u ≃ₗ[A] (A ⧸ I) ⊗[A] LinearMap.ker u :=
      TensorProduct.congr ealg.toLinearEquiv.symm (LinearEquiv.refl A (LinearMap.ker u))
    have hq : Subsingleton ((LinearMap.ker u) ⧸ I • (⊤ : Submodule A (LinearMap.ker u))) :=
      (eC.trans (TensorProduct.quotTensorEquivQuotSMul (LinearMap.ker u) I)).symm.subsingleton
    exact Submodule.Quotient.subsingleton_iff.mp hq
  -- Nakayama's lemma closes the argument.
  have hle : (⊤ : Submodule A (LinearMap.ker u)) ≤ I • (⊤ : Submodule A (LinearMap.ker u)) :=
    hItop.ge
  have hIjac : I ≤ Ring.jacobson A := by
    rw [← Ideal.jacobson_bot]
    exact hjac
  have hbot : (⊤ : Submodule A (LinearMap.ker u)) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson I ⊤ Module.Finite.fg_top hle hIjac
  -- `ker u = ⊥` is injectivity of `u`.
  have hKbot : LinearMap.ker u = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx0 : (⟨x, hx⟩ : LinearMap.ker u) = 0 :=
      (Submodule.eq_bot_iff (⊤ : Submodule A (LinearMap.ker u))).mp hbot ⟨x, hx⟩ trivial
    simpa using congrArg Subtype.val hx0
  exact LinearMap.ker_eq_bot.mp hKbot

end SchanuelFlatKerZero

section Assemble

/-- Sub-task 5b (`L-goldbach-gas-schanuel-flat-ker-zero`) in the exact shape of the frozen
interface `CondensedAnalytic.SchanuelFlatKerZeroInput`. -/
theorem schanuel_flat_ker_zero :
    ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B],
    Function.Surjective (algebraMap A B) →
    RingHom.ker (algebraMap A B) ≤ Ideal.jacobson (⊥ : Ideal A) →
    ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.FinitePresentation A M] [Module.Flat A M]
      (r : ℕ) (u : (Fin r → A) →ₗ[A] M),
      Function.Surjective u → Function.Injective (LinearMap.lTensor B u) → Function.Bijective u := by
  intro A B _ _ _ hsurj hjac M _ _ hfp hflat r u hu_surj hu_inj
  exact schanuel_flat_ker_zero_of_flat_of_finitePresentation hsurj hjac r u hu_surj hu_inj

end Assemble

end CondensedAnalytic.Proofs
