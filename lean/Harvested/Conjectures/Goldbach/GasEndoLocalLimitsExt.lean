import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

theorem Conjectures.Goldbach.GasEndoLocalLimitsExt : ((∀ (R : Type) [CommRing R] (P : LightCondMod R) (φ : P ⟶ P) (J : Type) [CategoryTheory.SmallCategory J] (F : CategoryTheory.Functor J (LightCondMod R)) [CategoryTheory.Limits.HasLimit F], (∀ j : J, CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre φ).app (F.obj j))) → CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre φ).app (CategoryTheory.Limits.limit F))) ∧ (∀ (R : Type) [CommRing R] (P : LightCondMod R) [CategoryTheory.InternallyProjective P] (φ : P ⟶ P) (S : CategoryTheory.ShortComplex (LightCondMod R)), S.ShortExact → CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre φ).app S.X₁) → CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre φ).app S.X₃) → CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre φ).app S.X₂))) := by
  constructor
  · intro R _ P φ J _ K _ h
    let F := ihom P
    let α := MonoidalClosed.pre φ
    haveI : IsIso (whiskerLeft K α) := by
      apply +allowSynthFailures NatIso.isIso_of_isIso_app
      intro j
      exact h j
    -- Use the universal property on the two images of the limit cone.
    -- The cone comparison follows the proof of GasLightGaseousAbelian.
    let c := limit.cone K
    let hc := isLimitOfPreserves F (limit.isLimit K)
    let e := IsLimit.conePointsIsoOfNatIso hc hc (asIso (whiskerLeft K α))
    change IsIso (α.app c.pt)
    suffices he : α.app c.pt = e.hom by rw [he]; infer_instance
    apply hc.hom_ext
    intro j
    exact (α.naturality (c.π.app j)).symm.trans
      (hc.map_π (F.mapCone c) (whiskerLeft K α) j).symm
  · intro R _ P _ φ S hS h₁ h₃
    let F := ihom P
    haveI : F.PreservesHomology := F.preservesHomology_of_preservesEpis_and_kernels
    haveI : F.Additive := F.additive_of_preserves_binary_products
    haveI : PreservesFiniteColimits F := F.preservesFiniteColimits_of_preservesHomology
    have hSF := hS.map_of_exact F
    exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃'
      (S.mapNatTrans (MonoidalClosed.pre φ)) hSF hSF h₁ h₃
