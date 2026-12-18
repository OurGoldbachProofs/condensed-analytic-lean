import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

namespace Conjectures.Goldbach

theorem GasLightGaseousAbelian : ∀ (R : Type) [CommRing R] (P M N : LightCondMod R) [CategoryTheory.InternallyProjective P] (φ : P ⟶ P) (f : M ⟶ N), CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre φ).app M) → CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre φ).app N) → CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre φ).app (CategoryTheory.Limits.kernel f)) ∧ CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre φ).app (CategoryTheory.Limits.cokernel f)) := by
  intro R _ P M N _ φ f hM hN
  let F := ihom P
  let α := MonoidalClosed.pre φ
  have hα : IsIso (whiskerLeft (parallelPair f 0) α) := by
    apply +allowSynthFailures NatIso.isIso_of_isIso_app
    intro j
    cases j
    · exact hM
    · exact hN
  constructor
  · let c := limit.cone (parallelPair f 0)
    let hc := isLimitOfPreserves F (limit.isLimit (parallelPair f 0))
    let e := IsLimit.conePointsIsoOfNatIso hc hc (asIso (whiskerLeft (parallelPair f 0) α))
    change IsIso (α.app c.pt)
    suffices h : α.app c.pt = e.hom by rw [h]; infer_instance
    apply hc.hom_ext
    intro j
    exact (α.naturality (c.π.app j)).symm.trans (hc.map_π (F.mapCone c) (whiskerLeft (parallelPair f 0) α) j).symm
  · have : F.PreservesHomology := F.preservesHomology_of_preservesEpis_and_kernels
    have : F.Additive := F.additive_of_preserves_binary_products
    have : PreservesFiniteColimits F := F.preservesFiniteColimits_of_preservesHomology
    exact isIso_app_coconePt_of_preservesColimit (parallelPair f 0) α
      (colimit.cocone _) (colimit.isColimit _)

end Conjectures.Goldbach
