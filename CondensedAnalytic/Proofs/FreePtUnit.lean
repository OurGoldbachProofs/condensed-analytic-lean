import CondensedAnalytic.Proofs.IntLightSolid

/-!
# The free generator `ℤ[pt]` is the monoidal unit of `LightCondAb`

Building block for `NullseqToProdzIntertwineInput` (task 1b). Two facts about the identification of the
free light condensed abelian group on a point with the monoidal unit, which the intertwining
construction needs in order to name the `δ`-coordinates of `η`.

Both unit transports here are **genuinely non-definitional**: FACT_MAP §4.14 records that
`(LightCondensed.free ℤ).obj (𝟙_ LightCondSet) ≠ 𝟙_ LightCondAb` and
`(𝟙_ LightCondAb).obj.obj ⟨pt⟩ ≠ ↧ℤ` both fail by `rfl`, so the isomorphisms below must be built
explicitly through `Functor.Monoidal.εIso` rather than by reflexivity.

## Main results

* `freePtIsoUnit : Z ≅ 𝟙_ LightCondAb` where `Z = (LightCondensed.free ℤ).obj (of PUnit).toCondensed`
* `freePtIsoLocallyConstantInt : Z ≅ (LightCondMod.LocallyConstant.functor ℤ).obj ↧ℤ`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open CategoryTheory Limits MonoidalCategory Functor MonoidalClosed

universe u

namespace CondensedAnalytic

/-- The free light condensed abelian group on a point, `ℤ[pt]`. -/
noncomputable abbrev freePt : LightCondAb :=
  (LightCondensed.free ℤ).obj (LightProfinite.of PUnit).toCondensed

/-- **`ℤ[pt]` is the monoidal unit of `LightCondAb`.**

The free-forgetful adjunction of light condensed sets is monoidal, so `ℤ` applied to the unit set is
the unit object of the monoidal structure on `LightCondAb`. Both steps go through `εIso`, never `rfl`
(see the module docs). -/
noncomputable def freePtIsoUnit : freePt ≅ 𝟙_ LightCondAb :=
  (LightCondensed.free ℤ).mapIso (Functor.Monoidal.εIso lightProfiniteToLightCondSet).symm ≪≫
    (Functor.Monoidal.εIso (LightCondensed.free ℤ)).symm

/-- **`ℤ[pt]` is the locally-constant `ℤ` module**, i.e. the free module identifies with the
locally constant sheaf on a point.

Composes `freePtIsoUnit` with `tensorUnitIsoLocallyConstantInt` (`IntLightSolid.lean:204`), which
identifies the monoidal unit with `(LightCondMod.LocallyConstant.functor ℤ).obj ↧ℤ`. -/
noncomputable def freePtIsoLocallyConstantInt :
    freePt ≅ (LightCondMod.LocallyConstant.functor ℤ).obj (ModuleCat.of ℤ ℤ) :=
  freePtIsoUnit ≪≫ Proofs.tensorUnitIsoLocallyConstantInt

end CondensedAnalytic
