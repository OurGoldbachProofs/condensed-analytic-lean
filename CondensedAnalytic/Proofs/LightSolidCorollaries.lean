import CondensedAnalytic.DischargedCore
import CondensedAnalytic.Proofs.LightSolidAPI

/-!
# Light Solid: Limit-Induction and Product Corollaries

Building on `Proofs/LightSolidAPI.lean` (the first API for `IsLightSolid`) and on the unconditional
closure results in `CondensedAnalytic.DischargedCore`, this module supplies the composite facts the
universal-solidification argument needs:

* `isLightSolid_of_forall_iso` — light solidity is detected objectwise across a natural iso;
* `lightSolid_prod_int_isLightSolid` — the countable product `∏_ℕ ℤ` is light solid (restated in the
  explicit `limit (Discrete.functor …)` form used by the master assemblies);
* `lightSolid_of_isLimit` — light solidity passes to any limit cone whose legs are light solid.

None of these are new mathematics; they are the *usable interfaces* the spine was missing
(FACT_MAP §4.10 item 3).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed

universe u

namespace CondensedAnalytic

variable {R : Type} [CommRing R]

/-- **Light solidity is detected objectwise along an isomorphism of diagrams.**

If `F` and `G` are naturally isomorphic and every `F.obj j` is light solid, so is every `G.obj j`.
This is the pointwise form of `isLightSolid_iff_of_iso`, usable where the isomorphism is only
available after `NatIso.app`. -/
theorem isLightSolid_of_forall_iso {J : Type} [SmallCategory J]
    {F G : J ⥤ LightCondMod R} (e : F ≅ G) (hF : ∀ j, IsLightSolid (F.obj j)) :
    ∀ j, IsLightSolid (G.obj j) :=
  fun j => isLightSolid_of_iso (hF j) (e.app j)

/-- **The countable product `∏_ℕ ℤ` is light solid.**

Restated in the `limit (Discrete.functor …)` shape that the master assemblies use, so callers do not
have to unfold the definition of the product each time. -/
theorem lightSolid_prod_int_isLightSolid :
    IsLightSolid (limit
      (Discrete.functor (fun _ : ℕ => MonoidalCategory.tensorUnit LightCondAb))) :=
  unconditional_countable_prod_int_isLightSolid

/-- **Light solidity passes to limits of light-solid diagrams**, in the explicit `IsLimit` form.

`DischargedCore.unconditional_lightSolid_limit` is stated with a `HasLimit F` instance; this variant
takes an explicit limit cone `IsLimit`, which is the shape needed when the limit is presented via
`limit.lift` / `Cone.mk` rather than an instance. -/
theorem isLightSolid_of_isLimit {J : Type} [SmallCategory J]
    (F : J ⥤ LightCondMod R) {c : Cone F} (hc : IsLimit c)
    (hF : ∀ j, IsLightSolid (F.obj j)) :
    IsLightSolid c.pt := by
  have : HasLimit F := ⟨⟨c, hc⟩⟩
  have e : c.pt ≅ limit F := hc.conePointUniqueUpToIso (limit.isLimit F)
  exact isLightSolid_of_iso (unconditional_lightSolid_limit R J F hF) e.symm

end CondensedAnalytic
