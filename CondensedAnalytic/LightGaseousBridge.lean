import Mathlib.Condensed.Light.Sequence
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Bridge to Mathlib's Light Condensed Modules (`Mathlib.Condensed.Light.Sequence`)

Constructs the canonical continuous shift endomorphism on `ℕ∪{∞}`, lifts it to the internally
projective light condensed module `P = R[ℕ∪{∞}]`, and defines `φ`-local (gaseous-type) modules.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CondensedAnalytic

open CategoryTheory OnePoint LightProfinite LightCondensed MonoidalClosed Filter
open scoped Topology LightProfinite

/-- Pointwise shift on `OnePoint ℕ`: sends `n ↦ n + 1` and fixes `∞`. -/
def natUnionInftyShiftFun : ℕ∪{∞} → ℕ∪{∞}
  | ∞ => ∞
  | OnePoint.some n => OnePoint.some (n + 1)

theorem continuous_natUnionInftyShiftFun : Continuous natUnionInftyShiftFun := by
  rw [LightProfinite.continuous_iff_convergent]
  have hid : Tendsto (fun n : ℕ => (n : ℕ∪{∞})) atTop (𝓝 (∞ : ℕ∪{∞})) :=
    (LightProfinite.continuous_iff_convergent (id : ℕ∪{∞} → ℕ∪{∞})).mp continuous_id
  exact hid.comp (tendsto_add_atTop_nat 1)

/-- The canonical shift endomorphism `S : ℕ∪{∞} ⟶ ℕ∪{∞}` in `LightProfinite`. -/
def natUnionInftyShift : ℕ∪{∞} ⟶ ℕ∪{∞} :=
  ConcreteCategory.ofHom ⟨natUnionInftyShiftFun, continuous_natUnionInftyShiftFun⟩

/-- The free light condensed `R`-module on `ℕ∪{∞}` (internally projective by Mathlib 2026). -/
noncomputable abbrev freeNullSeqMod (R : Type) [CommRing R] : LightCondMod R :=
  (LightCondensed.free R).obj (ℕ∪{∞}).toCondensed

/-- Direct re-export of Mathlib's internal projectivity theorem for `R[ℕ∪{∞}]`. -/
theorem internallyProjective_freeNullSeqMod (R : Type) [CommRing R] :
    InternallyProjective (freeNullSeqMod R) :=
  LightCondensed.internallyProjective_free_natUnionInfty R

/-- The lifted shift endomorphism on the free light condensed module `R[ℕ∪{∞}]`. -/
noncomputable def freeNullSeqShift (R : Type) [CommRing R] :
    freeNullSeqMod R ⟶ freeNullSeqMod R :=
  (lightProfiniteToLightCondSet ⋙ LightCondensed.free R).map natUnionInftyShift

/-- A light condensed `R`-module `M` is `φ`-local (the Clausen–Scholze gaseous/solid localization
condition for an endomorphism `φ : P ⟶ P`) if precomposition with `φ` induces an isomorphism on
the internal hom `P ⟶[LightCondMod R] M`. -/
def IsEndoLocal {R : Type} [CommRing R] {P : LightCondMod R} (φ : P ⟶ P)
    (M : LightCondMod R) : Prop :=
  IsIso ((MonoidalClosed.pre φ).app M)

end CondensedAnalytic
