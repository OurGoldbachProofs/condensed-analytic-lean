import CondensedAnalytic.LightGaseousBridge
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Light Solid Abelian Groups & Null-Sequence Generator (`CondensedAnalytic.LightSolid`)

Constructs the canonical light null-sequence module `P_R = coker(R[∞] → R[ℕ∪{∞}])`, its shift
endomorphism `shift_P : P_R ⟶ P_R`, and Clausen–Scholze's 2024 light solidification criterion
(`IsLightSolid M : Prop`) directly atop Mathlib's `Mathlib.Condensed.Light.Sequence`.

Reference: D. Clausen & P. Scholze, *Analytic Stacks* (Lectures 5–6, MPIM/IHES 2023–2024).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CondensedAnalytic

open CategoryTheory OnePoint LightProfinite LightCondensed MonoidalClosed Limits
open scoped LightProfinite

/-- The canonical inclusion of the limit point `∞` into `ℕ∪{∞}` in `LightProfinite`. -/
def ptToNatUnionInfty : LightProfinite.of PUnit ⟶ ℕ∪{∞} :=
  ConcreteCategory.ofHom ⟨fun _ => (∞ : ℕ∪{∞}), continuous_const⟩

/-- The lifted inclusion `R[*] ⟶ R[ℕ∪{∞}]` in `LightCondMod R`. -/
noncomputable def freePtToNullSeq (R : Type) [CommRing R] :
    (LightCondensed.free R).obj (LightProfinite.of PUnit).toCondensed ⟶ freeNullSeqMod R :=
  (lightProfiniteToLightCondSet ⋙ LightCondensed.free R).map ptToNatUnionInfty

/-- The free light condensed `R`-module on a null-sequence `P_R = R[ℕ∪{∞}] / R[∞]`. -/
noncomputable abbrev nullSeqQuotientMod (R : Type) [CommRing R] : LightCondMod R :=
  cokernel (freePtToNullSeq R)

/-- The canonical shift endomorphism fixes `∞`. -/
theorem ptToNatUnionInfty_comp_shift :
    ptToNatUnionInfty ≫ natUnionInftyShift = ptToNatUnionInfty := by
  ext x
  rfl

/-- Compatibility of `freePtToNullSeq` with `freeNullSeqShift`. -/
theorem freePtToNullSeq_comp_shift (R : Type) [CommRing R] :
    freePtToNullSeq R ≫ freeNullSeqShift R = freePtToNullSeq R := by
  unfold freePtToNullSeq freeNullSeqShift
  rw [← Functor.map_comp, ptToNatUnionInfty_comp_shift]

/-- The induced shift endomorphism `shift_P : P_R ⟶ P_R` on `P_R = R[ℕ∪{∞}] / R[∞]`. -/
noncomputable def nullSeqQuotientShift (R : Type) [CommRing R] :
    nullSeqQuotientMod R ⟶ nullSeqQuotientMod R :=
  cokernel.desc (freePtToNullSeq R) (freeNullSeqShift R ≫ cokernel.π (freePtToNullSeq R)) <| by
    rw [← Category.assoc, freePtToNullSeq_comp_shift, cokernel.condition]

/-- The Clausen–Scholze light solidification operator `1 - shift : P_R ⟶ P_R`. -/
noncomputable def nullSeqSolidOp (R : Type) [CommRing R] :
    nullSeqQuotientMod R ⟶ nullSeqQuotientMod R :=
  𝟙 (nullSeqQuotientMod R) - nullSeqQuotientShift R

/-- A light condensed `R`-module `M` is **light solid** (Clausen–Scholze, *Analytic Stacks*
Lecture 5) if precomposition with `1 - shift : P_R ⟶ P_R` is an isomorphism on `ihom P_R M`. -/
def IsLightSolid {R : Type} [CommRing R] (M : LightCondMod R) : Prop :=
  IsEndoLocal (nullSeqSolidOp R) M

/-- Light solidity is preserved under isomorphisms in `LightCondMod R`. -/
theorem isLightSolid_of_iso {R : Type} [CommRing R] {M N : LightCondMod R}
    (hM : IsLightSolid M) (e : M ≅ N) : IsLightSolid N := by
  unfold IsLightSolid IsEndoLocal at hM ⊢
  have hcomm :
      (MonoidalClosed.pre (nullSeqSolidOp R)).app M ≫ (ihom (nullSeqQuotientMod R)).map e.hom =
        (ihom (nullSeqQuotientMod R)).map e.hom ≫ (MonoidalClosed.pre (nullSeqSolidOp R)).app N :=
    ((MonoidalClosed.pre (nullSeqSolidOp R)).naturality e.hom).symm
  have hEq :
      (MonoidalClosed.pre (nullSeqSolidOp R)).app N =
        (ihom (nullSeqQuotientMod R)).map e.inv ≫
          (MonoidalClosed.pre (nullSeqSolidOp R)).app M ≫
          (ihom (nullSeqQuotientMod R)).map e.hom := by
    rw [hcomm, ← Category.assoc, ← CategoryTheory.Functor.map_comp, e.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  rw [hEq]
  have : IsIso ((MonoidalClosed.pre (nullSeqSolidOp R)).app M) := hM
  infer_instance

end CondensedAnalytic
