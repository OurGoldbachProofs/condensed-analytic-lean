import CondensedAnalytic.Interfaces
import CondensedAnalytic.Wave2Interfaces

/-!
# Core Spine Assembly (`CondensedAnalytic.Assembly`)

Assembles the algebraic subring `ℤ[[q]]_temp`, global closed-point disjointness across finite
primes and `ℝ`, light-solid countable product closure `∏_{n:ℕ} ℤ`, extension closure of light solid
modules, and the internally projective light-condensed gaseous localization framework from the
typed Wave-1 and Wave-2 community interfaces.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CondensedAnalytic

open CategoryTheory

/-- Given Cauchy-product closure (Wave-1 Task 1), `ℤ[[q]]_temp` is a genuine `Subring` of `ℤ⟦X⟧`. -/
def temperedSubring (hMul : TemperedMulInput) : Subring (PowerSeries ℤ) where
  carrier := {f | IsTempered f}
  mul_mem' := fun hf hg => hMul.mul_closed _ _ hf hg
  one_mem' := isTempered_one
  add_mem' := fun hf hg => isTempered_add hf hg
  zero_mem' := isTempered_zero
  neg_mem' := fun hf => isTempered_neg hf

/-- In `temperedSubring`, every `1 - q^d` (`d ≥ 1`) is invertible as a unit of the subring. -/
theorem one_sub_X_pow_isUnit_in_temperedSubring
    (hMul : TemperedMulInput) (hCyc : CyclotomicUnitsInput) (d : ℕ) (hd : 1 ≤ d) :
    ∃ u : temperedSubring hMul,
      (⟨1 - PowerSeries.X ^ d, by
        have hXpow : ∀ k : ℕ, IsTempered (PowerSeries.X ^ k) := by
          intro k
          induction k with
          | zero => simpa using isTempered_one
          | succ m ih =>
            rw [pow_succ]
            exact hMul.mul_closed _ _ ih isTempered_X
        exact isTempered_add isTempered_one (isTempered_neg (hXpow d))⟩ : temperedSubring hMul) * u = 1 := by
  obtain ⟨g, hg, hfg⟩ := hCyc.one_sub_X_pow_unit d hd
  refine ⟨⟨g, hg⟩, ?_⟩
  apply Subtype.ext
  exact hfg

/-- Unified Global Closed-Point Theorem on `ℤ[[q]]_temp`:
all finite primes `p` (`q = p ↦ ℤ_p`), all real bases `m ≥ 2` (`q = 1/m ↦ ℝ`), and all mod-`p`
fibers `(ZMod p)⟦X⟧` sit simultaneously on `ℤ[[q]]_temp` with pairwise comaximal ideals. -/
theorem global_gaseous_closed_points_summary
    (hArch : ArchimedeanKernelInput)
    (hPadic : PadicKernelInput)
    (hModP : ModPFiberInput)
    (hComax : CrossPlaceComaximalInput)
    (p m : ℕ) [hp : Fact p.Prime] (hm : 2 ≤ m) :
    (∀ x : ℝ, ∃ f : PowerSeries ℤ, IsTempered f ∧
      (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * ((m : ℝ) ^ n)⁻¹) = x) ∧
    (∀ y : ℤ_[p], ∃ f : PowerSeries ℤ, IsTempered f ∧
      (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℤ_[p]) * (p : ℤ_[p]) ^ n) = y) ∧
    (∀ h : PowerSeries (ZMod p), ∃ f : PowerSeries ℤ, IsTempered f ∧
      ∀ n : ℕ, ((PowerSeries.coeff n f : ℤ) : ZMod p) = PowerSeries.coeff n h) ∧
    (∃ u v : PowerSeries ℤ, IsTempered u ∧ IsTempered v ∧
      u * (PowerSeries.X - (p : PowerSeries ℤ)) + v * (1 - (m : PowerSeries ℤ) * PowerSeries.X) = 1) :=
  ⟨hArch.eval_surj m hm, hPadic.eval_surj p, hModP.surj p, hComax.prime_real_comaximal p m hp.out hm⟩

/-- Applying Clausen Theorem 2.6 directly to Mathlib's internally projective null-sequence module
`P = R[ℕ∪{∞}]` and any gaseous shift endomorphism `φ : P ⟶ P`. -/
theorem freeNullSeq_endoLocal_kernel_cokernel
    (hGas : LightGaseousClosureInput) (R : Type) [CommRing R]
    (φ : freeNullSeqMod R ⟶ freeNullSeqMod R)
    {M N : LightCondMod R} (f : M ⟶ N)
    (hM : IsEndoLocal φ M) (hN : IsEndoLocal φ N) :
    IsEndoLocal φ (CategoryTheory.Limits.kernel f) ∧
    IsEndoLocal φ (CategoryTheory.Limits.cokernel f) := by
  have : CategoryTheory.InternallyProjective (freeNullSeqMod R) :=
    internallyProjective_freeNullSeqMod R
  exact hGas.closed_under_kernel_cokernel R φ f hM hN

/-- Wave-2 Assembly (Layer 1): From `ℤ` being light solid + limit closure, ANY small diagram of
light solid modules (in particular `∏_{n : ℕ} ℤ` and `ℤ_p = lim_k ℤ/p^kℤ`) has a light solid limit. -/
theorem lightSolid_limit
    (hLim : EndoLocalLimitsExtInput) (R : Type) [CommRing R]
    (J : Type) [CategoryTheory.SmallCategory J] (F : J ⥤ LightCondMod R)
    [CategoryTheory.Limits.HasLimit F]
    (hF : ∀ j : J, IsLightSolid (F.obj j)) :
    IsLightSolid (CategoryTheory.Limits.limit F) :=
  hLim.closed_under_limits R (nullSeqSolidOp R) J F hF

/-- Wave-2 Assembly (Layer 1): From `P_R` internal projectivity + extension closure, the light
solid subcategory of `LightCondMod R` is closed under short exact sequence extensions. -/
theorem lightSolid_extension
    (hSplit : NullSeqDirectSummandInput) (hExt : EndoLocalLimitsExtInput)
    (R : Type) [CommRing R] (S : CategoryTheory.ShortComplex (LightCondMod R))
    (hS : S.ShortExact) (h₁ : IsLightSolid S.X₁) (h₃ : IsLightSolid S.X₃) :
    IsLightSolid S.X₂ := by
  have : CategoryTheory.InternallyProjective (nullSeqQuotientMod R) :=
    hSplit.internallyProjective_quot R
  exact hExt.closed_under_extensions R (nullSeqSolidOp R) S hS h₁ h₃

/-- Wave-2 Assembly (Layer 1): The countable product `∏_{n : ℕ} ℤ` in `LightCondAb` is light solid. -/
theorem countable_prod_int_isLightSolid
    (hInt : IntLightSolidInput) (hLim : EndoLocalLimitsExtInput) :
    IsLightSolid (CategoryTheory.Limits.limit
      (CategoryTheory.Discrete.functor (fun _ : ℕ => CategoryTheory.MonoidalCategory.tensorUnit LightCondAb))) := by
  apply lightSolid_limit hLim ℤ (CategoryTheory.Discrete ℕ)
  intro j
  exact hInt.int_isLightSolid

end CondensedAnalytic
