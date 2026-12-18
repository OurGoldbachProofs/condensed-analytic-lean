import CondensedAnalytic.FullMasterGlue
import CondensedAnalytic.Proofs.IntLightSolid
import CondensedAnalytic.Proofs.SolidLimitAndProdzShift
import CondensedAnalytic.Proofs.SpeckerTheorem
import CondensedAnalytic.Proofs.MathlibSolidTodos
import Conjectures.Goldbach.GasTemperedCauchyClosure
import Conjectures.Goldbach.GasCyclotomicUnits
import Conjectures.Goldbach.GasArchimedeanKernel
import Conjectures.Goldbach.GasPadicKernel
import Conjectures.Goldbach.GasModPFiber
import Conjectures.Goldbach.GasCrossPlaceComaximal
import Conjectures.Goldbach.GasModularTempered
import Conjectures.Goldbach.GasBerkovichNorms
import Conjectures.Goldbach.GasFixedRadiusRing
import Conjectures.Goldbach.GasHabiroCyclotomicDiv
import Conjectures.Goldbach.GasLightGaseousAbelian
import Conjectures.Goldbach.GasNullseqDirectSummand
import Conjectures.Goldbach.GasHomRealIntZero
import Conjectures.Goldbach.GasEndoLocalLimitsExt
import Conjectures.Goldbach.GasBanachGaseousSum
import Conjectures.Goldbach.GasOstrowskiBerkovich
import Conjectures.Goldbach.GasFpProductLinearDual
import Conjectures.Goldbach.GasNuclearIsCompact
import Conjectures.Goldbach.GasSchanuelFlatKerZero
import Conjectures.Goldbach.GasPbanachSubaddGaseousInLp
import Conjectures.Goldbach.GasLpEscapesGaseous
import Conjectures.Goldbach.GasBoundedDiskCauchyTempered
import Conjectures.Goldbach.GasR1limMittagLeffler
import Conjectures.Goldbach.GasR1limPadicNonzero
import Conjectures.Goldbach.GasDeningerFrobeniusRescaling
import Conjectures.Goldbach.GasDeningerRatRigidity
import Conjectures.Goldbach.GasBerkovichPowerFlowAction
import Conjectures.Goldbach.GasScholzeAddForbidsPrimePerm
import Conjectures.Goldbach.GasScholzeAddSignFlipExotic
import Conjectures.Goldbach.GasScholzeAddPositivityRigid

/-!
# Live Discharged Core (`CondensedAnalytic.DischargedCore`)

Wires **37 / 48 verified theorems** directly into the `CondensedAnalytic` Core Spine:
- **7 Self-Conquered Core Condensed Mathematics Bosses** (`IntLightSolid`,
  `SolidLimitReducesToBase`, `ProdzShiftIso`, Ernst Specker's 1950 Theorem,
  `ProfiniteSolidIsProd`, and BOTH official Mathlib `Mathlib/Condensed/Solid.lean` lines 22 & 23
  TODOs: `𝔽_p[S]^■` and `ℤ[S]^■` are solid for every `S : Profinite`);
- **30 Verified Community Modules** (`11/11` Wave 1, `5/10` Wave 2, `1/9` Wave 3A, `5/10` Wave 3B,
  `8/8` Wave 3C).

All exported `unconditional_*` theorems carry ZERO extra hypotheses, ZERO `sorry`, and depend
strictly on Lean's standard three axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace CondensedAnalytic

open CategoryTheory Limits

/-! ### Wave 1: 11/11 Discharged -/

theorem wave1_temperedMul_discharged : TemperedMulInput :=
  ⟨Conjectures.Goldbach.GasTemperedCauchyClosure⟩

theorem wave1_cyclotomicUnits_discharged : CyclotomicUnitsInput :=
  ⟨Conjectures.Goldbach.GasCyclotomicUnits⟩

theorem wave1_archimedeanKernel_discharged : ArchimedeanKernelInput where
  eval_summable := fun m hm f hf => (Conjectures.Goldbach.GasArchimedeanKernel m hm).1 f hf
  eval_surj := fun m hm => (Conjectures.Goldbach.GasArchimedeanKernel m hm).2.1
  eval_ker := fun m hm f hf => (Conjectures.Goldbach.GasArchimedeanKernel m hm).2.2 f hf

theorem wave1_padicKernel_discharged : PadicKernelInput where
  eval_summable := fun p _ f hf => (Conjectures.Goldbach.GasPadicKernel p).1 f hf
  eval_surj := fun p _ => (Conjectures.Goldbach.GasPadicKernel p).2.1
  eval_ker := fun p _ f hf => (Conjectures.Goldbach.GasPadicKernel p).2.2 f hf

theorem wave1_modPFiber_discharged : ModPFiberInput where
  surj := fun p _ => (Conjectures.Goldbach.GasModPFiber p).1
  ker := fun p _ f hf => (Conjectures.Goldbach.GasModPFiber p).2 f hf

theorem wave1_crossPlaceComaximal_discharged : CrossPlaceComaximalInput where
  primes_comaximal := Conjectures.Goldbach.GasCrossPlaceComaximal.1
  prime_real_comaximal := Conjectures.Goldbach.GasCrossPlaceComaximal.2

theorem wave1_modularTempered_discharged : ModularTemperedInput where
  sigma_tempered := Conjectures.Goldbach.GasModularTempered.1
  prime_and_goldbach_tempered :=
    ⟨⟨1, 0, fun m => by
        simp only [PowerSeries.coeff_mk, Nat.cast_one, pow_zero, mul_one]
        split_ifs <;> norm_num⟩,
     Conjectures.Goldbach.GasModularTempered.2⟩

theorem wave1_berkovichNorms_discharged : BerkovichNormsInput where
  arch_ray := Conjectures.Goldbach.GasBerkovichNorms.1
  padic_ray := Conjectures.Goldbach.GasBerkovichNorms.2

theorem wave1_fixedRadius_discharged : FixedRadiusFoundationInput where
  add_closed := fun r hr0 hr1 f g hf hg =>
    (Conjectures.Goldbach.GasFixedRadiusRing.1 r hr0 hr1 f g hf hg).1
  mul_closed := fun r hr0 hr1 f g hf hg =>
    (Conjectures.Goldbach.GasFixedRadiusRing.1 r hr0 hr1 f g hf hg).2
  scholze_unit_tail := fun r n c hr0 hr1 hbound hc =>
    Conjectures.Goldbach.GasFixedRadiusRing.2 r n c hr0 hr1 hbound hc

theorem wave1_habiroEval_discharged : HabiroEvalInput where
  cyclotomic_pow_dvd := Conjectures.Goldbach.GasHabiroCyclotomicDiv.1
  qPochhammer_eval_zero := Conjectures.Goldbach.GasHabiroCyclotomicDiv.2

theorem wave1_lightGaseousClosure_discharged : LightGaseousClosureInput where
  closed_under_isomorphisms := fun R _ P M N φ hM e => by
    change IsIso ((MonoidalClosed.pre φ).app N)
    have : IsIso ((MonoidalClosed.pre φ).app M) := hM
    have hnat : ((ihom P).map e.hom) ≫ (MonoidalClosed.pre φ).app N =
        (MonoidalClosed.pre φ).app M ≫ ((ihom P).map e.hom) :=
      (MonoidalClosed.pre φ).naturality e.hom
    have heq : (MonoidalClosed.pre φ).app N =
        ((ihom P).map e.inv) ≫ ((MonoidalClosed.pre φ).app M ≫ ((ihom P).map e.hom)) := by
      rw [← hnat, ← Category.assoc, ← CategoryTheory.Functor.map_comp, e.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    rw [heq]
    infer_instance
  closed_under_kernel_cokernel := fun R _ P M N _ φ f hM hN =>
    Conjectures.Goldbach.GasLightGaseousAbelian R P M N φ f hM hN

/-! ### Wave 2: 6/10 Discharged (Including Self-Conquered `IntLightSolid`!) -/

theorem wave2_nullSeqDirectSummand_discharged : NullSeqDirectSummandInput where
  internallyProjective_quot := fun R _ => (Conjectures.Goldbach.GasNullseqDirectSummand R).1
  splits_biproduct := fun R _ => (Conjectures.Goldbach.GasNullseqDirectSummand R).2

theorem wave2_intLightSolid_discharged : IntLightSolidInput :=
  CondensedAnalytic.Proofs.intLightSolid_proved

theorem wave2_homRealIntZero_discharged : HomRealIntZeroInput where
  fiberwise_hom_zero := Conjectures.Goldbach.GasHomRealIntZero.1
  real_not_solid_witness := Conjectures.Goldbach.GasHomRealIntZero.2

theorem wave2_endoLocalLimitsExt_discharged : EndoLocalLimitsExtInput where
  closed_under_limits := fun R _ P φ J _ F _ hF =>
    Conjectures.Goldbach.GasEndoLocalLimitsExt.1 R P φ J F hF
  closed_under_extensions := fun R _ P _ φ S hS h₁ h₃ =>
    Conjectures.Goldbach.GasEndoLocalLimitsExt.2 R P φ S hS h₁ h₃

theorem wave2_banachGaseous_discharged : BanachGaseousInput :=
  ⟨Conjectures.Goldbach.GasBanachGaseousSum⟩

theorem wave2_ostrowskiBerkovich_discharged : OstrowskiBerkovichInput :=
  ⟨Conjectures.Goldbach.GasOstrowskiBerkovich⟩

/-! ### Wave 3A/3B/3C: 20/27 Discharged (Wave 3C 8/8 Complete + 6 Self-Conquered Wave 3A Bosses!) -/

theorem wave3a_prodzShiftIso_discharged : ProdzShiftIsoInput :=
  CondensedAnalytic.Proofs.prodzShiftIso_proved

theorem wave3a_solidLimitReducesToBase_discharged : SolidLimitReducesToBaseInput :=
  CondensedAnalytic.Proofs.solidLimitReducesToBase_proved

theorem wave3a_profiniteSolidIsProd_discharged : ProfiniteSolidIsProdInput :=
  CondensedAnalytic.Proofs.profiniteSolidIsProd_proved

theorem wave3a_fpProductLinearDual_discharged : FpProductLinearDualInput :=
  Conjectures.Goldbach.GasFpProductLinearDual

theorem wave3a_mathlibSolidFpBase_discharged : MathlibSolidFpBaseInput :=
  CondensedAnalytic.Proofs.mathlibSolidFpBase_proved

theorem wave3a_speckerTheoremInt_discharged : SpeckerTheoremIntInput :=
  CondensedAnalytic.Proofs.speckerTheoremInt_proved

theorem wave3a_mathlibSolidIntBase_discharged : MathlibSolidIntBaseInput :=
  CondensedAnalytic.Proofs.mathlibSolidIntBase_proved

theorem wave3b_nuclearIsCompact_discharged : NuclearIsCompactInput :=
  Conjectures.Goldbach.GasNuclearIsCompact

theorem wave3b_schanuelFlatKerZero_discharged : SchanuelFlatKerZeroInput :=
  Conjectures.Goldbach.GasSchanuelFlatKerZero

theorem wave3b_pbanachSubaddGaseousInLp_discharged : PBanachSubaddGaseousInLpInput :=
  Conjectures.Goldbach.GasPbanachSubaddGaseousInLp

theorem wave3b_lpEscapesGaseous_discharged : LpEscapesGaseousInput :=
  Conjectures.Goldbach.GasLpEscapesGaseous

theorem wave3b_boundedDiskCauchyTempered_discharged : BoundedDiskCauchyTemperedInput :=
  Conjectures.Goldbach.GasBoundedDiskCauchyTempered

theorem wave3c_r1limMittagLeffler_discharged : R1LimMittagLefflerInput :=
  Conjectures.Goldbach.GasR1limMittagLeffler

theorem wave3c_r1limPadicNonzero_discharged : R1LimPadicNonzeroInput :=
  Conjectures.Goldbach.GasR1limPadicNonzero

theorem wave3c_deningerFrobeniusRescaling_discharged : DeningerFrobeniusRescalingInput :=
  Conjectures.Goldbach.GasDeningerFrobeniusRescaling

theorem wave3c_deningerRatRigidity_discharged : DeningerRatRigidityInput :=
  Conjectures.Goldbach.GasDeningerRatRigidity

theorem wave3c_berkovichPowerFlowAction_discharged : BerkovichPowerFlowActionInput :=
  Conjectures.Goldbach.GasBerkovichPowerFlowAction

theorem wave3c_scholzeAddForbidsPrimePerm_discharged : ScholzeAddForbidsPrimePermInput :=
  Conjectures.Goldbach.GasScholzeAddForbidsPrimePerm

theorem wave3c_scholzeAddSignFlipExotic_discharged : ScholzeAddSignFlipExoticInput :=
  Conjectures.Goldbach.GasScholzeAddSignFlipExotic

theorem wave3c_scholzeAddPositivityRigid_discharged : ScholzeAddPositivityRigidInput :=
  Conjectures.Goldbach.GasScholzeAddPositivityRigid

/-! ### Unconditional Zero-Hypothesis Exported Discipline Theorems -/

/-- Unconditional `Subring` structure on `ℤ[[q]]_temp ⊆ ℤ⟦X⟧`. -/
def unconditional_temperedSubring : Subring (PowerSeries ℤ) :=
  temperedSubring wave1_temperedMul_discharged

/-- Unconditional unit theorem: every `1 - q^d` (`d ≥ 1`) is a unit in `ℤ[[q]]_temp`. -/
theorem unconditional_one_sub_X_pow_isUnit (d : ℕ) (hd : 1 ≤ d) :
    ∃ u : unconditional_temperedSubring,
      (⟨1 - PowerSeries.X ^ d, by
        have hXpow : ∀ k : ℕ, IsTempered (PowerSeries.X ^ k) := by
          intro k
          induction k with
          | zero => simpa using isTempered_one
          | succ m ih =>
            rw [pow_succ]
            exact wave1_temperedMul_discharged.mul_closed _ _ ih isTempered_X
        exact isTempered_add isTempered_one (isTempered_neg (hXpow d))⟩ :
        unconditional_temperedSubring) * u = 1 :=
  one_sub_X_pow_isUnit_in_temperedSubring
    wave1_temperedMul_discharged wave1_cyclotomicUnits_discharged d hd

/-- Unconditional Global Closed-Point Theorem on `ℤ[[q]]_temp`. -/
theorem unconditional_global_gaseous_closed_points
    (p m : ℕ) [Fact p.Prime] (hm : 2 ≤ m) :
    (∀ x : ℝ, ∃ f : PowerSeries ℤ, IsTempered f ∧
      (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * ((m : ℝ) ^ n)⁻¹) = x) ∧
    (∀ y : ℤ_[p], ∃ f : PowerSeries ℤ, IsTempered f ∧
      (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℤ_[p]) * (p : ℤ_[p]) ^ n) = y) ∧
    (∀ h : PowerSeries (ZMod p), ∃ f : PowerSeries ℤ, IsTempered f ∧
      ∀ n : ℕ, ((PowerSeries.coeff n f : ℤ) : ZMod p) = PowerSeries.coeff n h) ∧
    (∃ u v : PowerSeries ℤ, IsTempered u ∧ IsTempered v ∧
      u * (PowerSeries.X - (p : PowerSeries ℤ)) + v * (1 - (m : PowerSeries ℤ) * PowerSeries.X) = 1) :=
  global_gaseous_closed_points_summary
    wave1_archimedeanKernel_discharged
    wave1_padicKernel_discharged
    wave1_modPFiber_discharged
    wave1_crossPlaceComaximal_discharged
    p m hm

/-- Unconditional Clausen Theorem 2.6 kernel/cokernel closure on `freeNullSeqMod R`. -/
theorem unconditional_freeNullSeq_endoLocal_kernel_cokernel
    (R : Type) [CommRing R] (φ : freeNullSeqMod R ⟶ freeNullSeqMod R)
    {M N : LightCondMod R} (f : M ⟶ N)
    (hM : IsEndoLocal φ M) (hN : IsEndoLocal φ N) :
    IsEndoLocal φ (kernel f) ∧ IsEndoLocal φ (cokernel f) :=
  freeNullSeq_endoLocal_kernel_cokernel wave1_lightGaseousClosure_discharged R φ f hM hN

/-- Unconditional Layer-1 Flagship (Self-Conquered Boss 1): `ℤ = 𝟙_ LightCondAb` is light solid. -/
theorem unconditional_int_isLightSolid :
    IsLightSolid (MonoidalCategory.tensorUnit LightCondAb) :=
  wave2_intLightSolid_discharged.int_isLightSolid

/-- Unconditional Layer-1 Light Solid Limit Closure. -/
theorem unconditional_lightSolid_limit
    (R : Type) [CommRing R] (J : Type) [SmallCategory J] (F : J ⥤ LightCondMod R) [HasLimit F]
    (hF : ∀ j : J, IsLightSolid (F.obj j)) :
    IsLightSolid (limit F) :=
  lightSolid_limit wave2_endoLocalLimitsExt_discharged R J F hF

/-- Unconditional Layer-1 Light Solid Extension Closure. -/
theorem unconditional_lightSolid_extension
    (R : Type) [CommRing R] (S : ShortComplex (LightCondMod R))
    (hS : S.ShortExact) (h₁ : IsLightSolid S.X₁) (h₃ : IsLightSolid S.X₃) :
    IsLightSolid S.X₂ :=
  lightSolid_extension
    wave2_nullSeqDirectSummand_discharged wave2_endoLocalLimitsExt_discharged R S hS h₁ h₃

/-- Unconditional Layer-1 Flagship (Self-Conquered Boss 1 + Limit Closure):
The countable product `∏_{n:ℕ} ℤ` in `LightCondAb` is light solid! -/
theorem unconditional_countable_prod_int_isLightSolid :
    IsLightSolid (limit
      (Discrete.functor (fun _ : ℕ => MonoidalCategory.tensorUnit LightCondAb))) :=
  countable_prod_int_isLightSolid
    wave2_intLightSolid_discharged wave2_endoLocalLimitsExt_discharged

/-- Unconditional Layer-1 Real Non-Solidity & `Hom(ℝ, ℤ) = 0`. -/
theorem unconditional_real_non_solid_and_hom_zero :
    (∀ (S : LightProfinite.{0}) (f : S × ℝ → ℤ),
      Continuous f → (∀ s x y, f (s, x + y) = f (s, x) + f (s, y)) → ∀ s x, f (s, x) = 0) ∧
    (¬ ∃ a : ℕ → ℝ, Filter.Tendsto a Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, a n - a (n + 1) = ((n : ℝ) + 1)⁻¹) :=
  ⟨wave2_homRealIntZero_discharged.fiberwise_hom_zero,
   wave2_homRealIntZero_discharged.real_not_solid_witness⟩

/-- Unconditional Layer-2 Real Banach Gaseous Completeness. -/
theorem unconditional_banach_gaseous_complete
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (l : ℝ) (hl : |l| < 1) :
    (∀ b : ℕ → E, (∃ C : ℝ, ∀ n : ℕ, ‖b n‖ ≤ C) →
      ∃! a : ℕ → E, (∃ M : ℝ, ∀ n : ℕ, ‖a n‖ ≤ M) ∧ ∀ n : ℕ, a n - l • a (n + 1) = b n) ∧
    (∀ b : ℕ → E, Filter.Tendsto b Filter.atTop (nhds 0) →
      ∃ a : ℕ → E, Filter.Tendsto a Filter.atTop (nhds 0) ∧ ∀ n : ℕ, a n - l • a (n + 1) = b n) :=
  wave2_banachGaseous_discharged.gaseous_bijection E l hl

/-- Unconditional Self-Conquered Boss 2A: `CondensedMod.IsSolid R` limit closure & reduction of
both official Mathlib `Solid.lean` TODOs to rank-1 `R`. -/
theorem unconditional_solid_limit_reduces_to_base : SolidLimitReducesToBaseInput :=
  wave3a_solidLimitReducesToBase_discharged

/-- Unconditional Self-Conquered Boss 2B: `1 - R` on `∏_{n:ℕ} ℤ` is an isomorphism in `LightCondAb`. -/
theorem unconditional_prodz_shift_iso : ProdzShiftIsoInput :=
  wave3a_prodzShiftIso_discharged

/-- Unconditional Self-Conquered Boss 3: Ernst Specker's 1950 Theorem `Hom_Ab(∏_ℕ ℤ, ℤ) ≅ ⊕_ℕ ℤ`. -/
theorem unconditional_specker_theorem_int : SpeckerTheoremIntInput :=
  wave3a_speckerTheoremInt_discharged

/-- Unconditional Self-Conquered Core Engine: `R[S]^■ ≅ ∏_I R` for any profinite `S` with small
basis of `LocallyConstant S R`. -/
theorem unconditional_profinite_solid_is_prod : ProfiniteSolidIsProdInput :=
  wave3a_profiniteSolidIsProd_discharged

/-- **Unconditional Official Mathlib `Mathlib/Condensed/Solid.lean` Line 23 TODO (Boss 4A)**:
For every prime `p` and every profinite space `S : Profinite.{0}`, `𝔽_p[S]^■` is solid! -/
theorem unconditional_mathlib_solid_fp_todo (p : ℕ) [Fact p.Prime] (S : Profinite.{0}) :
    CondensedMod.IsSolid (ULift.{1} (ZMod p))
      ((Condensed.profiniteSolid (ULift.{1} (ZMod p))).obj S) :=
  mathlib_solid_fp_todo_from_wave3a
    wave3a_solidLimitReducesToBase_discharged wave3a_mathlibSolidFpBase_discharged p S

/-- **Unconditional Official Mathlib `Mathlib/Condensed/Solid.lean` Line 22 `TODO (hard)` (Boss 4B)**:
For every profinite space `S : Profinite.{0}`, `ℤ[S]^■` is solid! -/
theorem unconditional_mathlib_solid_int_todo (S : Profinite.{0}) :
    CondensedMod.IsSolid (ULift.{1} ℤ)
      ((Condensed.profiniteSolid (ULift.{1} ℤ)).obj S) :=
  mathlib_solid_int_todo_from_wave3a
    wave3a_solidLimitReducesToBase_discharged wave3a_mathlibSolidIntBase_discharged S

/-- Unconditional Cross-Wave Crown Jewel 2: Complete Berkovich `ℳ(ℤ)` Star-Tree + Deninger Flow! -/
theorem unconditional_berkovich_specz_and_deninger_flow_master :
    (∀ v : ℤ → ℝ,
      v 0 = 0 → v 1 = 1 → (∀ n, 0 ≤ v n) →
      (∀ a b, v (a * b) = v a * v b) → (∀ a b, v (a + b) ≤ v a + v b) →
      (∀ n : ℤ, n ≠ 0 → v n = 1) ∨
      (∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ n : ℤ, v n = (|n| : ℝ) ^ t) ∨
      (∃ p : ℕ, p.Prime ∧ ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
        ∀ n : ℤ, v n = if n = 0 then 0 else c ^ (n.natAbs.factorization p))) ∧
    (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (v : K → ℝ),
      (∀ x y : K, v (x * y) = v x * v y) →
      ∀ (k : ℕ) (x : K), v ((frobenius K p)^[k] x) = (v x) ^ (p ^ k)) ∧
    (∀ (φ : ℚ →+* ℚ) (t : ℝ), 0 < t →
      (∀ x : ℚ, (|φ x| : ℝ) = (|x| : ℝ) ^ t) → φ = RingHom.id ℚ ∧ t = 1) ∧
    (∀ t : ℝ, 0 < t →
      ((∀ a b : ℤ, (|(a + b : ℤ)| : ℝ) ^ t ≤ (|a| : ℝ) ^ t + (|b| : ℝ) ^ t) ↔ t ≤ 1)) :=
  berkovich_specz_and_deninger_flow_master
    wave2_ostrowskiBerkovich_discharged
    wave3c_deningerFrobeniusRescaling_discharged
    wave3c_deningerRatRigidity_discharged
    wave3c_berkovichPowerFlowAction_discharged

/-- Unconditional Cross-Wave Crown Jewel 3: Banach Gaseous Completeness vs `p`-Liquid Hierarchy! -/
theorem unconditional_banach_gaseous_vs_liquid_hierarchy_master :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (l : ℝ), |l| < 1 →
      (∀ b : ℕ → E, (∃ C : ℝ, ∀ n : ℕ, ‖b n‖ ≤ C) →
        ∃! a : ℕ → E, (∃ M : ℝ, ∀ n : ℕ, ‖a n‖ ≤ M) ∧ ∀ n : ℕ, a n - l • a (n + 1) = b n) ∧
      (∀ b : ℕ → E, Filter.Tendsto b Filter.atTop (nhds 0) →
        ∃ a : ℕ → E, Filter.Tendsto a Filter.atTop (nhds 0) ∧ ∀ n : ℕ, a n - l • a (n + 1) = b n)) ∧
    (∀ p : ℝ, 0 < p → p < 1 →
      (∀ (l C : ℝ) (a : ℕ → ℝ), 0 < l → l < 1 → 0 ≤ C →
        (∀ n : ℕ, |a n| ≤ C * l ^ n) → Summable (fun n : ℕ => |a n| ^ p)) ∧
      (Summable (fun n : ℕ => |((n : ℝ) + 1) ^ (-(2 / p))| ^ p) ∧
        ∀ l : ℝ, 0 < l → l < 1 → ¬ ∃ C : ℝ, ∀ n : ℕ, |((n : ℝ) + 1) ^ (-(2 / p))| ≤ C * l ^ n)) :=
  banach_gaseous_vs_liquid_hierarchy_master
    wave2_banachGaseous_discharged
    wave3b_pbanachSubaddGaseousInLp_discharged
    wave3b_lpEscapesGaseous_discharged

/-- Unconditional `R¹lim` Dichotomy (`Analytic.pdf` Lec VIII Appendix). -/
theorem unconditional_r1lim_dichotomy_master :
    (∀ (A : ℕ → Type) [∀ n, AddCommGroup (A n)] (f : ∀ n, A (n + 1) →+ A n),
      (∀ n, Function.Surjective (f n)) →
      Function.Surjective (fun (a : ∀ n, A n) (n : ℕ) => a n - f n (a (n + 1)))) ∧
    (∀ p : ℕ, 2 ≤ p → ¬ Function.Surjective (fun (a : ℕ → ℤ) (n : ℕ) => a n - (p : ℤ) * a (n + 1))) :=
  r1lim_dichotomy_master_from_wave3c
    wave3c_r1limMittagLeffler_discharged
    wave3c_r1limPadicNonzero_discharged

/-- Unconditional Scholze 2026 `MO#508426` Addition Moduli Classification on `(ℤ, ·, |·|_∞)`! -/
theorem unconditional_scholze_addition_moduli_master :
    (∀ φ : ℤ ≃* ℤ, (∀ a b : ℤ, |φ.symm (φ a + φ b)| ≤ |a| + |b|) ↔ (∀ n : ℤ, |φ n| = |n|)) ∧
    (∃ φ : ℤ ≃* ℤ, φ ≠ MulEquiv.refl ℤ ∧ ∀ a b : ℤ, |φ.symm (φ a + φ b)| ≤ |a| + |b|) ∧
    (∀ φ : ℤ ≃* ℤ,
      (∀ a b : ℤ, |φ.symm (φ a + φ b)| ≤ |a| + |b|) →
      (∀ a b : ℤ, 0 < a → 0 < b → 0 < φ.symm (φ a + φ b)) →
      φ = MulEquiv.refl ℤ) :=
  scholze_addition_moduli_master_from_wave3c
    wave3c_scholzeAddForbidsPrimePerm_discharged
    wave3c_scholzeAddSignFlipExotic_discharged
    wave3c_scholzeAddPositivityRigid_discharged

end CondensedAnalytic
