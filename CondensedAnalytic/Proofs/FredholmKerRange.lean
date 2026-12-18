/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CondensedAnalytic/DS
-/
import CondensedAnalytic.Wave3Assembly
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Module.RieszLemma
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Sequences

/-!
# Fredholm kernel/range for compact operators (Wave 3B Task 4b)

This module proves `L-goldbach-gas-compact-fredholm-ker-range`: for a compact operator
`T : E →L[ℝ] E` on a real Banach space `E`, the operator `S = 1 - T` has finite-dimensional
kernel and closed range.

Proof outline.
1. `K := ker S`. On `K` we have `T = 1`, so the restriction of `T` to `K` is compact and equals
   the identity; `FiniteDimensional.of_isCompactOperator_id` gives `FiniteDimensional ℝ K`.
2. `K` is closed, hence (Hahn–Banach) topologically complemented: choose `W` with `E = K ⊕ W`.
3. Every `x ∈ E` splits as `k + w` with `k ∈ K`, `w ∈ W`, and `S x = S w`. Hence
   `range S = range (S.domRestrict W)`.
4. `S.domRestrict W` is bounded below: otherwise a normalised sequence `wₙ` with `S wₙ → 0`
   gives `T wₙ = wₙ - S wₙ` bounded, and compactness of `T` yields a convergent subsequence
   whose limit lies in `K ⊓ W = ⊥` yet has norm `1`.
5. A bounded-below continuous linear map out of the complete space `W` is antilipschitz, hence
   has closed range (`AntilipschitzWith.isClosed_range`).

References: Clausen–Scholze, *Condensed Mathematics and Complex Geometry*, Prop. 9.11;
Mathlib `Analysis/Normed/Operator/Compact/FredholmAlternative.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace CondensedAnalytic.Proofs

open Module Set Filter Topology Metric

section Algebra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `K` and `W` are topological complements in `E`, every `x` splits as `k + w`. -/
lemma exists_eq_add_of_isTopCompl {K W : Submodule ℝ E} (h : Submodule.IsTopCompl K W) (x : E) :
    ∃ k ∈ K, ∃ w : W, k + (w : E) = x := by
  have hx : x ∈ K ⊔ W := h.isCompl.codisjoint.eq_top ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at hx
  obtain ⟨k, hk, w, hw, hkw⟩ := hx
  exact ⟨k, hk, ⟨w, hw⟩, hkw⟩

/-- If `T = 1 - S` on `ker S`, then `T` preserves `ker S`. -/
lemma mapsTo_ker_id_sub (T S : E →L[ℝ] E) (hS : S = ContinuousLinearMap.id ℝ E - T) :
    ∀ k ∈ S.ker, T.toLinearMap k ∈ S.ker := by
  intro k hk
  have hk0 : S k = 0 := hk
  have hk' : T k = k := by
    have h : k - T k = 0 := by
      rw [hS] at hk0
      simpa [sub_apply, ContinuousLinearMap.id_apply] using hk0
    exact (sub_eq_zero.mp h).symm
  show S (T k) = 0
  rw [hk']
  exact hk0

end Algebra

section Basic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a topological decomposition `E = K ⊕ W` with `K = ker S`, the range of `S` is the range of
its restriction to `W`. -/
lemma range_domRestrict_eq_range_of_ker_eq (S : E →L[ℝ] E)
    {K W : Submodule ℝ E} (hK : K = S.ker) (h : Submodule.IsTopCompl K W) :
    Set.range (S.domRestrict W) = Set.range S := by
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨(w : W).1, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨k, hk, w, hkw⟩ := exists_eq_add_of_isTopCompl h x
    have hk0 : S k = 0 := by
      have : k ∈ S.ker := by rw [← hK]; exact hk
      exact this
    refine ⟨w, ?_⟩
    rw [ContinuousLinearMap.domRestrict_apply]
    rw [← hkw, map_add, hk0, zero_add]

variable [CompleteSpace E]

omit [CompleteSpace E] in
/-- **Step 1**: `ker (1 - T)` is finite-dimensional for a compact `T`. -/
theorem compact_fredholm_ker_finiteDim (T : E →L[ℝ] E) (hT : IsCompactOperator T) :
    FiniteDimensional ℝ (LinearMap.ker (ContinuousLinearMap.id ℝ E - T).toLinearMap) := by
  have hTlin : IsCompactOperator (T : E → E) := hT
  have hmaps : ∀ k ∈ (ContinuousLinearMap.id ℝ E - T).ker,
      T.toLinearMap k ∈ (ContinuousLinearMap.id ℝ E - T).ker :=
    mapsTo_ker_id_sub T (ContinuousLinearMap.id ℝ E - T) rfl
  have hcompK : IsCompactOperator
      (T.toLinearMap.restrict hmaps) :=
    IsCompactOperator.restrict hTlin hmaps (ContinuousLinearMap.isClosed_ker _)
  have hid : ⇑(T.toLinearMap.restrict hmaps) =
      (id : (ContinuousLinearMap.id ℝ E - T).ker → (ContinuousLinearMap.id ℝ E - T).ker) := by
    funext k
    refine Subtype.ext ?_
    show T (k : E) = (k : E)
    have hk : ((k : E) - T (k : E)) = 0 := k.2
    exact (sub_eq_zero.mp hk).symm
  rw [hid] at hcompK
  exact FiniteDimensional.of_isCompactOperator_id hcompK

omit [CompleteSpace E] in
/-- **Step 2**: `ker (1 - T)` is topologically complemented for a compact `T`. -/
lemma exists_isTopCompl_ker (T : E →L[ℝ] E) (hT : IsCompactOperator T) :
    ∃ W : Submodule ℝ E, Submodule.IsTopCompl (ContinuousLinearMap.id ℝ E - T).ker W := by
  have hfin := compact_fredholm_ker_finiteDim T hT
  have := hfin
  exact (Submodule.ClosedComplemented.of_finiteDimensional
    (ContinuousLinearMap.id ℝ E - T).ker).exists_isTopCompl

omit [CompleteSpace E] in
/-- **Step 3**: `1 - T` restricted to a topological complement of its kernel is bounded below. -/
theorem exists_lower_bound_domRestrict (T S : E →L[ℝ] E)
    (hS : S = ContinuousLinearMap.id ℝ E - T) (hT : IsCompactOperator T)
    {K W : Submodule ℝ E} (hK : K = S.ker) (h : Submodule.IsTopCompl K W) :
    ∃ c > 0, ∀ w : W, c * ‖(w : E)‖ ≤ ‖(S.domRestrict W) w‖ := by
  by_contra! hc
  choose w hw using fun n : ℕ => hc (1 / ((n : ℝ) + 1)) (by positivity)
  have hwpos : ∀ n : ℕ, 0 < ‖((w n : W) : E)‖ := by
    intro n
    rcases eq_or_lt_of_le (norm_nonneg ((w n : W) : E)) with h0 | h0
    · exfalso
      have hlt := hw n
      rw [← h0, mul_zero] at hlt
      exact absurd hlt (not_lt.mpr (norm_nonneg _))
    · exact h0
  let u : ℕ → W := fun n => (‖((w n : W) : E)‖)⁻¹ • w n
  have hu_norm : ∀ n : ℕ, ‖((u n : W) : E)‖ = 1 := by
    intro n
    simp only [u, Submodule.coe_smul, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos (hwpos n)]
    exact inv_mul_cancel₀ (ne_of_gt (hwpos n))
  -- The `E`-valued sequence and its `S`-image.
  let x : ℕ → E := fun n => ((u n : W) : E)
  have hx_norm : ∀ n : ℕ, ‖x n‖ = 1 := fun n => hu_norm n
  have hSx : ∀ n : ℕ, ‖(S.domRestrict W) (u n)‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have hlin : (S.domRestrict W) (u n) =
        (‖((w n : W) : E)‖)⁻¹ • (S.domRestrict W) (w n) := by
      simp only [u, map_smul]
    rw [hlin, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hwpos n)]
    have hlt := hw n
    have hNN : (0 : ℝ) ≤ ‖((w n : W) : E)‖ := norm_nonneg _
    calc (‖((w n : W) : E)‖)⁻¹ * ‖(S.domRestrict W) (w n)‖
        ≤ (‖((w n : W) : E)‖)⁻¹ * (1 / ((n : ℝ) + 1) * ‖((w n : W) : E)‖) :=
          mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr hNN)
      _ = 1 / ((n : ℝ) + 1) := by
          rw [mul_left_comm, inv_mul_cancel₀ (ne_of_gt (hwpos n)), mul_one]
  -- `T xₙ` is bounded, hence has a convergent subsequence.
  have hTx_split : ∀ n : ℕ, T (x n) = x n - (S.domRestrict W) (u n) := by
    intro n
    have hpt : S (x n) = x n - T (x n) := by
      rw [hS]
      simp only [sub_apply, ContinuousLinearMap.id_apply]
    have hxS : (S.domRestrict W) (u n) = S (x n) :=
      ContinuousLinearMap.domRestrict_apply S W (u n)
    rw [hxS, hpt]
    abel
  obtain ⟨Kc, hKc, hKcsub⟩ := hT.image_closedBall_subset_compact (2 : ℝ)
  have hmem : ∀ n : ℕ, T (x n) ∈ Kc := by
    intro n
    refine hKcsub (Set.mem_image_of_mem T ?_)
    rw [mem_closedBall_zero_iff]
    have := hx_norm n
    linarith
  obtain ⟨y, -, φ, hφ, hφy⟩ := hKc.tendsto_subseq hmem
  -- The subsequence `S x (φ n)` still tends to `0`.
  have hslack : Tendsto (fun n : ℕ => (S.domRestrict W) (u (φ n))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    exact squeeze_zero_norm (fun n => hSx (φ n)) h0
  -- Therefore `x (φ n)` converges to `y`.
  have hx_tendsto : Tendsto (fun n : ℕ => x (φ n)) atTop (𝓝 y) := by
    have hsplit : (fun n : ℕ => x (φ n)) =
        fun n : ℕ => T (x (φ n)) + (id : E → E) ((S.domRestrict W) (u (φ n))) := by
      funext n
      have : T (x (φ n)) = x (φ n) - (S.domRestrict W) (u (φ n)) := hTx_split (φ n)
      rw [this]; simp
    rw [hsplit]
    have := hφy.add hslack
    simpa using this
  -- The limit has norm `1`, so it is nonzero.
  have hy_norm : ‖y‖ = 1 := by
    have h1 : Tendsto (fun n : ℕ => ‖x (φ n)‖) atTop (𝓝 ‖y‖) := hx_tendsto.norm
    have h2 : Tendsto (fun n : ℕ => ‖x (φ n)‖) atTop (𝓝 1) := by
      simp only [hx_norm]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hyne : y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hy_norm
    exact one_ne_zero hy_norm.symm
  -- The limit lies in the closed complement `W`.
  have hyW : y ∈ W :=
    IsClosed.mem_of_tendsto h.isClosed' hx_tendsto
      (Eventually.of_forall fun n => (u (φ n) : W).2)
  -- And `S y = 0`, so `y` also lies in `K`.
  have hSy : S y = 0 := by
    have hcont : Tendsto (fun n : ℕ => S (x (φ n))) atTop (𝓝 (S y)) :=
      S.continuous.tendsto y |>.comp hx_tendsto
    have heq : (fun n : ℕ => S (x (φ n))) = fun n : ℕ => (S.domRestrict W) (u (φ n)) := by
      funext n
      rw [ContinuousLinearMap.domRestrict_apply]
    rw [heq] at hcont
    exact tendsto_nhds_unique hcont hslack
  have hyK : y ∈ K := by
    rw [hK]
    exact hSy
  have hdisj : y ∈ K ⊓ W := ⟨hyK, hyW⟩
  have hbot : K ⊓ W = ⊥ := h.isCompl.disjoint.eq_bot
  rw [hbot] at hdisj
  exact hyne (Submodule.mem_bot ℝ |>.mp hdisj)

/-- **Step 4**: `range (1 - T)` is closed for a compact `T`. -/
theorem compact_fredholm_range_isClosed (T : E →L[ℝ] E) (hT : IsCompactOperator T) :
    IsClosed (Set.range (ContinuousLinearMap.id ℝ E - T)) := by
  obtain ⟨W, hW⟩ := exists_isTopCompl_ker T hT
  obtain ⟨c, hc, hbd⟩ :=
    exists_lower_bound_domRestrict T (ContinuousLinearMap.id ℝ E - T) rfl hT rfl hW
  have hclosedW : IsClosed (W : Set E) := hW.isClosed'
  have hcompW : CompleteSpace W := IsClosed.completeSpace_coe (hs := hclosedW)
  obtain ⟨K, hKanti⟩ := (antilipschitzWith_iff_exists_mul_le_norm
    (f := (ContinuousLinearMap.id ℝ E - T).domRestrict W)).mpr ⟨c, hc, hbd⟩
  have hanti : AntilipschitzWith K ((ContinuousLinearMap.id ℝ E - T).domRestrict W) := hKanti
  have hclosedRange : IsClosed
      (Set.range ((ContinuousLinearMap.id ℝ E - T).domRestrict W)) :=
    hanti.isClosed_range (ContinuousLinearMap.uniformContinuous _)
  rw [show Set.range (ContinuousLinearMap.id ℝ E - T) =
    Set.range ((ContinuousLinearMap.id ℝ E - T).domRestrict W) from
    (range_domRestrict_eq_range_of_ker_eq (ContinuousLinearMap.id ℝ E - T) rfl hW).symm]
  exact hclosedRange

/-- **Wave 3B Task 4b** (`L-goldbach-gas-compact-fredholm-ker-range`). -/
theorem compactFredholmKerRange_proved : CompactFredholmKerRangeInput :=
  fun _ _ _ _ T hT =>
    ⟨compact_fredholm_ker_finiteDim T hT, compact_fredholm_range_isClosed T hT⟩

end Basic

end CondensedAnalytic.Proofs
