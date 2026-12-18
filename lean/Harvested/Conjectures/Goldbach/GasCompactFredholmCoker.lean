import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Topology.Algebra.Module.Complement
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.MetricSpace.Sequences

open scoped Topology
open Filter

namespace Conjectures.Goldbach

set_option maxHeartbeats 2000000 in
private lemma compact_ker_one_sub_finiteDimensional
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hT : IsCompactOperator T) :
    FiniteDimensional ℝ (LinearMap.ker (ContinuousLinearMap.id ℝ E - T).toLinearMap) := by
  let S : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - T
  let K : Submodule ℝ E := LinearMap.ker S.toLinearMap
  have hKclosed : IsClosed (K : Set E) := S.isClosed_ker
  have hTK : ∀ x ∈ K, T x ∈ K := by
    intro x hx
    have hx0 : S x = 0 := hx
    have hxT : T x = x := by
      have hsub : x - T x = 0 := by simpa [S] using hx0
      exact (sub_eq_zero.mp hsub).symm
    show S (T x) = 0
    rw [hxT]
    exact hx0
  let Tk : K →L[ℝ] K := (T.comp K.subtypeL).codRestrict K (fun x => hTK x x.2)
  have hTk : IsCompactOperator Tk := by
    have h1 : IsCompactOperator (T.comp K.subtypeL) := hT.comp_clm K.subtypeL
    exact h1.codRestrict (fun x => hTK x x.2) hKclosed
  have hid : Tk = ContinuousLinearMap.id ℝ K := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    show T x = x
    have hx0 : S x = 0 := x.2
    have hsub : x - T x = 0 := by simpa [S] using hx0
    exact (sub_eq_zero.mp hsub).symm
  have hcomp : IsCompactOperator (ContinuousLinearMap.id ℝ K) := by
    rw [← hid]
    exact hTk
  exact FiniteDimensional.of_isCompactOperator_id hcomp

set_option maxHeartbeats 2000000 in
private lemma compact_range_one_sub_data
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hT : IsCompactOperator T) :
    ∃ (q : Submodule ℝ E) (c : ℝ), 0 < c ∧ IsClosed (q : Set E) ∧
      (∀ x ∈ q, ContinuousLinearMap.id ℝ E x - T x = 0 → x = 0) ∧
      (∀ x ∈ q, c * ‖x‖ ≤ ‖ContinuousLinearMap.id ℝ E x - T x‖) ∧
      (∀ x : E, ∃ k w : E, ContinuousLinearMap.id ℝ E k - T k = 0 ∧ w ∈ q ∧ k + w = x) := by
  let S : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - T
  let K : Submodule ℝ E := LinearMap.ker S.toLinearMap
  have hKfin : FiniteDimensional ℝ K := compact_ker_one_sub_finiteDimensional E T hT
  have hKc : K.ClosedComplemented := Submodule.ClosedComplemented.of_finiteDimensional K
  let q : Submodule ℝ E := hKc.complement
  have hcompl : IsCompl K q := hKc.isCompl_complement
  have hqclosed : IsClosed (q : Set E) := hKc.isClosed_complement
  have hSinj : ∀ x ∈ q, S x = 0 → x = 0 := by
    intro x hxq hx0
    have hxK : x ∈ K := hx0
    have hxbot : x ∈ K ⊓ q := ⟨hxK, hxq⟩
    rw [hcompl.disjoint.eq_bot] at hxbot
    simpa using hxbot
  have hbelow : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ q, c * ‖x‖ ≤ ‖S x‖ := by
    by_contra h
    push_neg at h
    choose x hxq hxbd using fun n : ℕ => h (1 / (n + 1 : ℝ)) (by positivity)
    have hxne : ∀ n, x n ≠ 0 := by
      intro n hzero
      have hthis := hxbd n
      have hS0 : S 0 = 0 := by simp [S]
      rw [hzero, hS0, norm_zero, mul_zero] at hthis
      exact lt_irrefl (0 : ℝ) hthis
    let y : ℕ → E := fun n => (‖x n‖)⁻¹ • x n
    have hyq : ∀ n, y n ∈ q := fun n => q.smul_mem _ (hxq n)
    have hynorm : ∀ n, ‖y n‖ = 1 := by
      intro n
      simp [y, norm_smul, hxne n]
    have hyS : ∀ n, ‖S (y n)‖ ≤ 1 / (n + 1 : ℝ) := by
      intro n
      have hval : ‖S (y n)‖ = (‖x n‖)⁻¹ * ‖S (x n)‖ := by
        simp [y, norm_smul]
      rw [hval]
      have hle : (‖x n‖)⁻¹ * ‖S (x n)‖ ≤ (‖x n‖)⁻¹ * ((1 / (n + 1 : ℝ)) * ‖x n‖) := by
        apply mul_le_mul_of_nonneg_left (hxbd n).le (by positivity)
      have hne : ‖x n‖ ≠ 0 := norm_ne_zero_iff.mpr (hxne n)
      have heq : (‖x n‖)⁻¹ * ((1 / (n + 1 : ℝ)) * ‖x n‖) = 1 / (n + 1 : ℝ) := by
        calc (‖x n‖)⁻¹ * ((1 / (n + 1 : ℝ)) * ‖x n‖)
            = (1 / (n + 1 : ℝ)) * ((‖x n‖)⁻¹ * ‖x n‖) := by ring
          _ = (1 / (n + 1 : ℝ)) * 1 := by rw [inv_mul_cancel₀ hne]
          _ = 1 / (n + 1 : ℝ) := by ring
      linarith [hle, heq.le, heq.ge]
    obtain ⟨Kc, hKc, hKc'⟩ := hT.image_closedBall_subset_compact (2 : ℝ)
    have hmem : ∀ n, T (y n) ∈ Kc := by
      intro n
      apply hKc'
      refine ⟨y n, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, hynorm n]
      norm_num
    obtain ⟨z, hzKc, φ, hφ, hφz⟩ := hKc.tendsto_subseq (x := fun n => T (y n)) (fun n => hmem n)
    have hφz' : Tendsto (fun n => T (y (φ n))) atTop (𝓝 z) := hφz
    have hSlim : Tendsto (fun n => S (y (φ n))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => hyS (φ n)) ?_
      have hlim : Tendsto (fun n : ℕ => 1 / (φ n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      simpa using hlim
    have hylim : Tendsto (fun n => y (φ n)) atTop (𝓝 z) := by
      have hfun : (fun n => y (φ n)) = fun n => T (y (φ n)) + S (y (φ n)) := by
        funext n
        simp [S]
      rw [hfun]
      simpa using hφz'.add hSlim
    have hzq : z ∈ q := hqclosed.mem_of_tendsto hylim (Eventually.of_forall (fun n => hyq (φ n)))
    have hSz : S z = 0 := by
      have hcont : Tendsto (fun n => S (y (φ n))) atTop (𝓝 (S z)) :=
        (S.continuous.tendsto z).comp hylim
      exact tendsto_nhds_unique hcont hSlim
    have hz0 : z = 0 := hSinj z hzq hSz
    have hznorm : ‖z‖ = 1 := by
      have hnormlim := hylim.norm
      have hone : (1 : ℝ) = ‖z‖ := by simpa [hynorm] using hnormlim
      exact hone.symm
    rw [hz0, norm_zero] at hznorm
    norm_num at hznorm
  obtain ⟨c, hc, hcb⟩ := hbelow
  have hdecomp : ∀ x : E, ∃ k w : E, S k = 0 ∧ w ∈ q ∧ k + w = x := by
    intro x
    have hx : x ∈ K ⊔ q := by
      rw [hcompl.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨k, hk, w, hw, hkw⟩ := Submodule.mem_sup.mp hx
    exact ⟨k, w, hk, hw, hkw⟩
  exact ⟨q, c, hc, hqclosed, hSinj, hcb, hdecomp⟩

set_option maxHeartbeats 2000000 in
private lemma compact_range_one_sub_closed
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hT : IsCompactOperator T) :
    IsClosed (Set.range (ContinuousLinearMap.id ℝ E - T)) := by
  let S : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - T
  obtain ⟨q, c, hc, hqclosed, hSinj, hcb, hdecomp⟩ := compact_range_one_sub_data E T hT
  have hSqclosed : IsClosed (S '' (q : Set E)) := by
    apply IsSeqClosed.isClosed
    intro x p hx hlim
    choose z hzq hzx using hx
    have hzcauchy : CauchySeq z := by
      rw [Metric.cauchySeq_iff]
      intro eps heps
      have hepsc : 0 < eps * c := mul_pos heps hc
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (eps * c) hepsc
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 : c * ‖z m - z n‖ ≤ ‖S (z m - z n)‖ :=
        hcb (z m - z n) (q.sub_mem (hzq m) (hzq n))
      have h2 : ‖S (z m - z n)‖ = dist (x m) (x n) := by
        rw [map_sub, hzx m, hzx n, dist_eq_norm]
      have h3 : dist (x m) (x n) < eps * c := hN m hm n hn
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (z m - z n), h1, h3, h2.le, h2.ge]
    obtain ⟨z0, hz0⟩ := cauchySeq_tendsto_of_complete hzcauchy
    have hz0q : z0 ∈ q := hqclosed.mem_of_tendsto hz0 (Eventually.of_forall hzq)
    have hSlim : Tendsto (fun n => S (z n)) atTop (𝓝 (S z0)) :=
      (S.continuous.tendsto z0).comp hz0
    have hxlim : Tendsto (fun n => S (z n)) atTop (𝓝 p) := by
      have hfun : (fun n => S (z n)) = x := funext hzx
      rw [hfun]
      exact hlim
    exact ⟨z0, hz0q, tendsto_nhds_unique hSlim hxlim⟩
  have hrange : Set.range S = S '' (q : Set E) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨k, w, hk, hw, hkw⟩ := hdecomp x
      refine ⟨w, hw, ?_⟩
      have hkS : S k = 0 := by simpa [S] using hk
      rw [← hkw]
      rw [map_add]
      rw [hkS, zero_add]
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, rfl⟩
  rw [hrange]
  exact hSqclosed

set_option maxHeartbeats 2000000 in
theorem GasCompactFredholmCoker : (by
    classical
    exact ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] E), IsCompactOperator T → FiniteDimensional ℝ (E ⧸ LinearMap.range (ContinuousLinearMap.id ℝ E - T).toLinearMap)) := by
  intro E _ _ _ T hT
  let S : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - T
  let Y : Submodule ℝ E := LinearMap.range S.toLinearMap
  have hYclosed : IsClosed (Y : Set E) := compact_range_one_sub_closed E T hT
  haveI : IsClosed (Y : Set E) := hYclosed
  let π : E →L[ℝ] (E ⧸ Y) := Y.mkQ.mkContinuous 1 (by
    intro x
    simpa [Submodule.mkQ_apply] using Submodule.Quotient.norm_mk_le (S := Y) x)
  have hπmk : ∀ x : E, π x = Submodule.Quotient.mk x := by
    intro x
    simp [π, Submodule.mkQ_apply]
  have hπT : (fun x : E => π (T x)) = (fun x : E => π x) := by
    funext x
    have hx : π (x - T x) = 0 := by
      rw [hπmk]
      exact (Submodule.Quotient.mk_eq_zero Y).mpr ⟨x, rfl⟩
    have hsub : π x - π (T x) = 0 := by
      simpa [map_sub] using hx
    exact (sub_eq_zero.mp hsub).symm
  have hπcompact : IsCompactOperator (π : E → E ⧸ Y) := by
    have h := hT.clm_comp π
    have h' : IsCompactOperator (fun x : E => π (T x)) := by
      simpa [Function.comp_def] using h
    rwa [hπT] at h'
  obtain ⟨K, hKcompact, hKsub⟩ := hπcompact.image_closedBall_subset_compact (1 : ℝ)
  have himg_sub : π '' Metric.closedBall (0 : E) 1 ⊆ Metric.closedBall (0 : E ⧸ Y) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    exact (Submodule.Quotient.norm_mk_le (S := Y) x).trans hx
  have hclosure_sub : closure (π '' Metric.closedBall (0 : E) 1) ⊆ Metric.closedBall (0 : E ⧸ Y) 1 := by
    apply closure_minimal himg_sub Metric.isClosed_closedBall
  have hball_closure : Metric.closedBall (0 : E ⧸ Y) 1 ⊆ closure (π '' Metric.closedBall (0 : E) 1) := by
    intro q hq
    rw [Metric.mem_closedBall, dist_zero_right] at hq
    rw [Metric.mem_closure_iff]
    intro eps heps
    have hpos : 0 < 1 + eps := by linarith
    obtain ⟨m, hmπ, hmnorm⟩ := Submodule.Quotient.norm_mk_lt (S := Y) q heps
    refine ⟨π ((1 + eps)⁻¹ • m), ⟨(1 + eps)⁻¹ • m, ?_, rfl⟩, ?_⟩
    · have hm_lt : ‖m‖ < 1 + eps := by linarith
      have hlt : (1 + eps)⁻¹ * ‖m‖ < (1 + eps)⁻¹ * (1 + eps) :=
        mul_lt_mul_of_pos_left hm_lt (by positivity)
      have hcancel : (1 + eps)⁻¹ * (1 + eps) = 1 := inv_mul_cancel₀ hpos.ne'
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      rw [hcancel] at hlt
      exact hlt.le
    · have hπm : π m = q := by
        rw [hπmk]
        exact hmπ
      have hsmul : π ((1 + eps)⁻¹ • m) = (1 + eps)⁻¹ • q := by
        rw [map_smul, hπm]
      rw [hsmul, dist_eq_norm]
      have hfac : q - (1 + eps)⁻¹ • q = (1 - (1 + eps)⁻¹) • q := by
        rw [sub_smul, one_smul]
      have hcoef : 1 - (1 + eps)⁻¹ = eps / (1 + eps) := by
        field_simp
        ring
      rw [hfac, hcoef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hle : eps / (1 + eps) * ‖q‖ ≤ eps / (1 + eps) * 1 := by
        apply mul_le_mul_of_nonneg_left hq (by positivity)
      have hlt : eps / (1 + eps) * 1 < eps := by
        rw [div_mul_eq_mul_div]
        rw [div_lt_iff₀ hpos]
        nlinarith
      linarith
  have hKclosed : IsClosed K := hKcompact.isClosed
  have hclosureK : closure (π '' Metric.closedBall (0 : E) 1) ⊆ K := by
    apply closure_minimal hKsub hKclosed
  have hball_sub : Metric.closedBall (0 : E ⧸ Y) 1 ⊆ K := hball_closure.trans hclosureK
  have hballcompact : IsCompact (Metric.closedBall (0 : E ⧸ Y) 1) :=
    hKcompact.of_isClosed_subset Metric.isClosed_closedBall hball_sub
  exact FiniteDimensional.of_isCompact_closedBall (𝕜 := ℝ) (V := E ⧸ Y) zero_lt_one hballcompact

end Conjectures.Goldbach
