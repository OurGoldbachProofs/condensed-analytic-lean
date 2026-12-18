/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CondensedAnalytic/DS
-/
import CondensedAnalytic.Proofs.FredholmKerRange
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Fredholm cokernel for compact operators (Wave 3B Task 4c)

This module proves `L-goldbach-gas-compact-fredholm-coker`: for a compact operator
`T : E →L[ℝ] E` on a real Banach space `E`, the quotient `E ⧸ range (1 - T)` is finite-dimensional.

Proof outline. The task 4b result gives that `R := range (1 - T)` is closed, so `E ⧸ R` is a
normed space. Suppose it were infinite-dimensional. Riesz's lemma then produces a sequence
`x̄ₙ` in `E ⧸ R` which is bounded and pairwise at distance at least `1`. Lifting each `x̄ₙ` to a
vector `xₙ` of norm at most `‖x̄ₙ‖ + 1`, the compactness of `T` gives a convergent subsequence of
`T xₙ`. But `x̄ₙ = T xₙ + R` because `(1 - T) xₙ ∈ R`, so `x̄ₙ` converges, contradicting the
pairwise separation.

References: Clausen–Scholze, *Condensed Mathematics and Complex Geometry*, Prop. 9.11;
Scholze, *Real Local Landlands*, Prop. VI.1.5.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

namespace CondensedAnalytic.Proofs

open Module Set Filter Topology Metric

section Basic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `x` and `T x` lie in the same coset of `range (1 - T)`, since `x - T x = (1 - T) x`. -/
lemma mk_range_eq_mk_range_comp (T : E →L[ℝ] E) (x : E) :
    Submodule.Quotient.mk (p := (ContinuousLinearMap.id ℝ E - T).range) x =
      Submodule.Quotient.mk (p := (ContinuousLinearMap.id ℝ E - T).range) (T x) := by
  have hmem : x - T x ∈ (ContinuousLinearMap.id ℝ E - T).range := by
    refine LinearMap.mem_range.mpr ⟨x, ?_⟩
    rw [ContinuousLinearMap.toLinearMap_sub]
    simp
  refine sub_eq_zero.mp ?_
  have hsub : Submodule.Quotient.mk (p := (ContinuousLinearMap.id ℝ E - T).range) x -
      Submodule.Quotient.mk (p := (ContinuousLinearMap.id ℝ E - T).range) (T x) =
      Submodule.Quotient.mk (p := (ContinuousLinearMap.id ℝ E - T).range) (x - T x) :=
    (map_sub (Submodule.mkQ _) x (T x)).symm
  rw [hsub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hmem

variable [CompleteSpace E]

/-- **Wave 3B Task 4c** (`L-goldbach-gas-compact-fredholm-coker`). -/
theorem compactFredholmCoker_proved (T : E →L[ℝ] E) (hT : IsCompactOperator T) :
    FiniteDimensional ℝ (E ⧸ LinearMap.range (ContinuousLinearMap.id ℝ E - T).toLinearMap) := by
  have hRclosed : IsClosed (Set.range (ContinuousLinearMap.id ℝ E - T)) :=
    compact_fredholm_range_isClosed T hT
  have hinst : IsClosed (((ContinuousLinearMap.id ℝ E - T).range : Submodule ℝ E) : Set E) :=
    hRclosed
  have := hinst
  by_contra hinf
  -- Riesz's lemma: a bounded sequence in the quotient at pairwise distance at least `1`.
  obtain ⟨R0, f, hR0, hf_bound, hf_sep⟩ := exists_seq_norm_le_one_le_norm_sub hinf
  -- Lift each `f n` to `E` with norm at most `R0 + 1`.
  have hlift : ∀ n : ℕ, ∃ m : E,
      Submodule.Quotient.mk (p := (ContinuousLinearMap.id ℝ E - T).range) m = f n ∧
        ‖m‖ ≤ R0 + 1 := by
    intro n
    obtain ⟨m, hm, hmn⟩ :=
      Submodule.Quotient.norm_mk_lt (S := (ContinuousLinearMap.id ℝ E - T).range) (f n)
        (show (0 : ℝ) < 1 by norm_num)
    refine ⟨m, hm, ?_⟩
    have h1 : ‖f n‖ ≤ R0 := hf_bound n
    linarith
  choose x hx_mk hx_bound using hlift
  -- Compactness: `T (x n)` has a convergent subsequence.
  obtain ⟨Kc, hKc, hKcsub⟩ := hT.image_closedBall_subset_compact (R0 + 1)
  have hmem : ∀ n : ℕ, T (x n) ∈ Kc := by
    intro n
    refine hKcsub (Set.mem_image_of_mem T ?_)
    rw [mem_closedBall_zero_iff]
    exact hx_bound n
  obtain ⟨y, -, φ, hφ, hφy⟩ := hKc.tendsto_subseq hmem
  -- Since `f (φ n) = mk (T (x (φ n)))`, the sequence `f (φ n)` converges.
  have hf_eq : ∀ n : ℕ, f (φ n) =
      Submodule.Quotient.mk (p := (ContinuousLinearMap.id ℝ E - T).range) (T (x (φ n))) := by
    intro n
    rw [← hx_mk (φ n)]
    exact mk_range_eq_mk_range_comp T (x (φ n))
  have hf_tendsto : Tendsto (fun n : ℕ => f (φ n)) atTop
      (𝓝 (Submodule.Quotient.mk (p := (ContinuousLinearMap.id ℝ E - T).range) y)) := by
    have hcont : Continuous
        (fun z : E => (Submodule.Quotient.mk (p := (ContinuousLinearMap.id ℝ E - T).range) z :
          E ⧸ (ContinuousLinearMap.id ℝ E - T).range)) :=
      continuous_quotient_mk'
    have hcomp : Tendsto
        (fun n : ℕ => Submodule.Quotient.mk (p := (ContinuousLinearMap.id ℝ E - T).range)
          (T (x (φ n)))) atTop
        (𝓝 (Submodule.Quotient.mk (p := (ContinuousLinearMap.id ℝ E - T).range) y)) :=
      hcont.tendsto y |>.comp hφy
    simpa only [hf_eq] using hcomp
  -- Pairwise separation at distance `1` contradicts convergence.
  have hsep : ∀ m n : ℕ, m ≠ n → 1 ≤ ‖f m - f n‖ := fun m n hmn => hf_sep hmn
  obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff'.mp hf_tendsto.cauchySeq) 1 (by norm_num)
  have h1 : ‖f (φ (N + 1)) - f (φ N)‖ < 1 := by
    have := hN (N + 1) (Nat.le_succ N)
    rwa [dist_eq_norm] at this
  have hne : φ (N + 1) ≠ φ N := hφ.injective.ne (by omega)
  exact absurd h1 (not_lt.mpr (hsep _ _ hne))

end Basic

/-- **Wave 3B Task 4c**, packaged form. -/
theorem compactFredholmCokerInput_proved : CompactFredholmCokerInput :=
  fun _ _ _ _ T hT => compactFredholmCoker_proved T hT

end CondensedAnalytic.Proofs
