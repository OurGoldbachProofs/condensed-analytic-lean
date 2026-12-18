/-
Copyright (c) 2026 Mortis Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CondensedAnalytic.Proofs.HabiroGluingAux
import CondensedAnalytic.Wave2Interfaces
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Div

/-!
# The exact `2`-adic gluing identity at `q = -1`

This file proves the `two_adic_gluing` field of
`CondensedAnalytic.Wave2Interfaces.HabiroCrossPrimeGluingInput`, as the standalone theorem
`CondensedAnalytic.Proofs.two_adic_gluing_holds`.

Write `f_n = c n * (q; q)_n`, `F_n = f_n ∘ (X ↦ X + 1)`, and
`γ_k = [X^k] (∑_{n ≤ k} F_n)`.  Because `X^n ∣ F_n` (`coeff_comp_eq_zero_of_lt`), the
coefficient `[X^k]F_n` vanishes for `k < n`, so the finite triangular double sum collapses:

`∑_{k<K} γ_k x^k = ∑_{n<K} (∑_{k<K} [X^k]F_n x^k)`.

Let `truncP (F_n) K = ∑_{k<K} C [X^k]F_n · X^k` be the degree-`<K` truncation.  Then
`X^K ∣ F_n - truncP (F_n) K`, so evaluating at `-2` and bounding the tail by the
ultrametric norm (`‖(-2)^K‖ = 2^{-K}`) gives

`‖F_n(-2) - eval₂ truncP F_n K‖ ≤ 2^{-K}`,

and summing the `K` terms `n < K` preserves this bound.  Since `F_n(-2) = f_n(-1)` is `0`
for `n ≥ 2` while `F_0(-2) = c₀(-1)` and `F_1(-2) = 2c₁(-1)`, the partial sums equal
`c₀(-1) + 2c₁(-1)` for all `K ≥ 2`, and `∑_k γ_k (-2)^k = c₀(-1) + 2c₁(-1)` follows by
`HasSum.unique`.

## Main results

* `CondensedAnalytic.Proofs.two_adic_gluing_holds`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace CondensedAnalytic.Proofs

open Polynomial Finset
open scoped BigOperators

/-- The Habiro auxiliary polynomial `F_n = (c n * (q; q)_n) ∘ (X ↦ X + 1)`. -/
noncomputable def habiroF (c : ℕ → Polynomial ℤ) (n : ℕ) : Polynomial ℤ :=
  (c n * qPochhammer n).comp (X + 1)

/-- The gluing coefficient `γ_k = [X^k] (∑_{n ≤ k} F_n)`. -/
noncomputable def habiroGamma (c : ℕ → Polynomial ℤ) (k : ℕ) : ℤ :=
  (∑ n ∈ Finset.range (k + 1), habiroF c n).coeff k

/-- The degree-`< K` truncation `∑_{k<K} C [X^k]p · X^k`. -/
noncomputable def truncP (p : Polynomial ℤ) (K : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range K, C (p.coeff k) * X ^ k

/-! ### Elementary facts about `F_n` and `γ_k` -/

/-- Each `F_n` has vanishing `k`-th coefficient for `k < n`. -/
theorem habiroF_coeff_eq_zero {c : ℕ → Polynomial ℤ} {n k : ℕ} (h : k < n) :
    (habiroF c n).coeff k = 0 :=
  coeff_comp_eq_zero_of_lt (c n) h

/-- The coefficient of the truncation below degree `K` agrees with the original. -/
theorem coeff_truncP_of_lt (p : Polynomial ℤ) {K k : ℕ} (h : k < K) :
    (truncP p K).coeff k = p.coeff k := by
  unfold truncP
  rw [coeff_finset_sum, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro hk; exact absurd h (by rwa [Finset.mem_range] at hk)

/-- The truncation has vanishing coefficients from degree `K` onwards. -/
theorem coeff_truncP_of_le (p : Polynomial ℤ) {K k : ℕ} (h : K ≤ k) :
    (truncP p K).coeff k = 0 := by
  unfold truncP
  rw [coeff_finset_sum, Finset.sum_eq_zero]
  intro b hb
  rw [Finset.mem_range] at hb
  simp [show k ≠ b by omega]

/-- `X^K` divides `p - truncP p K`. -/
theorem X_pow_dvd_sub_truncP (p : Polynomial ℤ) (K : ℕ) :
    X ^ K ∣ p - truncP p K := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, coeff_truncP_of_lt p hd, sub_self]

/-- Evaluating the truncation at `-2` in `ℤ_[2]`. -/
theorem eval₂_truncP (p : Polynomial ℤ) (K : ℕ) :
    Polynomial.eval₂ (Int.castRingHom ℤ_[2]) (-2 : ℤ_[2]) (truncP p K) =
      ∑ k ∈ Finset.range K, ((p.coeff k : ℤ) : ℤ_[2]) * (-2 : ℤ_[2]) ^ k := by
  unfold truncP
  induction K with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.eval₂_add, ih,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
      rfl

/-- The norm of `(-2)^K` in `ℤ_[2]` is `2^{-K}`. -/
theorem norm_neg_two_pow (K : ℕ) : ‖(-2 : ℤ_[2]) ^ K‖ = (2 : ℝ) ^ (-(K : ℤ)) := by
  rw [norm_pow]
  have h2 : ‖(-2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
    rw [PadicInt.norm_def, show ((↑(-2 : ℤ_[2])) : ℚ_[2]) = (-2 : ℚ_[2]) by norm_cast]
    rw [show (-2 : ℚ_[2]) = -(2 : ℚ_[2]) by norm_num, norm_neg]
    exact Padic.norm_p
  rw [h2, inv_pow, ← zpow_natCast, ← zpow_neg]

/-- The tail `p - truncP p K`, evaluated at `-2`, has norm at most `2^{-K}`. -/
theorem norm_eval₂_sub_truncP (p : Polynomial ℤ) (K : ℕ) :
    ‖Polynomial.eval₂ (Int.castRingHom ℤ_[2]) (-2 : ℤ_[2]) (p - truncP p K)‖
      ≤ (2 : ℝ) ^ (-(K : ℤ)) := by
  obtain ⟨q, hq⟩ := X_pow_dvd_sub_truncP p K
  rw [hq, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, norm_mul,
    norm_neg_two_pow]
  calc (2 : ℝ) ^ (-(K : ℤ)) * ‖Polynomial.eval₂ (Int.castRingHom ℤ_[2]) (-2 : ℤ_[2]) q‖
      ≤ (2 : ℝ) ^ (-(K : ℤ)) * 1 := by
        apply mul_le_mul_of_nonneg_left (PadicInt.norm_le_one (p := 2) _) (zpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (-(K : ℤ)) := mul_one _

/-- `F_n` evaluated at `-2` in `ℤ_[2]` agrees with `eval₂` of its integer version. -/
theorem eval₂_habiroF (c : ℕ → Polynomial ℤ) (n : ℕ) :
    Polynomial.eval₂ (Int.castRingHom ℤ_[2]) (-2 : ℤ_[2]) (habiroF c n) =
      (((habiroF c n).eval (-2) : ℤ) : ℤ_[2]) := by
  rw [show (-2 : ℤ_[2]) = ((Int.castRingHom ℤ_[2]) (-2)) from rfl, Polynomial.eval₂_at_apply]
  rfl

/-- `F_n(-2) = f_n(-1)` where `f_n = c n * (q; q)_n`. -/
theorem habiroF_eval_neg_two (c : ℕ → Polynomial ℤ) (n : ℕ) :
    (habiroF c n).eval (-2) = (c n * qPochhammer n).eval (-1) := by
  unfold habiroF
  rw [Polynomial.eval_comp]
  norm_num

/-- `F_0(-2) = c₀(-1)`. -/
theorem habiroF_zero_eval (c : ℕ → Polynomial ℤ) :
    (habiroF c 0).eval (-2) = (c 0).eval (-1) := by
  rw [habiroF_eval_neg_two, qPochhammer_zero, mul_one]

/-- `F_1(-2) = 2 * c₁(-1)`. -/
theorem habiroF_one_eval (c : ℕ → Polynomial ℤ) :
    (habiroF c 1).eval (-2) = 2 * (c 1).eval (-1) := by
  rw [habiroF_eval_neg_two, qPochhammer_one, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X]
  ring

/-- `F_n(-2) = 0` for `n ≥ 2`. -/
theorem habiroF_eval_eq_zero {c : ℕ → Polynomial ℤ} {n : ℕ} (h : 2 ≤ n) :
    (habiroF c n).eval (-2) = 0 := by
  rw [habiroF_eval_neg_two, Polynomial.eval_mul, eval_neg_one_qPochhammer_eq_zero h, mul_zero]

/-- A finite sum in `ℤ_[2]` whose terms are all `≤ M` in norm is itself `≤ M`. -/
theorem habiro_norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ_[2]) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ s, ‖f i‖ ≤ M) : ‖∑ i ∈ s, f i‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      have h1 : ‖f a‖ ≤ M := h a (Finset.mem_insert_self a t)
      have h2 : ‖∑ i ∈ t, f i‖ ≤ M := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      calc ‖f a + ∑ i ∈ t, f i‖ ≤ max ‖f a‖ ‖∑ i ∈ t, f i‖ :=
            IsUltrametricDist.norm_add_le_max _ _
        _ ≤ M := max_le h1 h2

/-- `γ_k` as a sum of coefficients of the `F_n` for `n ≤ k`. -/
theorem habiroGamma_cast_eq (c : ℕ → Polynomial ℤ) (k : ℕ) :
    ((habiroGamma c k : ℤ) : ℤ_[2]) =
      ∑ n ∈ Finset.range (k + 1), (((habiroF c n).coeff k : ℤ) : ℤ_[2]) := by
  unfold habiroGamma
  rw [coeff_finset_sum]
  push_cast
  rfl

/-- Extending the finite sum over `n ≤ k` to `n < K` costs nothing, since the extra
coefficients vanish. -/
theorem habiro_kernel_extend (c : ℕ → Polynomial ℤ) {k K : ℕ} (hk : k < K) :
    (∑ n ∈ Finset.range (k + 1), (((habiroF c n).coeff k : ℤ) : ℤ_[2]) * (-2 : ℤ_[2]) ^ k) =
      ∑ n ∈ Finset.range K, (((habiroF c n).coeff k : ℤ) : ℤ_[2]) * (-2 : ℤ_[2]) ^ k := by
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hk))
  intro n _ hn
  have hnk : k < n := by
    simp only [Finset.mem_range, not_lt] at hn
    omega
  rw [habiroF_coeff_eq_zero hnk]
  simp

/-- The partial sum `∑_{k<K} γ_k (-2)^k` rewritten as a rectangle double sum. -/
theorem habiro_partial_sum_rect (c : ℕ → Polynomial ℤ) (K : ℕ) :
    (∑ k ∈ Finset.range K,
        ((habiroGamma c k : ℤ) : ℤ_[2]) * (-2 : ℤ_[2]) ^ k) =
      ∑ n ∈ Finset.range K,
        ∑ k ∈ Finset.range K, (((habiroF c n).coeff k : ℤ) : ℤ_[2]) * (-2 : ℤ_[2]) ^ k := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [habiroGamma_cast_eq, Finset.sum_mul,
    habiro_kernel_extend c (Finset.mem_range.mp hk)]

/-- The right-hand side `c₀(-1) + 2 * c₁(-1)` as an element of `ℤ_[2]`. -/
noncomputable def habiroRhs (c : ℕ → Polynomial ℤ) : ℤ_[2] :=
  (((c 0).eval (-1) + 2 * (c 1).eval (-1) : ℤ) : ℤ_[2])

/-- The inner sum equals the full evaluation `F_n(-2)` minus the `K`-tail. -/
theorem inner_eq_full_sub_tail (c : ℕ → Polynomial ℤ) (n K : ℕ) :
    (∑ k ∈ Finset.range K, (((habiroF c n).coeff k : ℤ) : ℤ_[2]) * (-2 : ℤ_[2]) ^ k) =
      Polynomial.eval₂ (Int.castRingHom ℤ_[2]) (-2 : ℤ_[2]) (habiroF c n) -
        Polynomial.eval₂ (Int.castRingHom ℤ_[2]) (-2 : ℤ_[2])
          (habiroF c n - truncP (habiroF c n) K) := by
  rw [Polynomial.eval₂_sub, eval₂_truncP, sub_sub_cancel]

/-- The `K`-tail of `F_n`, evaluated at `-2` in `ℤ_[2]`. -/
noncomputable def habiroTail (c : ℕ → Polynomial ℤ) (n K : ℕ) : ℤ_[2] :=
  Polynomial.eval₂ (Int.castRingHom ℤ_[2]) (-2 : ℤ_[2])
    (habiroF c n - truncP (habiroF c n) K)

/-- Each tail has norm at most `2^{-K}`. -/
theorem norm_habiroTail_le (c : ℕ → Polynomial ℤ) (n K : ℕ) :
    ‖habiroTail c n K‖ ≤ (2 : ℝ) ^ (-(K : ℤ)) :=
  norm_eval₂_sub_truncP (habiroF c n) K

/-- The full evaluation `F_n(-2)` as an element of `ℤ_[2]`. -/
theorem eval₂_habiroF_eq (c : ℕ → Polynomial ℤ) (n : ℕ) :
    Polynomial.eval₂ (Int.castRingHom ℤ_[2]) (-2 : ℤ_[2]) (habiroF c n) =
      (((habiroF c n).eval (-2) : ℤ) : ℤ_[2]) :=
  eval₂_habiroF c n

/-- For `K ≥ 2`, the sum of the full evaluations `∑_{n<K} F_n(-2)` equals `habiroRhs`,
since `F_n(-2) = 0` for `n ≥ 2`. -/
theorem sum_eval₂_habiroF (c : ℕ → Polynomial ℤ) {K : ℕ} (hK : 2 ≤ K) :
    (∑ n ∈ Finset.range K, Polynomial.eval₂ (Int.castRingHom ℤ_[2]) (-2 : ℤ_[2]) (habiroF c n)) =
      habiroRhs c := by
  have hzero : ∀ n ∈ Finset.range K, n ∉ Finset.range 2 →
      Polynomial.eval₂ (Int.castRingHom ℤ_[2]) (-2 : ℤ_[2]) (habiroF c n) = 0 := by
    intro n _ hn
    simp only [Finset.mem_range, not_lt] at hn
    rw [eval₂_habiroF, habiroF_eval_eq_zero hn, Int.cast_zero]
  have hsub : (∑ n ∈ Finset.range 2,
        Polynomial.eval₂ (Int.castRingHom ℤ_[2]) (-2 : ℤ_[2]) (habiroF c n)) =
      ∑ n ∈ Finset.range K, Polynomial.eval₂ (Int.castRingHom ℤ_[2]) (-2 : ℤ_[2]) (habiroF c n) :=
    Finset.sum_subset (Finset.range_mono hK) hzero
  rw [← hsub]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [eval₂_habiroF, eval₂_habiroF, habiroF_zero_eval, habiroF_one_eval]
  unfold habiroRhs
  push_cast
  ring

/-- For `K ≥ 2`, the partial sum `T_K = ∑_{k<K} γ_k (-2)^k` differs from `habiroRhs` by a
sum of `K` tails, hence by at most `2^{-K}`. -/
theorem norm_partial_sum_sub_rhs (c : ℕ → Polynomial ℤ) {K : ℕ} (hK : 2 ≤ K) :
    ‖(∑ k ∈ Finset.range K, ((habiroGamma c k : ℤ) : ℤ_[2]) * (-2 : ℤ_[2]) ^ k) - habiroRhs c‖
      ≤ (2 : ℝ) ^ (-(K : ℤ)) := by
  have hsplit : (∑ n ∈ Finset.range K,
        ∑ k ∈ Finset.range K, (((habiroF c n).coeff k : ℤ) : ℤ_[2]) * (-2 : ℤ_[2]) ^ k) =
      (∑ n ∈ Finset.range K, Polynomial.eval₂ (Int.castRingHom ℤ_[2]) (-2 : ℤ_[2]) (habiroF c n)) -
        ∑ n ∈ Finset.range K, habiroTail c n K := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [inner_eq_full_sub_tail]
    unfold habiroTail
    abel
  rw [habiro_partial_sum_rect, hsplit, sum_eval₂_habiroF c hK]
  have hneg : (habiroRhs c - ∑ n ∈ Finset.range K, habiroTail c n K) - habiroRhs c =
      -(∑ n ∈ Finset.range K, habiroTail c n K) := by abel
  rw [hneg, norm_neg]
  apply habiro_norm_sum_le _ _ (zpow_nonneg (by norm_num) _)
  intro n _
  exact norm_habiroTail_le c n K

/-- The norms of the gluing terms are summable (dominated by `2^{-k}`). -/
theorem summable_gluing_norm (c : ℕ → Polynomial ℤ) :
    Summable fun k : ℕ => ‖((habiroGamma c k : ℤ) : ℤ_[2]) * (-2 : ℤ_[2]) ^ k‖ := by
  refine Summable.of_nonneg_of_le (f := fun k : ℕ => (2 : ℝ)⁻¹ ^ k) ?_ ?_
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  · intro k; exact norm_nonneg _
  · intro k
    have h1 : ‖((habiroGamma c k : ℤ) : ℤ_[2]) * (-2 : ℤ_[2]) ^ k‖
        = ‖((habiroGamma c k : ℤ) : ℤ_[2])‖ * (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [norm_mul, norm_neg_two_pow]
    rw [h1, show (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ)⁻¹ ^ k by rw [inv_pow, ← zpow_natCast, ← zpow_neg]]
    calc ‖((habiroGamma c k : ℤ) : ℤ_[2])‖ * (2 : ℝ)⁻¹ ^ k
        ≤ 1 * (2 : ℝ)⁻¹ ^ k := by
          apply mul_le_mul_of_nonneg_right (PadicInt.norm_le_one (p := 2) _) (by positivity)
      _ = (2 : ℝ)⁻¹ ^ k := one_mul _

/-- The partial sums `T_K` converge to `habiroRhs`. -/
theorem tendsto_partial_sum (c : ℕ → Polynomial ℤ) :
    Filter.Tendsto
      (fun K : ℕ => ∑ k ∈ Finset.range K, ((habiroGamma c k : ℤ) : ℤ_[2]) * (-2 : ℤ_[2]) ^ k)
      Filter.atTop (nhds (habiroRhs c)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (2 : ℝ)⁻¹ < 1 by norm_num)
  refine ⟨max N 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hNn : N ≤ n := le_trans (le_max_left _ _) hn
  rw [dist_eq_norm]
  calc ‖(∑ k ∈ Finset.range n, ((habiroGamma c k : ℤ) : ℤ_[2]) * (-2 : ℤ_[2]) ^ k) - habiroRhs c‖
      ≤ (2 : ℝ) ^ (-(n : ℤ)) := norm_partial_sum_sub_rhs c hn2
    _ ≤ (2 : ℝ) ^ (-(N : ℤ)) := by
        apply zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = (2 : ℝ)⁻¹ ^ N := by rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    _ < ε := hN

/-- The `two_adic_gluing` identity: `∑_k γ_k (-2)^k = c₀(-1) + 2c₁(-1)` in `ℤ_[2]`. -/
theorem two_adic_gluing_holds (c : ℕ → Polynomial ℤ) :
    (∑' k : ℕ, ((habiroGamma c k : ℤ) : ℤ_[2]) * (-2 : ℤ_[2]) ^ k) = habiroRhs c := by
  have hsum : HasSum (fun k : ℕ => ((habiroGamma c k : ℤ) : ℤ_[2]) * (-2 : ℤ_[2]) ^ k) (habiroRhs c) :=
    (hasSum_iff_tendsto_nat_of_summable_norm
      (f := fun k : ℕ => ((habiroGamma c k : ℤ) : ℤ_[2]) * (-2 : ℤ_[2]) ^ k)
      (a := habiroRhs c) (summable_gluing_norm c)).mpr (tendsto_partial_sum c)
  exact hsum.tsum_eq

/-- The `two_adic_gluing` **field** of `HabiroCrossPrimeGluingInput`, stated verbatim. -/
theorem two_adic_gluing_field : ∀ c : ℕ → Polynomial ℤ,
    let γ (k : ℕ) : ℤ :=
      (∑ n ∈ Finset.range (k + 1),
        (c n * qPochhammer n).comp (Polynomial.X + 1)).coeff k
    (∑' k : ℕ, (γ k : ℤ_[2]) * (-2 : ℤ_[2]) ^ k) =
      (((c 0).eval (-1) + 2 * (c 1).eval (-1) : ℤ) : ℤ_[2]) := by
  intro c
  exact two_adic_gluing_holds c

end CondensedAnalytic.Proofs
