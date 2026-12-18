/-
Copyright (c) 2026 Mortis Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# A bounded holomorphic function with a prescribed infinite tail of zeros

Task `L-goldbach-gas-blaschke-bounded-holomorphic` (Valle Thiele 2025, Theorem A; Rudin, Ch. 15).

For every `N : ℕ` there is a holomorphic `f : ℂ → ℂ`, bounded by `1` on the open unit disc, that
vanishes at every `a k = 1 - 2^{-(k+1)}` with `k ≥ N` and at none of the `a k` with `k < N`.

Note that the vanishing clause quantifies over the **infinite tail** `{a k : k ≥ N}`, which
accumulates at `1`; no finite product can satisfy it.  The witness is the tail Blaschke product

`f z = ∏' k, blaschkeFactor (a (k + N)) z`,   `blaschkeFactor w z = (w - z) / (1 - w * z)`.

Since `∑ ‖1 - a k‖ = ∑ 2^{-(k+1)} < ∞`, the product converges locally uniformly on the unit disc
(`Summable.hasProdLocallyUniformlyOn_one_add`), its limit is holomorphic
(`TendstoLocallyUniformlyOn.differentiableOn`), every factor has modulus `≤ 1` on the disc
(`norm_blaschkeFactor_le_one`), and the zero of a single factor propagates to the whole product
(`tprod_of_exists_eq_zero`).

## Main results

* `CondensedAnalytic.Proofs.goldbach_gas_blaschke_bounded_holomorphic`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open Filter Finset Metric
open scoped Topology

namespace CondensedAnalytic.Proofs

/-- The prescribed real zero set: `a k = 1 - 2^{-(k+1)}`. -/
noncomputable def gasZeroReal (k : ℕ) : ℝ := 1 - ((2 : ℝ)⁻¹) ^ (k + 1)

/-- The prescribed zero set, as complex numbers. -/
noncomputable def gasZero (k : ℕ) : ℂ := (gasZeroReal k : ℂ)

/-- The elementary Blaschke factor `(w - z) / (1 - w * z)`. -/
noncomputable def blaschkeFactor (w z : ℂ) : ℂ := (w - z) / (1 - w * z)

/-! ### The zero set -/

lemma gasZero_re (k : ℕ) : (gasZero k).re = gasZeroReal k := by
  simp [gasZero]

lemma gasZero_im (k : ℕ) : (gasZero k).im = 0 := by
  simp [gasZero]

lemma gasZeroReal_pos (k : ℕ) : 0 < gasZeroReal k := by
  have h : ((2 : ℝ)⁻¹) ^ (k + 1) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  simp only [gasZeroReal]
  linarith

lemma gasZeroReal_lt_one (k : ℕ) : gasZeroReal k < 1 := by
  have h : 0 < ((2 : ℝ)⁻¹) ^ (k + 1) := by positivity
  simp only [gasZeroReal]
  linarith

lemma gasZeroReal_nonneg (k : ℕ) : 0 ≤ gasZeroReal k := (gasZeroReal_pos k).le

lemma one_sub_gasZeroReal (k : ℕ) : 1 - gasZeroReal k = ((2 : ℝ)⁻¹) ^ (k + 1) := by
  simp [gasZeroReal]

lemma norm_gasZero (k : ℕ) : ‖gasZero k‖ = gasZeroReal k := by
  rw [gasZero, Complex.norm_real, Real.norm_of_nonneg (gasZeroReal_nonneg k)]

lemma gasZero_mem_ball (k : ℕ) : gasZero k ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_gasZero]
  exact gasZeroReal_lt_one k

lemma gasZero_injective : Function.Injective gasZero := by
  intro j k h
  have h1 : gasZeroReal j = gasZeroReal k := by
    simpa [gasZero] using h
  simp only [gasZeroReal] at h1
  have h2 : ((2 : ℝ)⁻¹) ^ (j + 1) = ((2 : ℝ)⁻¹) ^ (k + 1) := by linarith
  have := (pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ < 1)).injective h2
  omega

lemma gasZero_sub_one (k : ℕ) : ‖gasZero k - 1‖ = ((2 : ℝ)⁻¹) ^ (k + 1) := by
  have h : gasZero k - 1 = ((-(((2 : ℝ)⁻¹) ^ (k + 1)) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [gasZero, gasZeroReal]
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]

/-! ### The Blaschke factor -/

lemma one_sub_mul_ne_zero {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) : 1 - w * z ≠ 0 := by
  intro h
  have hmul : w * z = 1 := by linear_combination -h
  have hlt : ‖w * z‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg w, norm_nonneg z]
  rw [hmul, norm_one] at hlt
  exact lt_irrefl _ hlt

lemma blaschkeFactor_zero (w : ℂ) : blaschkeFactor w w = 0 := by
  simp [blaschkeFactor]

lemma blaschkeFactor_ne_zero {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) (h : w ≠ z) :
    blaschkeFactor w z ≠ 0 := by
  rw [blaschkeFactor, div_ne_zero_iff]
  refine ⟨sub_ne_zero.mpr h, ?_⟩
  have := one_sub_mul_ne_zero hw hz
  simpa using this

/-- For a real point `w ∈ (0,1)`, the Blaschke factor has modulus at most `1` on the open disc. -/
lemma norm_blaschkeFactor_le_one {w z : ℂ} (hw0 : 0 < w.re) (hwi : w.im = 0) (hw1 : w.re < 1)
    (hz : ‖z‖ < 1) : ‖blaschkeFactor w z‖ ≤ 1 := by
  have hw : ‖w‖ < 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, hwi]
    rw [show w.re * w.re + 0 * 0 = w.re ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_pos hw0]
    exact hw1
  have hden : 1 - w * z ≠ 0 := one_sub_mul_ne_zero hw hz
  have hzsq : z.re ^ 2 + z.im ^ 2 < 1 := by
    have h : Complex.normSq z < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg z]
    rw [Complex.normSq_apply] at h
    calc z.re ^ 2 + z.im ^ 2 = z.re * z.re + z.im * z.im := by ring
      _ < 1 := h
  have hsq : ‖w - z‖ ^ 2 ≤ ‖1 - w * z‖ ^ 2 := by
    have e1 : Complex.normSq (w - z) = (w.re - z.re) ^ 2 + z.im ^ 2 := by
      rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hwi]; ring
    have e2 : Complex.normSq (1 - w * z) = (1 - w.re * z.re) ^ 2 + (w.re * z.im) ^ 2 := by
      rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.mul_re, Complex.mul_im, hwi]; ring
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, e1, e2]
    nlinarith [mul_pos (sub_pos.mpr hw1) (by linarith : (0 : ℝ) < 1 + w.re),
      mul_pos (mul_pos (sub_pos.mpr hw1) (by linarith : (0 : ℝ) < 1 + w.re))
        (by linarith : (0 : ℝ) < 1 - z.re ^ 2 - z.im ^ 2)]
  have hnorm : 0 < ‖1 - w * z‖ := norm_pos_iff.mpr hden
  rw [blaschkeFactor, norm_div]
  refine div_le_one_of_le₀ ?_ hnorm.le
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this

lemma differentiableOn_blaschkeFactor {w : ℂ} (hw : ‖w‖ < 1) :
    DifferentiableOn ℂ (blaschkeFactor w) (ball (0 : ℂ) 1) := by
  intro z hz
  have hz' : ‖z‖ < 1 := by rwa [mem_ball_zero_iff] at hz
  have hden : 1 - w * z ≠ 0 := one_sub_mul_ne_zero hw hz'
  have h1 : DifferentiableAt ℂ (fun z : ℂ => w - z) z := by fun_prop
  have h2 : DifferentiableAt ℂ (fun z : ℂ => 1 - w * z) z := by fun_prop
  exact (h1.div h2 hden).differentiableWithinAt

lemma continuousOn_blaschkeFactor {w : ℂ} (hw : ‖w‖ < 1) :
    ContinuousOn (blaschkeFactor w) (ball (0 : ℂ) 1) :=
  (differentiableOn_blaschkeFactor hw).continuousOn

/-- The deviation of the Blaschke factor from `1`, in the form used for the product bound. -/
lemma blaschkeFactor_sub_one {w z : ℂ} (h : 1 - w * z ≠ 0) :
    blaschkeFactor w z - 1 = (w - 1) * (1 + z) / (1 - w * z) := by
  rw [blaschkeFactor]
  field_simp
  ring

/-- On a closed disc of radius `r < 1`, the deviation `blaschkeFactor w · - 1` is bounded by
`‖w - 1‖ * (1 + r) / (1 - r)`. -/
lemma norm_blaschkeFactor_sub_one_le {w z : ℂ} {r : ℝ} (hw0 : 0 < w.re) (hwi : w.im = 0)
    (hw1 : w.re < 1) (hr1 : r < 1) (hr0 : 0 ≤ r) (hz : ‖z‖ ≤ r) :
    ‖blaschkeFactor w z - 1‖ ≤ ‖w - 1‖ * ((1 + r) / (1 - r)) := by
  have hw : ‖w‖ < 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, hwi,
      show w.re * w.re + 0 * 0 = w.re ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_pos hw0]
    exact hw1
  have hzlt : ‖z‖ < 1 := lt_of_le_of_lt hz hr1
  have hden : 1 - w * z ≠ 0 := one_sub_mul_ne_zero hw hzlt
  rw [blaschkeFactor_sub_one hden, norm_div, norm_mul]
  have hdenlb : 1 - r ≤ ‖1 - w * z‖ := by
    have h1 : ‖w * z‖ ≤ w.re * r := by
      rw [norm_mul]
      have hwre : ‖w‖ = w.re := by
        rw [Complex.norm_def, Complex.normSq_apply, hwi,
          show w.re * w.re + 0 * 0 = w.re ^ 2 by ring, Real.sqrt_sq_eq_abs,
          abs_of_pos hw0]
      rw [hwre]
      exact mul_le_mul_of_nonneg_left hz hw0.le
    have h2 : 1 - ‖w * z‖ ≤ ‖1 - w * z‖ := by
      have := norm_sub_norm_le (1 : ℂ) (w * z)
      simpa using this
    nlinarith [norm_nonneg (1 - w * z : ℂ), norm_nonneg (w * z : ℂ), norm_nonneg (1 : ℂ),
      norm_one (α := ℂ)]
  have hdenpos : 0 < ‖1 - w * z‖ := norm_pos_iff.mpr hden
  have hnum : ‖w - 1‖ * ‖1 + z‖ ≤ ‖w - 1‖ * (1 + r) := by
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ = 1 + ‖z‖ := by rw [norm_one]
      _ ≤ 1 + r := by linarith
  have hrpos : 0 < 1 - r := by linarith
  have hnum1 : ‖1 + z‖ ≤ 1 + r := by
    calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ = 1 + ‖z‖ := by rw [norm_one]
      _ ≤ 1 + r := by linarith
  have hquot : ‖1 + z‖ / ‖1 - w * z‖ ≤ (1 + r) / (1 - r) := by
    rw [div_le_div_iff₀ hdenpos hrpos]
    nlinarith [hnum1, hdenlb, norm_nonneg (1 + z : ℂ), norm_pos_iff.mpr hden]
  calc ‖w - 1‖ * ‖1 + z‖ / ‖1 - w * z‖
      = ‖w - 1‖ * (‖1 + z‖ / ‖1 - w * z‖) := by ring
    _ ≤ ‖w - 1‖ * ((1 + r) / (1 - r)) :=
        mul_le_mul_of_nonneg_left hquot (norm_nonneg _)

/-! ### The deviation family and its convergence -/

/-- The deviation `blaschkeFactor w z - 1`, indexed by the tail offset. -/
noncomputable def gasDev (N k : ℕ) (z : ℂ) : ℂ := blaschkeFactor (gasZero (k + N)) z - 1

lemma cont_sub_one {w : ℂ} (hw : ‖w‖ < 1) :
    ContinuousOn (fun z : ℂ => blaschkeFactor w z - 1) (ball (0 : ℂ) 1) :=
  (continuousOn_blaschkeFactor hw).sub continuousOn_const

lemma diff_sub_one {w : ℂ} (hw : ‖w‖ < 1) :
    DifferentiableOn ℂ (fun z : ℂ => blaschkeFactor w z - 1) (ball (0 : ℂ) 1) :=
  (differentiableOn_blaschkeFactor hw).sub (differentiableOn_const 1)

lemma one_add_gasDev (N k : ℕ) (z : ℂ) : 1 + gasDev N k z = blaschkeFactor (gasZero (k + N)) z := by
  show (1 : ℂ) + (blaschkeFactor (gasZero (k + N)) z - 1) = blaschkeFactor (gasZero (k + N)) z
  ring

lemma continuousOn_gasDev (N k : ℕ) : ContinuousOn (gasDev N k) (ball (0 : ℂ) 1) :=
  cont_sub_one (mem_ball_zero_iff.mp (gasZero_mem_ball (k + N)))

lemma differentiableOn_gasDev (N k : ℕ) : DifferentiableOn ℂ (gasDev N k) (ball (0 : ℂ) 1) :=
  diff_sub_one (mem_ball_zero_iff.mp (gasZero_mem_ball (k + N)))

lemma differentiableOn_one_add_gasDev (N k : ℕ) :
    DifferentiableOn ℂ (fun z : ℂ => 1 + gasDev N k z) (ball (0 : ℂ) 1) :=
  DifferentiableOn.add (differentiableOn_const 1) (differentiableOn_gasDev N k)

/-- A compact subset of the open unit disc is contained in a closed disc of radius `< 1`. -/
lemma exists_closedBall_subset_ball {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ ball (0 : ℂ) 1) :
    ∃ r, 0 ≤ r ∧ r < 1 ∧ K ⊆ closedBall (0 : ℂ) r := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_refl 0, one_pos, by simp⟩
  · obtain ⟨x0, hx0K, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    refine ⟨‖x0‖, norm_nonneg _, ?_, fun x hx => ?_⟩
    · have : x0 ∈ ball (0 : ℂ) 1 := hsub hx0K
      rwa [mem_ball_zero_iff] at this
    · rw [mem_closedBall_zero_iff]; exact hmax hx

lemma norm_gasDev_le (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r)
    (k : ℕ) : ‖gasDev N k z‖ ≤ ‖gasZero (k + N) - 1‖ * ((1 + r) / (1 - r)) := by
  have hw0 : 0 < (gasZero (k + N)).re := by rw [gasZero_re]; exact gasZeroReal_pos _
  have hwi : (gasZero (k + N)).im = 0 := gasZero_im _
  have hw1 : (gasZero (k + N)).re < 1 := by rw [gasZero_re]; exact gasZeroReal_lt_one _
  have := norm_blaschkeFactor_sub_one_le hw0 hwi hw1 hr1 hr0 hz
  simpa [gasDev] using this

/-- The dominating sequence for the deviation family on a disc of radius `r < 1`. -/
lemma summable_norm_gasDev (N : ℕ) {r : ℝ} (_hr0 : 0 ≤ r) (_hr1 : r < 1) :
    Summable (fun k : ℕ => ‖gasZero (k + N) - 1‖ * ((1 + r) / (1 - r))) := by
  have heq : ∀ k : ℕ, ‖gasZero (k + N) - 1‖ * ((1 + r) / (1 - r)) =
      ((2 : ℝ)⁻¹) ^ (k + N + 1) * ((1 + r) / (1 - r)) := by
    intro k; rw [gasZero_sub_one]
  simp_rw [heq]
  have h0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ := by norm_num
  have h1 : (2 : ℝ)⁻¹ < 1 := by norm_num
  have hg : Summable (fun k : ℕ => ((2 : ℝ)⁻¹) ^ k) := summable_geometric_of_lt_one h0 h1
  have h := hg.mul_left (((2 : ℝ)⁻¹) ^ (N + 1) * ((1 + r) / (1 - r)))
  refine h.congr (fun k => ?_)
  rw [pow_add]; ring

/-! ### The main theorem -/

/-- **A bounded holomorphic function with a prescribed infinite tail of zeros.**

For every `N` there is a holomorphic `f` on the open unit disc, bounded by `1`, vanishing at
`1 - 2^{-(k+1)}` for all `k ≥ N` and at none of these points for `k < N`. -/
theorem gas_blaschke_bounded_holomorphic (N : ℕ) :
    ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧
      (∀ k : ℕ, N ≤ k → f (gasZero k) = 0) ∧
      (∀ k : ℕ, k < N → f (gasZero k) ≠ 0) := by
  -- Local uniform convergence of the deviation product on the unit disc.
  have hconv : HasProdLocallyUniformlyOn (fun k z => 1 + gasDev N k z)
      (fun z => ∏' k, (1 + gasDev N k z)) (ball (0 : ℂ) 1) := by
    refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_ball fun K hK hKc => ?_
    obtain ⟨r, hr0, hr1, hKr⟩ := exists_closedBall_subset_ball hKc hK
    refine Summable.hasProdUniformlyOn_one_add hKc (summable_norm_gasDev N hr0 hr1)
      (Eventually.of_forall fun k z hz => ?_) fun k => (continuousOn_gasDev N k).mono hK
    exact norm_gasDev_le N hr0 hr1 (mem_closedBall_zero_iff.mp (hKr hz)) k
  refine ⟨fun z => ∏' k, (1 + gasDev N k z), ?_, ?_, ?_, ?_⟩
  · -- Holomorphy: a locally uniform limit of finite products.
    have h := (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hconv)
    refine h.differentiableOn (Eventually.of_forall fun s => ?_) isOpen_ball
    exact DifferentiableOn.fun_finsetProd fun k _ => differentiableOn_one_add_gasDev N k
  · -- Bound by `1` on the disc, using that each factor has modulus `≤ 1`.
    intro z hz
    have hz' : ‖z‖ < 1 := by rwa [mem_ball_zero_iff] at hz
    have hmult : Multipliable (fun k => ‖1 + gasDev N k z‖) :=
      (Multipliable.norm (hconv.hasProd hz).multipliable)
    have hnorm : ‖∏' k, (1 + gasDev N k z)‖ = ∏' k, ‖1 + gasDev N k z‖ :=
      Multipliable.norm_tprod (hconv.hasProd hz).multipliable
    rw [hnorm]
    refine le_of_tendsto hmult.hasProd (Eventually.of_forall fun s => ?_)
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
      rw [one_add_gasDev]
      exact norm_blaschkeFactor_le_one (gasZeroReal_pos _) (gasZero_im _)
        (gasZeroReal_lt_one _) hz'
  · -- Vanishing on the tail: the factor at offset `k - N` vanishes.
    intro k hk
    have hidx : k - N + N = k := Nat.sub_add_cancel hk
    refine tprod_of_exists_eq_zero ⟨k - N, ?_⟩
    show 1 + gasDev N (k - N) (gasZero k) = 0
    rw [one_add_gasDev, hidx, blaschkeFactor_zero]
  · -- Non-vanishing on the initial segment: every factor is nonzero.
    intro k hk
    have hzk : ‖gasZero k‖ < 1 := mem_ball_zero_iff.mp (gasZero_mem_ball k)
    refine tprod_one_add_ne_zero_of_summable (fun i => ?_) ?_
    · -- each factor `blaschkeFactor (gasZero (i+N)) (gasZero k)` is nonzero
      have hik : i + N ≠ k := by omega
      have hne : gasZero (i + N) ≠ gasZero k := fun h => hik (gasZero_injective h)
      have hbf : blaschkeFactor (gasZero (i + N)) (gasZero k) ≠ 0 :=
        blaschkeFactor_ne_zero (mem_ball_zero_iff.mp (gasZero_mem_ball _))
          (mem_ball_zero_iff.mp (gasZero_mem_ball _)) hne
      rw [one_add_gasDev]
      exact hbf
    · -- summability of the deviations at the fixed point `gasZero k`
      have hsum := summable_norm_gasDev N (r := ‖gasZero k‖) (norm_nonneg _) hzk
      exact hsum.of_nonneg_of_le (fun i => norm_nonneg _)
        (fun i => norm_gasDev_le N (norm_nonneg _) hzk le_rfl i)

/-- **The task statement, verbatim.**

For every `N : ℕ` there is a holomorphic `f : ℂ → ℂ` on the open unit disc, bounded by `1`,
vanishing at `1 - 2^{-(k+1)}` for all `k ≥ N` and at none of these points for `k < N`. -/
theorem goldbach_gas_blaschke_bounded_holomorphic :
    ∀ N : ℕ, ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧
      (∀ k : ℕ, N ≤ k → f ((1 - ((2 : ℝ)⁻¹) ^ (k + 1) : ℝ) : ℂ) = 0) ∧
      (∀ k : ℕ, k < N → f ((1 - ((2 : ℝ)⁻¹) ^ (k + 1) : ℝ) : ℂ) ≠ 0) := by
  intro N
  obtain ⟨f, hd, hb, hz, hnz⟩ := gas_blaschke_bounded_holomorphic N
  exact ⟨f, hd, hb, fun k hk => hz k hk, fun k hk => hnz k hk⟩

end CondensedAnalytic.Proofs
