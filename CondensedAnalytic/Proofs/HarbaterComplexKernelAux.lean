/-
Copyright (c) 2026 Mortis Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CondensedAnalytic.FixedRadiusRing
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Evaluation infrastructure for `ℤ((T))_{>r}` at a complex point

`CondensedAnalytic.FixedRadiusRing` provides only the membership predicate
`IsFixedRadiusLaurent r f` plus closure under `0` and negation.  To even *state*
`ker(ev_x)` (the target `CondensedAnalytic.Wave2Interfaces.HarbaterComplexKernelInput`) we need
the evaluation map

`ev x g = ∑' n : ℤ, ((g.coeff n : ℤ) : ℂ) * x ^ n`

to be well defined.  This file supplies that infrastructure, independently of the deep
Weierstrass-division content of Harbater's theorem:

* `isFixedRadiusLaurent_shrink` — a fixed-radius series is fixed-radius at any smaller radius;
* `isFixedRadiusLaurent_add` / `isFixedRadiusLaurent_mul` / `isFixedRadiusLaurent_one` — the
  fixed-radius predicate is closed under `+`, `*`, and contains `1`;
* `coeff_eq_zero_of_lt_order` — the finite negative part (support is well-ordered);
* `summable_eval` — the `ℤ`-indexed sum converges for `‖x‖ ≤ r` (geometric domination of the
  tempered positive tail, finite negative part);
* `eval_add` — the evaluation sum is additive;
* `eval_mul` — the evaluation sum is multiplicative.

## Main results

* `CondensedAnalytic.Proofs.isFixedRadiusLaurent_add`
* `CondensedAnalytic.Proofs.isFixedRadiusLaurent_mul`
* `CondensedAnalytic.Proofs.summable_eval`
* `CondensedAnalytic.Proofs.eval_add`
* `CondensedAnalytic.Proofs.eval_mul`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CondensedAnalytic.Proofs

open Filter Finset

/-- If the coefficient tail decays geometrically at radius `a`, it decays at any `ρ` with
`0 ≤ ρ ≤ a`. -/
lemma decay_shrink {f : LaurentSeries ℤ} {ρ a : ℝ} (hρ : 0 ≤ ρ) (hle : ρ ≤ a)
    (h : Tendsto (fun n : ℕ => |(f.coeff (n : ℤ) : ℝ)| * a ^ n) atTop (nhds 0)) :
    Tendsto (fun n : ℕ => |(f.coeff (n : ℤ) : ℝ)| * ρ ^ n) atTop (nhds 0) :=
  squeeze_zero (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hρ n))
    (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hle n) (abs_nonneg _)) h

/-- A fixed-radius Laurent series is fixed-radius at any smaller radius. -/
lemma isFixedRadiusLaurent_shrink {f : LaurentSeries ℤ} {r s : ℝ}
    (hle : s ≤ r) (hf : IsFixedRadiusLaurent r f) :
    IsFixedRadiusLaurent s f := by
  obtain ⟨r', hr', ht⟩ := hf
  exact ⟨r', lt_of_le_of_lt hle hr', ht⟩

/-- Every `LaurentSeries ℤ` vanishes below its `order`: exponents in the support are bounded
below (the support is well-ordered).  This is the "finite negative part" fact. -/
lemma coeff_eq_zero_of_lt_order {g : LaurentSeries ℤ} {n : ℤ} (h : n < g.order) :
    g.coeff n = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_order h

/-- Closure of `IsFixedRadiusLaurent r` under addition. -/
theorem isFixedRadiusLaurent_add {r : ℝ} (hr : 0 < r) {f g : LaurentSeries ℤ}
    (hf : IsFixedRadiusLaurent r f) (hg : IsFixedRadiusLaurent r g) :
    IsFixedRadiusLaurent r (f + g) := by
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hgb⟩ := hg
  set ρ : ℝ := min a b with hρdef
  have hrρ : r < ρ := lt_min ha hb
  have hρpos : 0 < ρ := lt_trans hr hrρ
  have hfaρ := decay_shrink hρpos.le (min_le_left a b) hfa
  have hgbρ := decay_shrink hρpos.le (min_le_right a b) hgb
  refine ⟨ρ, hrρ, ?_⟩
  have hsum : Tendsto (fun n : ℕ =>
      |(f.coeff (n : ℤ) : ℝ)| * ρ ^ n + |(g.coeff (n : ℤ) : ℝ)| * ρ ^ n)
      atTop (nhds 0) := by
    simpa using hfaρ.add hgbρ
  refine squeeze_zero (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hρpos.le n))
    (fun n => ?_) hsum
  calc |((f + g).coeff (n : ℤ) : ℝ)| * ρ ^ n
      = |(f.coeff (n : ℤ) : ℝ) + (g.coeff (n : ℤ) : ℝ)| * ρ ^ n := by
        rw [HahnSeries.coeff_add, Int.cast_add]
    _ ≤ (|(f.coeff (n : ℤ) : ℝ)| + |(g.coeff (n : ℤ) : ℝ)|) * ρ ^ n :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hρpos.le n)
    _ = |(f.coeff (n : ℤ) : ℝ)| * ρ ^ n + |(g.coeff (n : ℤ) : ℝ)| * ρ ^ n := by
        ring

/-- A uniform bound `C ≥ 0` on the tempered coefficients weighted by the decay radius `ρ`. -/
lemma exists_coeff_bound {f : LaurentSeries ℤ} {ρ : ℝ}
    (h : Tendsto (fun n : ℕ => |(f.coeff (n : ℤ) : ℝ)| * ρ ^ n) atTop (nhds 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |(f.coeff (n : ℤ) : ℝ)| * ρ ^ n ≤ C := by
  obtain ⟨A, hA⟩ := h.bddAbove_range
  refine ⟨max 0 A, le_max_left _ _, fun n => (hA (Set.mem_range_self n)).trans (le_max_right _ _)⟩

/-- A uniform bound on the whole (two-sided) support of a series that decays at radius `ρ`:
the negative part is finite (`order` bounds it below) and the nonnegative part is dominated by
the limit bound.  This is the input to the convolution estimate for multiplication closure. -/
lemma exists_support_bound {f : LaurentSeries ℤ} {ρ : ℝ}
    (h : Tendsto (fun n : ℕ => |(f.coeff (n : ℤ) : ℝ)| * ρ ^ n) atTop (nhds 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℤ, i ∈ f.support → |(f.coeff i : ℝ)| * ρ ^ i ≤ C := by
  obtain ⟨A, hA⟩ := h.bddAbove_range
  classical
  let w : ℤ → ℝ := fun i => |(f.coeff i : ℝ)| * ρ ^ i
  obtain ⟨B, hB⟩ := ((Set.finite_Icc f.order 0).image w).bddAbove
  refine ⟨max 0 (max A B), le_max_left .., fun i hi => (le_max_right ..).trans' ?_⟩
  by_cases hn : 0 ≤ i
  · lift i to ℕ using hn
    exact (le_max_left ..).trans' (by simpa only [zpow_natCast] using hA (Set.mem_range_self i))
  · exact (le_max_right ..).trans' (hB ⟨i, ⟨HahnSeries.order_le_of_coeff_ne_zero hi,
      le_of_not_ge hn⟩, rfl⟩)

/-- Convolution estimate: the `n`-th coefficient of a product obeys a linear-in-`n` bound. -/
lemma convolution_bound (f g : LaurentSeries ℤ) {ρ A B : ℝ} (hρ : 0 < ρ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ i ∈ f.support, |(f.coeff i : ℝ)| * ρ ^ i ≤ A)
    (hg : ∀ i ∈ g.support, |(g.coeff i : ℝ)| * ρ ^ i ≤ B) (n : ℕ) :
    |((f * g).coeff (n : ℤ) : ℝ)| * ρ ^ n ≤
      ((n : ℝ) + ((1 - f.order - g.order).toNat : ℝ)) * (A * B) := by
  classical
  let s := Finset.antidiagonal f.isPWO_support g.isPWO_support (n : ℤ)
  have hc : s.card ≤ (Finset.Icc f.order ((n : ℤ) - g.order)).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨h₁, h₂, he⟩ := Finset.mem_antidiagonal.mp hp
      exact Finset.mem_Icc.mpr ⟨HahnSeries.order_le_of_coeff_ne_zero h₁,
        by have := HahnSeries.order_le_of_coeff_ne_zero (x := g) h₂; omega⟩
    · intro p hp q hq he
      have h₁ := (Finset.mem_antidiagonal.mp hp).2.2
      have h₂ := (Finset.mem_antidiagonal.mp hq).2.2
      exact Prod.ext he (by change p.1 = q.1 at he; omega)
  rw [Int.card_Icc] at hc
  have hcard : s.card ≤ n + (1 - f.order - g.order).toNat := by omega
  have hterm (p : ℤ × ℤ) (hp : p ∈ s) :
      |(f.coeff p.1 : ℝ) * (g.coeff p.2 : ℝ)| * ρ ^ n ≤ A * B := by
    obtain ⟨hi, hj, he⟩ := Finset.mem_antidiagonal.mp hp
    rw [abs_mul, ← zpow_natCast ρ n, ← he, zpow_add₀ hρ.ne']
    calc
      _ = (|(f.coeff p.1 : ℝ)| * ρ ^ p.1) * (|(g.coeff p.2 : ℝ)| * ρ ^ p.2) := by ring
      _ ≤ _ := mul_le_mul (hf _ hi) (hg _ hj) (by positivity) hA
  rw [HahnSeries.coeff_mul, Int.cast_sum]
  simp only [Int.cast_mul]
  calc
    _ ≤ (∑ p ∈ s, |(f.coeff p.1 : ℝ) * (g.coeff p.2 : ℝ)|) * ρ ^ n :=
      mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (s.card : ℝ) * (A * B) := by
      rw [sum_mul]
      simpa only [sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hA hB)

/-- The product of two series decaying at radius `ρ` decays at any strictly smaller `t`. -/
lemma product_decays (f g : LaurentSeries ℤ) {ρ t : ℝ} (ht : 0 < t) (hlt : t < ρ)
    (hf : Tendsto (fun n : ℕ => |(f.coeff (n : ℤ) : ℝ)| * ρ ^ n) atTop (nhds 0))
    (hg : Tendsto (fun n : ℕ => |(g.coeff (n : ℤ) : ℝ)| * ρ ^ n) atTop (nhds 0)) :
    Tendsto (fun n : ℕ => |((f * g).coeff (n : ℤ) : ℝ)| * t ^ n) atTop (nhds 0) := by
  have hρ := ht.trans hlt
  obtain ⟨A, hA, hAf⟩ := exists_support_bound hf
  obtain ⟨B, hB, hBg⟩ := exists_support_bound hg
  let D : ℝ := (1 - f.order - g.order).toNat
  let q := t / ρ
  have hq : 0 ≤ q := (div_pos ht hρ).le
  have hq' : q < 1 := (div_lt_one hρ).mpr hlt
  have hlim := ((tendsto_self_mul_const_pow_of_lt_one hq hq').add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul D)).mul_const (A * B)
  apply squeeze_zero (fun _ => by positivity) _ (by simpa only [mul_zero, add_zero, zero_mul] using hlim)
  intro n
  calc
    _ = (|((f * g).coeff (n : ℤ) : ℝ)| * ρ ^ n) * q ^ n := by
      dsimp [q]
      rw [mul_assoc, ← mul_pow, mul_comm ρ, div_mul_cancel₀ t hρ.ne']
    _ ≤ (((n : ℝ) + D) * (A * B)) * q ^ n :=
      mul_le_mul_of_nonneg_right (convolution_bound f g hρ hA hB hAf hBg n) (pow_nonneg hq n)
    _ = _ := by ring

/-- Closure of `IsFixedRadiusLaurent r` under multiplication. -/
theorem isFixedRadiusLaurent_mul {r : ℝ} (hr : 0 < r) {f g : LaurentSeries ℤ}
    (hf : IsFixedRadiusLaurent r f) (hg : IsFixedRadiusLaurent r g) :
    IsFixedRadiusLaurent r (f * g) := by
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hgb⟩ := hg
  set ρ : ℝ := min a b with hρdef
  have hrρ : r < ρ := lt_min ha hb
  have hρpos : 0 < ρ := lt_trans hr hrρ
  have hfaρ := decay_shrink hρpos.le (min_le_left a b) hfa
  have hgbρ := decay_shrink hρpos.le (min_le_right a b) hgb
  refine ⟨(r + ρ) / 2, by linarith, product_decays f g (by linarith) (by linarith) hfaρ hgbρ⟩

/-- `1 : LaurentSeries ℤ` is fixed-radius for every `r`. -/
theorem isFixedRadiusLaurent_one (r : ℝ) : IsFixedRadiusLaurent r (1 : LaurentSeries ℤ) := by
  refine ⟨max r 0 + 1, by linarith [le_max_left r 0], ?_⟩
  have hz : ∀ n : ℕ, n ≠ 0 → |((1 : LaurentSeries ℤ).coeff (n : ℤ) : ℝ)| = 0 := by
    intro n hn
    rw [HahnSeries.coeff_one]
    simp [hn]
  apply tendsto_atTop_of_eventually_const (i₀ := 1)
  intro n hn
  rw [hz n (by omega)]
  simp

/-- The evaluation summand `c n · x ^ n` for a Laurent series, as a function of `n : ℤ`. -/
noncomputable def evalTerm (x : ℂ) (g : LaurentSeries ℤ) (n : ℤ) : ℂ :=
  ((g.coeff n : ℤ) : ℂ) * x ^ n

/-- Pointwise norm of an evaluation summand: `‖c n · x ^ n‖ = |c n| · ‖x‖^n`. -/
lemma norm_evalTerm (x : ℂ) (g : LaurentSeries ℤ) (n : ℤ) :
    ‖evalTerm x g n‖ = |(g.coeff n : ℝ)| * ‖x‖ ^ n := by
  rw [evalTerm, norm_mul, norm_zpow]
  congr 1
  simp

/-- The positive-index part of the evaluation sum is summable for a tempered series at a point
with `‖x‖ ≤ r < ρ`. -/
lemma summable_eval_nat_pos {r : ℝ} {f : LaurentSeries ℤ} {x : ℂ}
    (hf : IsFixedRadiusLaurent r f) (hx : ‖x‖ ≤ r) :
    Summable (fun n : ℕ => evalTerm x f (n : ℤ)) := by
  obtain ⟨ρ, hrρ, hdecay⟩ := hf
  obtain ⟨C, hC0, hC⟩ := exists_coeff_bound hdecay
  have hxρ : ‖x‖ < ρ := lt_of_le_of_lt hx hrρ
  have hρpos : 0 < ρ := lt_of_le_of_lt (norm_nonneg x) hxρ
  refine Summable.of_norm_bounded (g := fun n : ℕ => C * (‖x‖ / ρ) ^ n) ?_ ?_
  · have hratio : 0 ≤ ‖x‖ / ρ := div_nonneg (norm_nonneg x) hρpos.le
    have hratio1 : ‖x‖ / ρ < 1 := (div_lt_one hρpos).mpr hxρ
    simpa using (summable_geometric_of_lt_one hratio hratio1).mul_left C
  · intro n
    rw [norm_evalTerm, zpow_natCast]
    have hpow : ‖x‖ ^ n = ρ ^ n * (‖x‖ / ρ) ^ n := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [hpow]
    rw [show |(f.coeff (n : ℤ) : ℝ)| * (ρ ^ n * (‖x‖ / ρ) ^ n)
        = (|(f.coeff (n : ℤ) : ℝ)| * ρ ^ n) * (‖x‖ / ρ) ^ n by ring]
    exact mul_le_mul_of_nonneg_right (hC n) (pow_nonneg (div_nonneg (norm_nonneg x) hρpos.le) n)

/-- The negative-index part of the evaluation sum is summable: it is a finite sum, since the
support of a Laurent series is bounded below. -/
lemma summable_eval_nat_neg {f : LaurentSeries ℤ} {x : ℂ} :
    Summable (fun n : ℕ => evalTerm x f (-(n : ℤ))) := by
  set N : ℕ := (-f.order).toNat + 1 with hN
  apply summable_of_ne_finset_zero (s := Finset.range N)
  intro b hb
  rw [Finset.mem_range, not_lt] at hb
  have hbcast : ((N : ℕ) : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  have hself : (-f.order : ℤ) ≤ ((-f.order).toNat : ℤ) := Int.self_le_toNat _
  have hNcast : ((N : ℕ) : ℤ) = ((-f.order).toNat : ℤ) + 1 := by
    simp only [hN]; push_cast; ring
  have hlt : -(b : ℤ) < f.order := by omega
  rw [evalTerm, coeff_eq_zero_of_lt_order hlt]
  simp

/-- **The evaluation sum converges.** For a fixed-radius Laurent series `f` with `0 < r < 1` and
a point `x` with `0 < ‖x‖ ≤ r`, the `ℤ`-indexed sum `∑' n, c n · x ^ n` is summable. -/
theorem summable_eval {r : ℝ} {f : LaurentSeries ℤ} {x : ℂ}
    (hf : IsFixedRadiusLaurent r f) (hx : ‖x‖ ≤ r) :
    Summable (fun n : ℤ => evalTerm x f n) :=
  summable_int_iff_summable_nat_and_neg.mpr
    ⟨summable_eval_nat_pos hf hx, summable_eval_nat_neg⟩

/-- Evaluation of a fixed-radius Laurent series at a complex point. -/
noncomputable def eval (x : ℂ) (g : LaurentSeries ℤ) : ℂ :=
  ∑' n : ℤ, evalTerm x g n

/-- **Additivity of evaluation** on fixed-radius series at a point with `‖x‖ ≤ r`. -/
theorem eval_add {r : ℝ} {f g : LaurentSeries ℤ} {x : ℂ}
    (hf : IsFixedRadiusLaurent r f) (hg : IsFixedRadiusLaurent r g) (hx : ‖x‖ ≤ r) :
    eval x (f + g) = eval x f + eval x g := by
  rw [eval, eval, eval]
  have hsumf := summable_eval hf hx
  have hsumg := summable_eval hg hx
  have hpt : ∀ n : ℤ, evalTerm x (f + g) n = evalTerm x f n + evalTerm x g n := by
    intro n
    rw [evalTerm, evalTerm, evalTerm, HahnSeries.coeff_add, Int.cast_add]
    ring
  rw [tsum_congr hpt]
  exact hsumf.tsum_add hsumg

-- Now assemble eval_mul
lemma norm_eval_summable {r : ℝ} {f : LaurentSeries ℤ} {x : ℂ}
    (hf : IsFixedRadiusLaurent r f) (hx : ‖x‖ ≤ r) :
    Summable (fun n : ℤ => ‖evalTerm x f n‖) := by
  obtain ⟨ρ, hrρ, hdecay⟩ := hf
  obtain ⟨C, hC0, hC⟩ := exists_coeff_bound hdecay
  have hxρ : ‖x‖ < ρ := lt_of_le_of_lt hx hrρ
  have hρpos : 0 < ρ := lt_of_le_of_lt (norm_nonneg x) hxρ
  have hr0 : 0 ≤ ‖x‖ / ρ := div_nonneg (norm_nonneg x) hρpos.le
  have hr1 : ‖x‖ / ρ < 1 := (div_lt_one hρpos).mpr hxρ
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine Summable.of_norm_bounded (g := fun n : ℕ => C * (‖x‖ / ρ) ^ n) ?_ ?_
    · simpa using (summable_geometric_of_lt_one hr0 hr1).mul_left C
    · intro n
      rw [norm_norm, norm_evalTerm, zpow_natCast]
      have hpow : ‖x‖ ^ n = ρ ^ n * (‖x‖ / ρ) ^ n := by rw [← mul_pow]; congr 1; field_simp
      rw [hpow, show |(f.coeff (n:ℤ) : ℝ)| * (ρ^n * (‖x‖/ρ)^n) = (|(f.coeff (n:ℤ):ℝ)| * ρ^n) * (‖x‖/ρ)^n by ring]
      exact mul_le_mul_of_nonneg_right (hC n) (pow_nonneg hr0 n)
  · set N : ℕ := (-f.order).toNat + 1 with hN
    apply summable_of_ne_finset_zero (s := Finset.range N)
    intro b hb
    rw [Finset.mem_range, not_lt] at hb
    have hbcast : ((N : ℕ) : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    have hNcast : ((N : ℕ) : ℤ) = ((-f.order).toNat : ℤ) + 1 := by simp only [hN]; push_cast; ring
    have hlt : -(b : ℤ) < f.order := by omega
    rw [evalTerm, coeff_eq_zero_of_lt_order hlt]
    simp

lemma evalTerm_mul {f g : LaurentSeries ℤ} {x : ℂ} (hx : x ≠ 0) (n : ℤ) :
    evalTerm x (f * g) n =
      ∑ p ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support n,
        evalTerm x f p.1 * evalTerm x g p.2 := by
  rw [evalTerm, HahnSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨h1, h2, hsum⟩ := Finset.mem_antidiagonal.mp hp
  rw [evalTerm, evalTerm]; push_cast
  rw [show (f.coeff p.1 : ℂ) * (g.coeff p.2 : ℂ) * x ^ n
      = (f.coeff p.1 : ℂ) * x ^ p.1 * ((g.coeff p.2 : ℂ) * x ^ p.2) by
    rw [← hsum, zpow_add₀ hx]; ring]

/-- The fiber sum over `{q // q.1 + q.2 = n}` of products of evaluation summands equals the
(well-ordered) antidiagonal finset sum: off the antidiagonal one of the two coefficients vanishes. -/
lemma fiber_tsum_eq_anti {f g : LaurentSeries ℤ} {x : ℂ} (n : ℤ) :
    (∑' c : {q : ℤ × ℤ // q.1 + q.2 = n}, evalTerm x f c.val.1 * evalTerm x g c.val.2)
      = ∑ p ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support n,
          evalTerm x f p.1 * evalTerm x g p.2 := by
  classical
  set s := Finset.antidiagonal f.isPWO_support g.isPWO_support n with hs
  have key : ∀ c : {q : ℤ × ℤ // q.1 + q.2 = n},
      evalTerm x f c.val.1 * evalTerm x g c.val.2 ≠ 0 → c.val ∈ s := by
    intro c hc
    rw [hs, Finset.mem_antidiagonal]
    refine ⟨?_, ?_, c.property⟩
    · rw [HahnSeries.mem_support]; intro h0
      apply hc; rw [evalTerm, h0]; simp
    · rw [HahnSeries.mem_support]; intro h0
      apply hc
      rw [evalTerm, evalTerm, h0]; simp
  let emb : {p // p ∈ s} ↪ {q : ℤ × ℤ // q.1 + q.2 = n} :=
    ⟨fun p => ⟨p.val, (Finset.mem_antidiagonal.mp (by rw [← hs]; exact p.property)).2.2⟩,
     fun a b hab => by simp only [Subtype.mk.injEq] at hab; exact Subtype.ext hab⟩
  have hsupp : ∀ c : {q : ℤ × ℤ // q.1 + q.2 = n}, c ∉ s.attach.map emb →
      evalTerm x f c.val.1 * evalTerm x g c.val.2 = 0 := by
    intro c hc
    by_contra hne
    apply hc
    have hmem := key c hne
    refine Finset.mem_map.mpr ⟨⟨c.val, hmem⟩, Finset.mem_attach _ _, ?_⟩
    exact Subtype.ext rfl
  rw [tsum_eq_sum hsupp, Finset.sum_map]
  have hred : (∑ y ∈ s.attach, evalTerm x f (emb y).val.1 * evalTerm x g (emb y).val.2)
      = ∑ y ∈ s.attach, evalTerm x f y.val.1 * evalTerm x g y.val.2 := by
    apply Finset.sum_congr rfl
    intro y _
    rfl
  rw [hred, Finset.sum_attach s (fun p => evalTerm x f p.1 * evalTerm x g p.2)]

theorem eval_mul {r : ℝ} {f g : LaurentSeries ℤ} {x : ℂ}
    (hf : IsFixedRadiusLaurent r f) (hg : IsFixedRadiusLaurent r g)
    (hx : ‖x‖ ≤ r) (hx0 : x ≠ 0) :
    eval x (f * g) = eval x f * eval x g := by
  have hnf := norm_eval_summable hf hx
  have hng := norm_eval_summable hg hx
  have hprod : Summable (fun p : ℤ × ℤ => evalTerm x f p.1 * evalTerm x g p.2) :=
    summable_mul_of_summable_norm hnf hng
  have hsf : Summable (fun n : ℤ => evalTerm x f n) := hnf.of_norm
  have hsg : Summable (fun n : ℤ => evalTerm x g n) := hng.of_norm
  rw [eval, eval, eval, hsf.tsum_mul_tsum hsg hprod]
  set e := Equiv.sigmaFiberEquiv (fun p : ℤ × ℤ => p.1 + p.2) with he
  have hprod' : Summable (fun c : (y : ℤ) × {q : ℤ × ℤ // q.1 + q.2 = y} =>
      evalTerm x f (e c).1 * evalTerm x g (e c).2) := e.summable_iff.mpr hprod
  rw [← e.tsum_eq (fun p : ℤ × ℤ => evalTerm x f p.1 * evalTerm x g p.2)]
  rw [hprod'.tsum_sigma]
  apply tsum_congr
  intro n
  rw [evalTerm_mul hx0 n]
  -- need: ∑' c, evalTerm x f (e ⟨n,c⟩).1 * evalTerm x g (e ⟨n,c⟩).2 = antidiag sum
  have : ∀ c : {q : ℤ × ℤ // q.1 + q.2 = n}, e ⟨n, c⟩ = c.val := by
    intro c; rw [he]; exact Equiv.sigmaFiberEquiv_apply _ _
  simp_rw [this]
  exact (fiber_tsum_eq_anti n).symm

end CondensedAnalytic.Proofs
