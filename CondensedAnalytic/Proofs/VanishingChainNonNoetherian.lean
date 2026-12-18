/-
Copyright (c) 2026 Mortis Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CondensedAnalytic.Wave3Assembly
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# A vanishing chain obstructs Noetherianity (Valle Thiele 2025, Theorem A, sub-task 7c)

Task `L-goldbach-gas-vanishing-chain-nonnoetherian`. Let `S ≤ ℂ⟦X⟧` be a **growth-controlled**
subring: membership is equivalent to the coefficient bound
`‖coeff m f‖ ≤ C * (m + 1) ^ k`. Such an `S` is a ring of "tempered" power series. Suppose
`z : ℕ → ℂ` lies in the open unit disc and `b : ℕ → S` is a **strict vanishing chain**:

* `b N` vanishes at `z k` for every `k ≥ N`;
* `b N` does *not* vanish at `z k` for any `k < N`.

Then `S` is not Noetherian.

## The independence argument

The naive guess is to evaluate a hypothetical relation `b N = ∑_{i<N} c i * b i` at `z N`. That
fails: at `z N` **every** `b i` with `i ≤ N` vanishes (`b N` because `N ≥ N`, and `b i` for `i < N`
because `N ≥ i`), so both sides are `0` and no contradiction ensues.

The correct evaluation point is `z (N - 1)` (for `N ≥ 1`):

* `b N (z (N-1)) ≠ 0`, because `N - 1 < N` and `b N` is prescribed non-vanishing there;
* `b i (z (N-1)) = 0` for every `i < N`, because `i ≤ N - 1` and `b i` vanishes at every `z k`
  with `k ≥ i`.

Hence `b N ∉ span {b i : i < N}`, and the ideals `I N := span {b 0, …, b (N-1)}` are strictly
increasing. Since `b N ≠ 0` for `N ≥ 1` (a vanishing element would violate the non-vanishing
clause at `k = 0`), the tail `J N := I (N+1)` is *uniformly* strictly increasing, contradicting
the ascending chain condition furnished by `IsNoetherianRing S`.

The evaluation functional `ev z f = ∑' m, coeff m f * z ^ m` is shown to be `ℂ`-linear and
multiplicative on tempered series by absolute convergence
(`Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm` together with
`PowerSeries.coeff_mul`).

## Main result

* `CondensedAnalytic.Proofs.vanishingChain_nonnoetherian`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace CondensedAnalytic.Proofs

open PowerSeries

/-- The growth predicate attached to a tempered subring of `ℂ⟦X⟧`. -/
def Tempered (f : PowerSeries ℂ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), ∀ m : ℕ, ‖PowerSeries.coeff m f‖ ≤ C * ((m : ℝ) + 1) ^ k

/-! ### Summability of the coefficient series -/

/-- For a tempered `f` and `‖z‖ < 1`, the real series `∑ ‖coeff m f‖ * ‖z‖ ^ m` converges.

The growth bound `‖coeff m f‖ ≤ C (m+1)^k` has a non-negative majorant `|C| (m+1)^k ‖z‖^m`. By
`add_pow_le`, `(m+1)^k ≤ 2^k (m^k + 1)`, so it suffices to know summability of `m^k r^m` and `r^m`,
which is the classical geometric-series estimate (`summable_pow_mul_geometric_of_norm_lt_one`). -/
lemma summable_abs_coeff_mul_pow {f : PowerSeries ℂ} (hf : Tempered f) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun m : ℕ => ‖PowerSeries.coeff m f‖ * ‖z‖ ^ m := by
  obtain ⟨C, k, hC⟩ := hf
  set r : ℝ := ‖z‖ with hr_def
  have hr0 : 0 ≤ r := norm_nonneg z
  have hrn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hnat : Summable fun m : ℕ => (m : ℝ) ^ k * r ^ m :=
    summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) k hrn
  have hone : Summable fun m : ℕ => r ^ m :=
    summable_geometric_of_norm_lt_one (R := ℝ) hrn
  -- Majorant `2^k * (m^k * r^m + r^m)` for `(m+1)^k * r^m`.
  have hmaj : Summable fun m : ℕ => (2 : ℝ) ^ k * ((m : ℝ) ^ k * r ^ m + r ^ m) :=
    (hnat.add hone).mul_left ((2 : ℝ) ^ k)
  have hgeom : Summable fun m : ℕ => ((m : ℝ) + 1) ^ k * r ^ m := by
    refine Summable.of_nonneg_of_le (f := fun m : ℕ =>
      (2 : ℝ) ^ k * ((m : ℝ) ^ k * r ^ m + r ^ m)) (g := fun m : ℕ =>
      ((m : ℝ) + 1) ^ k * r ^ m) (fun m => ?_) (fun m => ?_) hmaj
    · positivity
    · have hX : ((m : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * ((m : ℝ) ^ k + 1) := by
        have h1 : ((m : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ (k - 1) * ((m : ℝ) ^ k + 1 ^ k) :=
          add_pow_le (by positivity) (by norm_num) k
        have h2 : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k :=
          pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
        have h3 : (0 : ℝ) ≤ (m : ℝ) ^ k + 1 ^ k := by positivity
        calc ((m : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ (k - 1) * ((m : ℝ) ^ k + 1 ^ k) := h1
          _ ≤ (2 : ℝ) ^ k * ((m : ℝ) ^ k + 1 ^ k) := mul_le_mul_of_nonneg_right h2 h3
          _ = (2 : ℝ) ^ k * ((m : ℝ) ^ k + 1) := by rw [one_pow]
      calc ((m : ℝ) + 1) ^ k * r ^ m ≤ ((2 : ℝ) ^ k * ((m : ℝ) ^ k + 1)) * r ^ m :=
            mul_le_mul_of_nonneg_right hX (pow_nonneg hr0 m)
        _ = (2 : ℝ) ^ k * ((m : ℝ) ^ k * r ^ m + r ^ m) := by ring
  -- Final majorant `|C| * ((m+1)^k * r^m)`.
  refine Summable.of_nonneg_of_le (f := fun m : ℕ => |C| * (((m : ℝ) + 1) ^ k * r ^ m))
    (g := fun m : ℕ => ‖PowerSeries.coeff m f‖ * r ^ m) (fun m => ?_) (fun m => ?_)
    (hgeom.mul_left |C|)
  · positivity
  · have h1 : ‖PowerSeries.coeff m f‖ ≤ C * ((m : ℝ) + 1) ^ k := hC m
    have h2 : C * ((m : ℝ) + 1) ^ k ≤ |C| * ((m : ℝ) + 1) ^ k :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    calc ‖PowerSeries.coeff m f‖ * r ^ m ≤ (|C| * ((m : ℝ) + 1) ^ k) * r ^ m :=
          mul_le_mul_of_nonneg_right (le_trans h1 h2) (pow_nonneg hr0 m)
      _ = |C| * (((m : ℝ) + 1) ^ k * r ^ m) := by ring

/-- Tempered series are summable at every point of the open unit disc. -/
lemma summable_evC {f : PowerSeries ℂ} (hf : Tempered f) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun m : ℕ => PowerSeries.coeff m f * z ^ m :=
  Summable.of_norm (by simpa only [norm_mul, norm_pow] using summable_abs_coeff_mul_pow hf hz)

/-- Norm summability of the coefficient series (used for the Cauchy product formula). -/
lemma summable_norm_evC {f : PowerSeries ℂ} (hf : Tempered f) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun m : ℕ => ‖PowerSeries.coeff m f * z ^ m‖ := by
  simpa only [norm_mul, norm_pow] using summable_abs_coeff_mul_pow hf hz

/-! ### The evaluation functional and its algebra structure -/

/-- Evaluation of `f : ℂ⟦X⟧` at `z`, as the convergent coefficient series. -/
noncomputable def evC (z : ℂ) (f : PowerSeries ℂ) : ℂ :=
  ∑' m : ℕ, PowerSeries.coeff m f * z ^ m

/-- Additivity of `evC` on tempered series. -/
lemma evC_add {f g : PowerSeries ℂ} {z : ℂ} (hz : ‖z‖ < 1)
    (hf : Tempered f) (hg : Tempered g) : evC z (f + g) = evC z f + evC z g := by
  have hf' : Summable fun m : ℕ => PowerSeries.coeff m f * z ^ m := summable_evC hf hz
  have hg' : Summable fun m : ℕ => PowerSeries.coeff m g * z ^ m := summable_evC hg hz
  have hsplit : (∑' m : ℕ, (PowerSeries.coeff m f * z ^ m + PowerSeries.coeff m g * z ^ m)) =
      (∑' m : ℕ, PowerSeries.coeff m f * z ^ m) +
      (∑' m : ℕ, PowerSeries.coeff m g * z ^ m) :=
    hf'.tsum_add hg'
  rw [evC, evC, evC]
  trans ∑' m : ℕ, (PowerSeries.coeff m f * z ^ m + PowerSeries.coeff m g * z ^ m)
  · exact tsum_congr fun m => by rw [map_add, add_mul]
  · exact hsplit

/-- Multiplicativity of `evC` on tempered series, via absolute convergence of the Cauchy product. -/
lemma evC_mul {f g : PowerSeries ℂ} {z : ℂ} (hz : ‖z‖ < 1)
    (hf : Tempered f) (hg : Tempered g) :
    evC z (f * g) = evC z f * evC z g := by
  have hnf := summable_norm_evC hf hz
  have hng := summable_norm_evC hg hz
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnf hng
  rw [evC, evC, evC, hprod]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun kl hkl => by
    have hkl' : kl.1 + kl.2 = n := by simpa using hkl
    rw [← hkl', pow_add]
    ring

/-! ### Evaluation on elements of a tempered subring -/

variable {S : Subring (PowerSeries ℂ)}

/-- Evaluation of an element of `S` at `z`. -/
noncomputable def ev (z : ℂ) (x : S) : ℂ :=
  ∑' m : ℕ, PowerSeries.coeff m (x : PowerSeries ℂ) * z ^ m

lemma ev_zero {z : ℂ} : ev (S := S) z 0 = 0 := by
  simp [ev]

lemma ev_add (hS : ∀ f : PowerSeries ℂ, f ∈ S ↔ Tempered f) {z : ℂ} (hz : ‖z‖ < 1)
    (x y : S) : ev z (x + y) = ev z x + ev z y := by
  have hx : Tempered (x : PowerSeries ℂ) := (hS _).1 x.2
  have hy : Tempered (y : PowerSeries ℂ) := (hS _).1 y.2
  have hcoe : ((x + y : S) : PowerSeries ℂ) = (x : PowerSeries ℂ) + (y : PowerSeries ℂ) :=
    Subring.coe_add S x y
  rw [ev, ev, ev, hcoe]
  exact evC_add hz hx hy

lemma ev_mul (hS : ∀ f : PowerSeries ℂ, f ∈ S ↔ Tempered f) {z : ℂ} (hz : ‖z‖ < 1)
    (x y : S) : ev z (x * y) = ev z x * ev z y := by
  have hx : Tempered (x : PowerSeries ℂ) := (hS _).1 x.2
  have hy : Tempered (y : PowerSeries ℂ) := (hS _).1 y.2
  have hcoe : ((x * y : S) : PowerSeries ℂ) = (x : PowerSeries ℂ) * (y : PowerSeries ℂ) :=
    Subring.coe_mul S x y
  rw [ev, ev, ev, hcoe]
  exact evC_mul hz hx hy

lemma ev_finset_sum (hS : ∀ f : PowerSeries ℂ, f ∈ S ↔ Tempered f) {z : ℂ} (hz : ‖z‖ < 1)
    {ι : Type*} (s : Finset ι) (f : ι → S) :
    ev z (∑ i ∈ s, f i) = ∑ i ∈ s, ev z (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [ev_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ev_add hS hz, ih]

/-! ### The main theorem -/

/-- **Sub-task 7c** (`L-goldbach-gas-vanishing-chain-nonnoetherian`), verbatim as
`CondensedAnalytic.VanishingChainNonNoetherianInput`.

A growth-controlled subring `S ≤ ℂ⟦X⟧` admitting a strictly vanishing chain of elements
(`b N` vanishes at `z k` iff `k ≥ N`) cannot be Noetherian. The chain of ideals
`I N = span {b 0, …, b (N-1)}` is strictly increasing because `b N` — which does not vanish at
`z (N-1)` while every earlier `b i` does — cannot lie in `I N`. -/
theorem vanishingChain_nonnoetherian : CondensedAnalytic.VanishingChainNonNoetherianInput := by
  intro S hS z hz b hb hNoeth
  have hSt : ∀ f : PowerSeries ℂ, f ∈ S ↔ Tempered f := hS
  -- The ascending chain of ideals `I N := span {b 0, …, b (N-1)}`.
  let I : ℕ → Ideal S := fun N => Ideal.span (Set.range (fun i : Fin N => b i))
  have hmono : Monotone I := by
    intro n m hnm
    dsimp only [I]
    refine Ideal.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castLE hnm i, by simp⟩
  -- `b N` lies in the next ideal.
  have hsucc : ∀ N : ℕ, b N ∈ I (N + 1) := by
    intro N
    dsimp only [I]
    exact Ideal.subset_span (Set.mem_range_self (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)))
  -- `b N` does not lie in its own ideal, for `N ≥ 1`, by evaluating at `z (N-1)`.
  have hnotmem : ∀ N : ℕ, 1 ≤ N → b N ∉ I N := by
    intro N hN hmem
    dsimp only [I] at hmem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S).1 hmem
    have hz' : ‖z (N - 1)‖ < 1 := hz (N - 1)
    have hneq : ev (z (N - 1)) (b N) ≠ 0 :=
      (hb N (N - 1)).2 (Nat.sub_one_lt (by omega))
    have hvan : ∀ i : Fin N, ev (z (N - 1)) (b i) = 0 :=
      fun i => (hb i (N - 1)).1 (Nat.le_sub_one_of_lt i.2)
    have hzero : ev (z (N - 1)) (b N) = 0 := by
      rw [← hc, ev_finset_sum hSt hz']
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [smul_eq_mul, ev_mul hSt hz', hvan i, mul_zero]
    exact hneq hzero
  -- The tail `J N := I (N+1)` is uniformly strictly increasing.
  let J : ℕ → Ideal S := fun N => I (N + 1)
  have hJmono : Monotone J := fun _ _ hnm => hmono (Nat.succ_le_succ hnm)
  have hJstrict : ∀ n : ℕ, J n < J (n + 1) := by
    intro n
    refine lt_of_le_of_ne (hJmono (Nat.le_succ n)) ?_
    intro hEq
    have hmem : b (n + 1) ∈ J n := hEq ▸ hsucc (n + 1)
    exact hnotmem (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) hmem
  -- Ascending chain condition.
  have hNoeth' : IsNoetherian S S := hNoeth
  have hwf : WellFoundedGT (Ideal S) := hNoeth'.wellFoundedGT
  obtain ⟨n, hn⟩ := wellFoundedGT_iff_monotone_chain_condition.mp hwf ⟨J, hJmono⟩
  exact (ne_of_lt (hJstrict n)) (hn (n + 1) (Nat.le_succ n))

end CondensedAnalytic.Proofs
