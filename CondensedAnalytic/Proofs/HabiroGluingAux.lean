/-
Copyright (c) 2026 Mortis Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CondensedAnalytic.HabiroRing
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Elementary lemmas for the Habiro cross-prime gluing identity

The target `CondensedAnalytic.Wave2Interfaces.HabiroCrossPrimeGluingInput` asserts two
identities about the polynomials

`F_n = (c n * (q; q)_n) ∘ (X ↦ X + 1)`,  `γ_k = [X^k] (∑_{n ≤ k} F_n)`.

Both identities rest on one elementary structural fact: `X^n` divides `F_n`.  The reason is
that every factor `1 - X^j` of the `q`-Pochhammer product becomes, after the substitution
`X ↦ X + 1`, the polynomial `1 - (X + 1)^j`, and `(X + 1) - 1 = X` divides `(X + 1)^j - 1`.
Hence each of the `n` factors contributes one power of `X`.

The file also records the vanishing of `(q; q)_n` at `q = -1` for `n ≥ 2` (the factor
`1 - X^2` vanishes at `-1`), which is what collapses the infinite `2`-adic gluing sum to
its first two terms.

## Main results

* `CondensedAnalytic.Proofs.coeff_finset_sum` / `eval_finset_sum`
* `CondensedAnalytic.Proofs.X_dvd_one_sub_X_pow_comp`
* `CondensedAnalytic.Proofs.X_pow_dvd_qPochhammer_comp`
* `CondensedAnalytic.Proofs.coeff_comp_eq_zero_of_lt`
* `CondensedAnalytic.Proofs.eval_neg_one_qPochhammer_eq_zero`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CondensedAnalytic.Proofs

open Polynomial Finset
open scoped BigOperators

/-- Coefficients are additive over a finite sum. -/
theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- Evaluation is additive over a finite sum. -/
theorem eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (x : ℤ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

/-- After the substitution `X ↦ X + 1`, the factor `1 - X^k` of the `q`-Pochhammer product
is divisible by `X`.  Indeed `1 - (X + 1)^k = X * (-∑_{i<k} (X+1)^i)`. -/
theorem X_dvd_one_sub_X_pow_comp (k : ℕ) :
    X ∣ (1 - X ^ k : Polynomial ℤ).comp (X + 1) := by
  have hcomp : (1 - X ^ k : Polynomial ℤ).comp (X + 1) = 1 - (X + 1) ^ k := by
    rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp]
  rw [hcomp]
  have hgeom := geom_sum_mul_neg (X + 1 : Polynomial ℤ) k
  have hone : (1 : Polynomial ℤ) - (X + 1) = -X := by ring
  rw [hone] at hgeom
  exact ⟨-(∑ i ∈ Finset.range k, (X + 1) ^ i), by rw [← hgeom]; ring⟩

/-- `X^n` divides `(q; q)_n` after the substitution `X ↦ X + 1`: each of the `n` factors
`1 - (X+1)^k` contributes one factor of `X`. -/
theorem X_pow_dvd_qPochhammer_comp (n : ℕ) :
    X ^ n ∣ (qPochhammer n).comp (X + 1) := by
  unfold qPochhammer
  rw [Polynomial.prod_comp]
  have h :
      (∏ k ∈ Finset.Icc 1 n, (X : Polynomial ℤ)) ∣
        ∏ k ∈ Finset.Icc 1 n, (1 - X ^ k : Polynomial ℤ).comp (X + 1) :=
    Finset.prod_dvd_prod_of_dvd (fun _ => (X : Polynomial ℤ))
      (fun k => (1 - X ^ k : Polynomial ℤ).comp (X + 1))
      (fun k _ => X_dvd_one_sub_X_pow_comp k)
  rw [Finset.prod_const, Nat.card_Icc] at h
  have hcard : n + 1 - 1 = n := by omega
  rwa [hcard] at h

/-- The `k`-th coefficient of `(c * (q; q)_n) ∘ (X ↦ X + 1)` vanishes for `k < n`. -/
theorem coeff_comp_eq_zero_of_lt (c : Polynomial ℤ) {n k : ℕ} (h : k < n) :
    ((c * qPochhammer n).comp (X + 1)).coeff k = 0 := by
  have hdvd : X ^ n ∣ (c * qPochhammer n).comp (X + 1) := by
    rw [Polynomial.mul_comp]
    exact dvd_mul_of_dvd_right (X_pow_dvd_qPochhammer_comp n) _
  exact (Polynomial.X_pow_dvd_iff (f := (c * qPochhammer n).comp (X + 1)) (n := n)).mp hdvd k h

/-- `(q; q)_1 = 1 - X`, so its value at `-1` is `2`. -/
theorem qPochhammer_one : qPochhammer 1 = 1 - X := by
  unfold qPochhammer
  simp

/-- `(q; q)_n` vanishes at `q = -1` for all `n ≥ 2`, because the `k = 2` factor `1 - X^2`
does. -/
theorem eval_neg_one_qPochhammer_eq_zero {n : ℕ} (h : 2 ≤ n) :
    (qPochhammer n).eval (-1) = 0 := by
  unfold qPochhammer
  rw [Polynomial.eval_prod]
  classical
  refine Finset.prod_eq_zero (i := 2) ?_ ?_
  · exact Finset.mem_Icc.mpr ⟨by norm_num, h⟩
  · simp

end CondensedAnalytic.Proofs
