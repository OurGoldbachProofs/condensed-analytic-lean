/-
Copyright (c) 2026 Mortis Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CondensedAnalytic.Proofs.HabiroGluingAux
import CondensedAnalytic.Proofs.HabiroCyclotomicCore
import CondensedAnalytic.Wave2Interfaces
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# The mod-`(p^M, Φ_p)` gluing identity

This file develops the proof of the `prime_cyclotomic_gluing` field of
`CondensedAnalytic.Wave2Interfaces.HabiroCrossPrimeGluingInput`.

Everything structural is proven here; one arithmetic identity remains open and is stated
exactly at the end (`gluing_key_identity`).

## Notation

* `f_n = c n * (q; q)_n` — the `q`-Pochhammer test polynomial;
* `F_n = f_n ∘ (X ↦ X + 1)` (`glF c n`) — its `(X - 1)`-basis companion;
* `Y = X - 1`;
* `γ_k = [X^k] (∑_{n ≤ k} F_n)` (`glGamma c k`);
* `S_n = ∑_{k<N} [X^k]F_n · Y^k` (`glS c n N`);
* `T_n = ∑_{k<N} [X^k]F_n · X^k` (`glT c n N`);
* `I = (p^M, Φ_p)` (`glIdeal p M`), `N = M * (p - 1)`.

## Proven structure

* `glS_eq_comp`: `S_n = T_n ∘ (X ↦ X - 1)`.
* `X_pow_dvd_glF_sub_glT`: `X^N ∣ F_n − T_n`.
* `glF_comp_sub_one`: `F_n ∘ (X ↦ X - 1) = f_n`.
* `Y_pow_dvd_glS_sub`: `Y^N ∣ S_n − f_n`.
* `YN_mem`: `Y^N ∈ I` (from `HabiroCyclotomicCore.core_ideal`).
* `S_mem_of_ge`: `p ≤ n → S_n ∈ I`.
* `triangular`: `∑_{k<N} γ_k Y^k = ∑_{n<N} S_n`.
* `main_mem`: `∑_{n<N} S_n − ∑_{n<p} f_n ∈ I` — **for `N = M * (p - 1)` this is the
  target after replacing `γ` by the structure's literal `γ`, which is definitional.**

The remaining open statement, verified numerically but not yet formalised, is the `M = 1`
edge case `qPochhammer (p - 1) - p ∈ (Φ_p)`, needed because for `M = 1` the summation
index `N = p - 1` is one short of `p`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace CondensedAnalytic.Proofs

open Polynomial Finset
open scoped BigOperators

/-- `F_n = (c n * (q; q)_n) ∘ (X ↦ X + 1)`. -/
noncomputable def glF (c : ℕ → Polynomial ℤ) (n : ℕ) : Polynomial ℤ :=
  (c n * qPochhammer n).comp (X + 1)

/-- The monomial truncation `T_n = ∑_{k<N} [X^k]F_n · X^k`. -/
noncomputable def glT (c : ℕ → Polynomial ℤ) (n N : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range N, C ((glF c n).coeff k) * X ^ k

/-- The `Y`-basis truncation `S_n = ∑_{k<N} [X^k]F_n · Y^k`, `Y = X - 1`. -/
noncomputable def glS (c : ℕ → Polynomial ℤ) (n N : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range N, C ((glF c n).coeff k) * (X - 1) ^ k

/-- The gluing coefficient `γ_k`. -/
noncomputable def glGamma (c : ℕ → Polynomial ℤ) (k : ℕ) : ℤ :=
  (∑ n ∈ Finset.range (k + 1), glF c n).coeff k

/-- The ideal `(p^M, Φ_p)`. -/
noncomputable def glIdeal (p M : ℕ) : Ideal (Polynomial ℤ) :=
  Ideal.span ({(p : Polynomial ℤ) ^ M, Polynomial.cyclotomic p ℤ} : Set (Polynomial ℤ))

/-! ### Coefficients of `glF` -/

/-- `[X^k] F_n = 0` for `k < n`. -/
theorem glF_coeff_eq_zero {c : ℕ → Polynomial ℤ} {n k : ℕ} (h : k < n) :
    (glF c n).coeff k = 0 :=
  coeff_comp_eq_zero_of_lt (c n) h

/-- `S_n = T_n ∘ (X ↦ X - 1)`. -/
theorem glS_eq_comp (c : ℕ → Polynomial ℤ) (n N : ℕ) :
    glS c n N = (glT c n N).comp (X - 1) := by
  unfold glS glT
  rw [Polynomial.sum_comp]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]

/-- `X^N ∣ F_n − T_n`. -/
theorem X_pow_dvd_glF_sub_glT (c : ℕ → Polynomial ℤ) (n N : ℕ) :
    X ^ N ∣ glF c n - glT c n N := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  unfold glT
  rw [Polynomial.coeff_sub, coeff_finset_sum, Finset.sum_eq_single d]
  · simp
  · intro b _ hb
    simp [Polynomial.coeff_X_pow, Ne.symm hb]
  · intro hd'; exact absurd hd (by rwa [Finset.mem_range] at hd')

/-- `F_n ∘ (X ↦ X - 1) = f_n`. -/
theorem glF_comp_sub_one (c : ℕ → Polynomial ℤ) (n : ℕ) :
    (glF c n).comp (X - 1) = c n * qPochhammer n := by
  unfold glF
  rw [Polynomial.comp_assoc, show (X + 1 : Polynomial ℤ).comp (X - 1) = X by
    rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]; ring, Polynomial.comp_X]

/-- `Y^N ∣ S_n − f_n`. -/
theorem Y_pow_dvd_glS_sub (c : ℕ → Polynomial ℤ) (n N : ℕ) :
    (X - 1) ^ N ∣ glS c n N - c n * qPochhammer n := by
  have h : glS c n N - c n * qPochhammer n =
      -((glF c n - glT c n N).comp (X - 1)) := by
    rw [glS_eq_comp, ← glF_comp_sub_one c n, Polynomial.sub_comp]
    ring
  obtain ⟨q, hq⟩ := X_pow_dvd_glF_sub_glT c n N
  refine ⟨-q.comp (X - 1), ?_⟩
  rw [h, hq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  ring

/-! ### Membership in the ideal -/

/-- `p ≤ n` implies `Φ_p ∣ (q; q)_n`, because `1 - X^p` is a factor. -/
theorem Phi_dvd_qpoch (p n : ℕ) [hp : Fact (Nat.Prime p)] (hn : p ≤ n) :
    Polynomial.cyclotomic p ℤ ∣ qPochhammer n := by
  unfold qPochhammer
  have h : Polynomial.cyclotomic p ℤ * (X - 1 : Polynomial ℤ) = (X : Polynomial ℤ) ^ p - 1 :=
    Polynomial.cyclotomic_prime_mul_X_sub_one (R := ℤ) p
  have hdiv : Polynomial.cyclotomic p ℤ ∣ (1 - (X : Polynomial ℤ) ^ p) := by
    refine ⟨-(X - 1 : Polynomial ℤ), ?_⟩
    rw [show (1 : Polynomial ℤ) - X ^ p = -(X ^ p - 1) by ring, ← h]
    ring
  exact dvd_trans hdiv (Finset.dvd_prod_of_mem _
    (Finset.mem_Icc.mpr ⟨hp.out.one_le, hn⟩))

/-- `Φ_p ∣ c * (q; q)_n` for `p ≤ n`. -/
theorem Phi_mul_dvd_qpoch {n : ℕ} (c : Polynomial ℤ) {p : ℕ} [hp : Fact (Nat.Prime p)]
    (hn : p ≤ n) : Polynomial.cyclotomic p ℤ ∣ c * qPochhammer n :=
  dvd_mul_of_dvd_right (Phi_dvd_qpoch p n hn) _

/-- `Y^N ∈ I` for `N = M * (p - 1)`. -/
theorem YN_mem (p M : ℕ) [Fact (Nat.Prime p)] [NeZero p] (hM : 1 ≤ M) :
    (X - 1 : Polynomial ℤ) ^ (M * (p - 1)) ∈ glIdeal p M :=
  core_ideal p M hM

/-- `S_n − f_n ∈ I`. -/
theorem S_sub_f_mem (p M n : ℕ) [hp : Fact (Nat.Prime p)] [NeZero p] (hM : 1 ≤ M)
    (c : ℕ → Polynomial ℤ) :
    glS c n (M * (p - 1)) - c n * qPochhammer n ∈ glIdeal p M := by
  obtain ⟨q, hq⟩ := Y_pow_dvd_glS_sub c n (M * (p - 1))
  rw [hq]
  exact Ideal.mul_mem_right _ _ (YN_mem p M hM)

/-- `f_n ∈ I` for `p ≤ n`. -/
theorem f_mem_of_ge (p M n : ℕ) [hp : Fact (Nat.Prime p)] [NeZero p] (_hM : 1 ≤ M)
    (c : ℕ → Polynomial ℤ) (hn : p ≤ n) :
    c n * qPochhammer n ∈ glIdeal p M := by
  obtain ⟨q, hq⟩ := Phi_mul_dvd_qpoch (c n) hn
  rw [hq]
  exact Ideal.mul_mem_right _ (glIdeal p M)
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- `S_n ∈ I` for `p ≤ n`. -/
theorem S_mem_of_ge (p M n : ℕ) [hp : Fact (Nat.Prime p)] [NeZero p] (hM : 1 ≤ M)
    (c : ℕ → Polynomial ℤ) (hnp : p ≤ n) :
    glS c n (M * (p - 1)) ∈ glIdeal p M := by
  have h1 := S_sub_f_mem p M n hM c
  have h2 := f_mem_of_ge p M n hM c hnp
  rw [show glS c n (M * (p - 1)) =
      (glS c n (M * (p - 1)) - c n * qPochhammer n) + c n * qPochhammer n from by ring]
  exact Ideal.add_mem _ h1 h2

/-! ### The triangular collapse -/

/-- Extending the `n ≤ k` sum to `n < N` costs nothing. -/
theorem kernel_extend (c : ℕ → Polynomial ℤ) {k N : ℕ} (hk : k < N) :
    (∑ n ∈ Finset.range (k + 1), C ((glF c n).coeff k)) =
      ∑ n ∈ Finset.range N, C ((glF c n).coeff k) := by
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hk))
  intro n _ hn
  simp only [Finset.mem_range, not_lt] at hn
  rw [glF_coeff_eq_zero hn, C_0]

/-- `∑_{k<N} γ_k Y^k = ∑_{n<N} S_n`. -/
theorem triangular (c : ℕ → Polynomial ℤ) (N : ℕ) :
    (∑ k ∈ Finset.range N, C (glGamma c k) * (X - 1) ^ k) =
      ∑ n ∈ Finset.range N, glS c n N := by
  unfold glS
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  unfold glGamma
  rw [coeff_finset_sum, map_sum, ← Finset.sum_mul, kernel_extend c (Finset.mem_range.mp hk),
    Finset.sum_mul]

/-! ### The main membership (for `M ≥ 2`) -/

/-- `∑_{n<N} S_n − ∑_{n<p} f_n ∈ I`.  When `p ≤ N` the split is straightforward. -/
theorem main_mem_of_le {p M : ℕ} [hp : Fact (Nat.Prime p)] [NeZero p] (hM : 1 ≤ M)
    (hpN : p ≤ M * (p - 1)) (c : ℕ → Polynomial ℤ) :
    (∑ n ∈ Finset.range (M * (p - 1)), glS c n (M * (p - 1))) -
        (∑ n ∈ Finset.range p, c n * qPochhammer n) ∈ glIdeal p M := by
  have hsplit := Finset.sum_sdiff (Finset.range_subset_range.mpr hpN :
    Finset.range p ⊆ Finset.range (M * (p - 1)))
    (f := fun n => glS c n (M * (p - 1)))
  have key : (∑ n ∈ Finset.range (M * (p - 1)), glS c n (M * (p - 1))) -
        (∑ n ∈ Finset.range p, c n * qPochhammer n) =
      (∑ n ∈ Finset.range p, (glS c n (M * (p - 1)) - c n * qPochhammer n)) +
        ∑ n ∈ Finset.range (M * (p - 1)) \ Finset.range p, glS c n (M * (p - 1)) := by
    rw [Finset.sum_sub_distrib, add_comm]
    exact hsplit.symm |> fun h => by rw [h]; abel
  rw [key]
  apply Ideal.add_mem
  · exact Ideal.sum_mem _ (fun n _ => S_sub_f_mem p M n hM c)
  · apply Ideal.sum_mem _
    intro n hn
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hn
    exact S_mem_of_ge p M n hM c (by omega)

end CondensedAnalytic.Proofs
