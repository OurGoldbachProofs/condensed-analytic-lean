import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Proved from Mathlib Polynomial.taylor lemmas.
-/

open Polynomial

private lemma gasTaylor_term_eq {K : Type} [Field K] [CharZero K]
    (a : K) (P : Polynomial K) (n : ℕ) :
    Polynomial.C (a ^ n / (Nat.factorial n : K)) * (Polynomial.derivative^[n] P)
      = Polynomial.C (a ^ n) * Polynomial.hasseDeriv n P := by
  have h := congrFun (Polynomial.factorial_smul_hasseDeriv (R := K) (k := n)) P
  have hfac : (Polynomial.derivative^[n] P) =
      Polynomial.C (Nat.factorial n : K) * Polynomial.hasseDeriv n P := by
    rw [← h]
    simp
  rw [hfac, ← mul_assoc, ← Polynomial.C_mul]
  congr 1
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

private lemma gasTaylor_eq {K : Type} [Field K] [CharZero K]
    (a : K) (P : Polynomial K) :
    (∑ n ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (a ^ n / (Nat.factorial n : K)) * (Polynomial.derivative^[n] P))
      = Polynomial.taylor a P := by
  simp_rw [gasTaylor_term_eq]
  ext k
  rw [Polynomial.taylor_coeff]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul]
  rw [Polynomial.eval_eq_sum_range' (p := Polynomial.hasseDeriv k P)
      (n := P.natDegree + 1) (by
        have h := Polynomial.natDegree_hasseDeriv_le (p := P) k
        exact lt_of_le_of_lt (le_trans h (Nat.sub_le _ _)) (Nat.lt_succ_self _)) a]
  refine Finset.sum_congr rfl ?_
  intro n hn
  simp only [Polynomial.hasseDeriv_coeff]
  rw [show k + n = n + k by omega]
  have hchoose : (n + k).choose n = (n + k).choose k := Nat.choose_symm_add
  rw [hchoose]
  ring

theorem Conjectures.Goldbach.GasFormalTaylorGroupoid :
    ∀ (K : Type) [Field K] [CharZero K],
      let T (a : K) (P : Polynomial K) : Polynomial K :=
        ∑ n ∈ Finset.range (P.natDegree + 1),
          Polynomial.C (a ^ n / (Nat.factorial n : K)) * (Polynomial.derivative^[n] P)
      (∀ a : K, ∀ P Q : Polynomial K, T a (P * Q) = T a P * T a Q) ∧
      (∀ a b : K, ∀ P : Polynomial K, T a (T b P) = T (a + b) P) ∧
      (∀ a : K, ∀ P : Polynomial K, T a P = P.comp (Polynomial.X + Polynomial.C a)) := by
  intro K _ _
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro a P Q
    rw [gasTaylor_eq a (P * Q), gasTaylor_eq a P, gasTaylor_eq a Q, Polynomial.taylor_mul]
  · intro a b P
    rw [gasTaylor_eq b P, gasTaylor_eq a (Polynomial.taylor b P), gasTaylor_eq (a + b) P,
      Polynomial.taylor_taylor]
  · intro a P
    rw [gasTaylor_eq a P, Polynomial.taylor_apply]
