/-
Copyright (c) 2026 Mortis Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CondensedAnalytic.Proofs.HabiroGluingAux
import CondensedAnalytic.Wave2Interfaces
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# The mod-`p` cyclotomic nucleus for Habiro cross-prime gluing

This file isolates and proves the arithmetic core of the `prime_cyclotomic_gluing` field of
`CondensedAnalytic.Wave2Interfaces.HabiroCrossPrimeGluingInput`: the fact that, writing
`Y = X - 1`, the power `Y ^ (M * (p - 1))` lies in the ideal `(p^M, Φ_p)`.

Everything here is elementary and unconditional.  The three results are

* `mod_p_core` — reducing `Y ^ (p - 1) = Φ_p` modulo `p` (as polynomials over `ZMod p`);
* `M1_aux` — the integral lift `C p ∣ (Y ^ (p - 1) - Φ_p)`, i.e. `Y ^ (p - 1) = Φ_p + p * g`;
* `core_ideal` — `Y ^ (M * (p - 1)) ∈ Ideal.span {p ^ M, Φ_p}` for `M ≥ 1`, by induction on `M`.

The reduction `Y ^ (p - 1) = Φ_p (mod p)` is the classical fact `Y ^ (p-1) ≡ Φ_p(X) mod p`
obtained from `Φ_p = ∑_{i<p} X^i` and the Frobenius congruence `(X - 1)^p ≡ X^p - 1 (mod p)`
followed by cancelling the nonzerodivisor `X - 1`.

## Main results

* `CondensedAnalytic.Proofs.mod_p_core`
* `CondensedAnalytic.Proofs.M1_aux`
* `CondensedAnalytic.Proofs.core_ideal`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CondensedAnalytic.Proofs

open Polynomial Finset
open scoped BigOperators

/-- The reduction of `(X - 1) ^ (p - 1)` modulo `p` is `Φ_p`. -/
theorem mod_p_core (p : ℕ) [hp : Fact (Nat.Prime p)] [NeZero p] :
    Polynomial.map (Int.castRingHom (ZMod p)) ((X - 1 : Polynomial ℤ) ^ (p - 1)) =
      Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.cyclotomic p ℤ) := by
  have h1 : (X - 1 : Polynomial ℤ) * Polynomial.cyclotomic p ℤ = X ^ p - 1 := by
    rw [mul_comm, Polynomial.cyclotomic_prime_mul_X_sub_one]
  set f := Int.castRingHom (ZMod p) with hf
  have hY : Polynomial.map f (X - 1 : Polynomial ℤ) = (X - 1 : (ZMod p)[X]) := by
    rw [Polynomial.map_sub, map_X, Polynomial.map_one]
  have hmap : Polynomial.map f (X - 1 : Polynomial ℤ) *
      Polynomial.map f (Polynomial.cyclotomic p ℤ) =
      (Polynomial.map f (X : Polynomial ℤ)) ^ p - 1 := by
    rw [← Polynomial.map_mul, h1, Polynomial.map_sub, Polynomial.map_pow, map_X,
      Polynomial.map_one]
  have hchar : Polynomial.map f ((X - 1 : Polynomial ℤ) ^ p) =
      (Polynomial.map f (X : Polynomial ℤ)) ^ p - 1 := by
    rw [Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_one, sub_pow_char, one_pow]
  have hsplit : Polynomial.map f ((X - 1 : Polynomial ℤ) ^ p) =
      Polynomial.map f ((X - 1 : Polynomial ℤ) ^ (p - 1)) *
        Polynomial.map f (X - 1 : Polynomial ℤ) := by
    have hpow : (X - 1 : Polynomial ℤ) ^ p = (X - 1 : Polynomial ℤ) ^ (p - 1) * (X - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by have := hp.out.one_le; omega]
      rw [pow_succ]
    rw [hpow, Polynomial.map_mul]
  have hU : Polynomial.map f (X - 1 : Polynomial ℤ) ≠ 0 := by
    rw [hY]; exact Polynomial.X_sub_C_ne_zero 1
  rw [hsplit] at hchar
  rw [← hmap] at hchar
  exact mul_right_cancel₀ hU
    (by rw [mul_comm (Polynomial.map f (Polynomial.cyclotomic p ℤ))]; exact hchar)

/-- Integral lift: `C p` divides `(X - 1) ^ (p - 1) - Φ_p`, i.e. the reduction is exact mod `p`. -/
theorem M1_aux (p : ℕ) [hp : Fact (Nat.Prime p)] [NeZero p] :
    (Polynomial.C (p : ℤ)) ∣ ((X - 1 : Polynomial ℤ) ^ (p - 1) - Polynomial.cyclotomic p ℤ) := by
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  intro i
  have hmap0 : Polynomial.map (Int.castRingHom (ZMod p))
      ((X - 1 : Polynomial ℤ) ^ (p - 1) - Polynomial.cyclotomic p ℤ) = 0 := by
    rw [Polynomial.map_sub, mod_p_core, sub_self]
  have hcoeff := congrArg (fun q : (ZMod p)[X] => q.coeff i) hmap0
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hcoeff
  have hz : ((↑(((X - 1 : Polynomial ℤ) ^ (p - 1) - Polynomial.cyclotomic p ℤ).coeff i)
      : ZMod p)) = 0 := hcoeff
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  simpa using hz

/-- `(X - 1) ^ (M * (p - 1))` lies in the ideal `(p ^ M, Φ_p)` for every `M ≥ 1`. -/
theorem core_ideal (p M : ℕ) [hp : Fact (Nat.Prime p)] [NeZero p] (hM : 1 ≤ M) :
    ((X - 1 : Polynomial ℤ) ^ (M * (p - 1))) ∈
      Ideal.span ({(p : Polynomial ℤ) ^ M, Polynomial.cyclotomic p ℤ} : Set (Polynomial ℤ)) := by
  obtain ⟨g, hg⟩ := M1_aux p
  rw [sub_eq_iff_eq_add] at hg
  rw [Polynomial.C_eq_natCast] at hg
  induction M with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [show (p : Polynomial ℤ) ^ (0 + 1) = (p : Polynomial ℤ) from pow_one _]
      rw [show ((0 + 1) * (p - 1)) = p - 1 from by ring, hg]
      exact Ideal.mem_span_pair.mpr ⟨g, 1, by simp; ring⟩
    | succ k =>
      have ihk := ih (by omega : 1 ≤ k + 1)
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp ihk
      have hexp : ((k + 1 + 1) * (p - 1)) = (k + 1) * (p - 1) + (p - 1) := by ring
      have hrew : (X - 1 : Polynomial ℤ) ^ ((k + 1) * (p - 1) + (p - 1)) =
          (X - 1 : Polynomial ℤ) ^ ((k + 1) * (p - 1)) *
            ((p : Polynomial ℤ) * g + Polynomial.cyclotomic p ℤ) := by
        rw [pow_add, hg]
      rw [hexp, hrew, ← hab]
      have hpow : (p : Polynomial ℤ) ^ (k + 1 + 1) = (p : Polynomial ℤ) ^ (k + 1) * (p : Polynomial ℤ) :=
        pow_succ _ _
      rw [hpow]
      exact Ideal.mem_span_pair.mpr
        ⟨a * g, a * (p : Polynomial ℤ) ^ (k + 1) + b * Polynomial.cyclotomic p ℤ
              + b * (p : Polynomial ℤ) * g, by ring⟩

end CondensedAnalytic.Proofs
