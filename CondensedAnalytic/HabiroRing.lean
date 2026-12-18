import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Classical Habiro Ring (`ℋ = lim_n ℤ[q] / ((q; q)_n)`)

Defines the `q`-Pochhammer ideals `((q; q)_n)` and compatible inverse-limit elements of the
classical Habiro ring over `ℤ`, gluing formal Taylor expansions simultaneously at all roots of unity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CondensedAnalytic

open scoped BigOperators

/-- The finite `q`-Pochhammer product `(q; q)_n = ∏_{k=1}^n (1 - q^k)` in `ℤ[q]`. -/
noncomputable def qPochhammer (n : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.Icc 1 n, (1 - Polynomial.X ^ k)

/-- The `n`-th Habiro quotient ideal `((q; q)_n)` in `ℤ[q]`. -/
noncomputable def habiroIdeal (n : ℕ) : Ideal (Polynomial ℤ) :=
  Ideal.span {qPochhammer n}

theorem qPochhammer_zero : qPochhammer 0 = 1 := by
  simp [qPochhammer]

theorem qPochhammer_succ (n : ℕ) :
    qPochhammer (n + 1) = qPochhammer n * (1 - Polynomial.X ^ (n + 1)) := by
  unfold qPochhammer
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
  rw [Finset.prod_insert (by simp)]
  ring

theorem qPochhammer_dvd_succ (n : ℕ) : qPochhammer n ∣ qPochhammer (n + 1) :=
  ⟨1 - Polynomial.X ^ (n + 1), qPochhammer_succ n⟩

theorem qPochhammer_dvd_of_le {m n : ℕ} (h : m ≤ n) : qPochhammer m ∣ qPochhammer n := by
  induction h with
  | refl => exact dvd_rfl
  | @step k _ ih => exact dvd_trans ih (qPochhammer_dvd_succ k)

theorem habiroIdeal_antitone {m n : ℕ} (h : m ≤ n) : habiroIdeal n ≤ habiroIdeal m := by
  unfold habiroIdeal
  rw [Ideal.span_singleton_le_span_singleton]
  exact qPochhammer_dvd_of_le h

/-- Canonical transition homomorphism `ℤ[q]/((q;q)_n) →+* ℤ[q]/((q;q)_m)` for `m ≤ n`. -/
noncomputable def habiroTransition {m n : ℕ} (h : m ≤ n) :
    (Polynomial ℤ ⧸ habiroIdeal n) →+* (Polynomial ℤ ⧸ habiroIdeal m) :=
  Ideal.Quotient.factor (habiroIdeal_antitone h)

/-- An element of the classical Habiro ring `ℋ = lim_n ℤ[q] / ((q; q)_n)`. -/
structure HabiroElement where
  proj : ∀ n : ℕ, Polynomial ℤ ⧸ habiroIdeal n
  compat : ∀ {m n : ℕ} (h : m ≤ n), habiroTransition h (proj n) = proj m

/-- Every integer polynomial embeds canonically into the classical Habiro ring `ℋ`. -/
noncomputable def HabiroElement.ofPoly (p : Polynomial ℤ) : HabiroElement where
  proj n := Ideal.Quotient.mk (habiroIdeal n) p
  compat _ := rfl

end CondensedAnalytic
