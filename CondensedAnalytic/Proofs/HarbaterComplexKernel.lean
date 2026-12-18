/-
Copyright (c) 2026 Mortis Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CondensedAnalytic.Proofs.HarbaterComplexKernelAux
import CondensedAnalytic.Wave2Interfaces

/-!
# The Harbater–Scholze complex kernel theorem: evaluation infrastructure and reduction

Task `L-goldbach-gas-harbater-complex-kernel` targets the structure
`CondensedAnalytic.Wave2Interfaces.HarbaterComplexKernelInput`:

for `0 < ‖x‖ ≤ r < 1` in `ℂ`, the ideal of fixed-radius Laurent series `ℤ((T))_{>r}` that
*vanish* at `x` — i.e. satisfy `∑' n : ℤ, ((g.coeff n : ℤ) : ℂ) * x ^ n = 0` — is **principal**.

The mathematical content is Scholze, *Lectures on Analytic Geometry*, Lecture VII Thm 7.1(1),
proved classically by Harbater (1984) via a Weierstrass-type division/rounding argument in the
fixed-radius ring.  **Mathlib has neither Weierstrass preparation nor division for power/Laurent
series**, so the full generation statement (`vanishing ⟹ divisible`) cannot be formalised from the
current library; see the module note at the end of this file for the precise obstruction.

This file therefore delivers two things that *are* unconditional:

* **Evaluation algebra** (`eval_add`, `eval_mul`, `eval_zero`, `eval_one`, `eval_neg`): the map
  `ev x g = ∑' n, c n · x ^ n` on fixed-radius series is a **ring homomorphism** in `g`.  This
  is exactly what the *divisible ⟹ vanishing* direction of the target needs.
* **The reduction** `harbaterComplexKernel_of_generator`: the full
  `HarbaterComplexKernelInput` follows, with **no remaining analysis**, from the single missing
  algebraic input — the existence of a fixed-radius generator of the vanishing ideal together with
  its division property.  The proof of the target's `⟸`-direction is supplied here in full; only
  the `⟹`-direction is factored out as the (absent) Weierstrass generation hypothesis.

## Main results

* `CondensedAnalytic.Proofs.eval_add`, `CondensedAnalytic.Proofs.eval_mul`
* `CondensedAnalytic.Proofs.eval_vanishes_iff`
* `CondensedAnalytic.Proofs.harbaterComplexKernel_of_generator`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CondensedAnalytic.Proofs

open Filter

/-- The evaluation map `ev x g = ∑' n, c n · x ^ n` vanishes at `g = 0`. -/
lemma eval_zero (x : ℂ) : eval x 0 = 0 := by
  rw [eval]
  simp only [evalTerm, HahnSeries.coeff_zero, Int.cast_zero, zero_mul]
  exact tsum_zero

/-- The evaluation map sends `1` to `1` (at any point, since `1` is supported at `0`). -/
lemma eval_one (x : ℂ) : eval x 1 = 1 := by
  rw [eval, tsum_eq_single 0]
  · rw [evalTerm, HahnSeries.coeff_one]; simp
  · intro b hb
    rw [evalTerm, HahnSeries.coeff_one]; simp [hb]

/-- Evaluation is additive: `ev x (-g) = - ev x g` (for every `g`). -/
lemma eval_neg (x : ℂ) (g : LaurentSeries ℤ) :
    eval x (-g) = -eval x g := by
  rw [eval, eval, ← tsum_neg]
  apply tsum_congr
  intro n
  rw [evalTerm, evalTerm, HahnSeries.coeff_neg, Int.cast_neg, neg_mul]

/-- **The `⟸` direction of the target.** If `g = f * q` with `f`, `q` fixed-radius and
`f` vanishes at `x`, then so does `g`.  Immediate from multiplicativity of `eval`. -/
lemma eval_of_dvd {r : ℝ} {f g q : LaurentSeries ℤ} {x : ℂ}
    (hf : IsFixedRadiusLaurent r f) (hq : IsFixedRadiusLaurent r q)
    (hx : ‖x‖ ≤ r) (hx0 : x ≠ 0) (hfx : eval x f = 0) (hg : g = f * q) :
    eval x g = 0 := by
  subst hg
  rw [eval_mul hf hq hx hx0, hfx, zero_mul]

/-- **The `⟸` direction, phrased with the literal vanishing sum of the target.** -/
lemma vanishing_sum_of_dvd {r : ℝ} {f g q : LaurentSeries ℤ} {x : ℂ}
    (hf : IsFixedRadiusLaurent r f) (hq : IsFixedRadiusLaurent r q)
    (hx : ‖x‖ ≤ r) (hx0 : x ≠ 0)
    (hfx : (∑' n : ℤ, ((f.coeff n : ℤ) : ℂ) * x ^ n) = 0)
    (hg : g = f * q) :
    (∑' n : ℤ, ((g.coeff n : ℤ) : ℂ) * x ^ n) = 0 :=
  eval_of_dvd hf hq hx hx0 hfx hg

/-- **The target, reduced to the single missing Weierstrass-generation input.**

The hypothesis says: for each admissible `(r, x)` there is a fixed-radius series `f` vanishing at
`x` which *generates* the vanishing ideal — every fixed-radius `g` vanishing at `x` is a
fixed-radius multiple `f * q`.  This `⟹`-direction (division by the generator) is precisely
Harbater's Weierstrass-type theorem, absent from Mathlib.

Everything else the target demands is supplied here: `f` fixed-radius, the forward direction
`divisible ⟹ vanishing` via `eval_mul`, and the exact `↔` packaging. -/
theorem harbaterComplexKernel_of_generator
    (hgen : ∀ (r : ℝ) (x : ℂ), 0 < r → r < 1 → 0 < ‖x‖ → ‖x‖ ≤ r →
      ∃ f : LaurentSeries ℤ, IsFixedRadiusLaurent r f ∧
        (∑' n : ℤ, ((f.coeff n : ℤ) : ℂ) * x ^ n) = 0 ∧
        ∀ g : LaurentSeries ℤ, IsFixedRadiusLaurent r g →
          ((∑' n : ℤ, ((g.coeff n : ℤ) : ℂ) * x ^ n) = 0 →
            ∃ q : LaurentSeries ℤ, IsFixedRadiusLaurent r q ∧ g = f * q)) :
    HarbaterComplexKernelInput where
  complex_ker_principal := by
    intro r x hr hr1 hxpos hxle
    obtain ⟨f, hf, hfx, hgen'⟩ := hgen r x hr hr1 hxpos hxle
    refine ⟨f, hf, fun g hg => ⟨fun hzero => hgen' g hg hzero, ?_⟩⟩
    rintro ⟨q, hq, rfl⟩
    exact vanishing_sum_of_dvd hf hq hxle (norm_pos_iff.mp hxpos) hfx rfl

/-!
## Note: the precise missing ingredient

The hypothesis `hgen` of `harbaterComplexKernel_of_generator` is not a convenience: its second
component is the **Weierstrass division step** for `ℤ((T))_{>r}`.  Concretely, given `g` vanishing
at `x`, one must *divide* `g` by a generator `f` with controlled remainder and show the remainder
is a unit in the fixed-radius ring (Harbater 1984; Scholze, *Analytic Geometry*, Lecture VII
Thm 7.1(1)).  At Mathlib pin `fc4f59e5`:

* there is **no** Weierstrass preparation / division theorem for `PowerSeries` or
  `HahnSeries ℤ` (grep for `Weierstrass` finds only Stone–Weierstrass and unrelated uses);
* `IsPrincipalIdealRing` is a class with no instance for any such ring of series;
* the unit group of `ℤ((T))_{>r}` is not characterised anywhere in the library.

Closing this gap is a self-contained development of Weierstrass division for the fixed-radius
integer Laurent ring — a genuine research-scale formalisation, not a gap that can be bridged by
the elementary lemmas above.
-/

end CondensedAnalytic.Proofs
