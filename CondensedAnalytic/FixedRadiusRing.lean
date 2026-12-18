import Mathlib.RingTheory.LaurentSeries
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fixed-Radius Global Arithmetic Laurent Ring (`ℤ((T))_{>r}`)

Defines Harbater's / Scholze's fixed-radius ring `ℤ((T))_{>r}` (`0 < r < 1`) from Lecture VII of
Scholze's *Lectures on Analytic Geometry* (`Theorem 7.1`: `ℤ((T))_{>r}` is a principal ideal domain).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CondensedAnalytic

/-- Membership predicate for `ℤ((T))_{>r}`: integer Laurent series whose positive tail satisfies
`|a_n| (r')^n → 0` for some radius `r' > r`. -/
def IsFixedRadiusLaurent (r : ℝ) (f : LaurentSeries ℤ) : Prop :=
  ∃ r' : ℝ, r < r' ∧
    Filter.Tendsto (fun n : ℕ => |(f.coeff (n : ℤ) : ℝ)| * r' ^ n) Filter.atTop (nhds 0)

theorem isFixedRadiusLaurent_zero (r : ℝ) :
    IsFixedRadiusLaurent r (0 : LaurentSeries ℤ) := by
  refine ⟨r + 1, by linarith, ?_⟩
  simp

theorem isFixedRadiusLaurent_neg {r : ℝ} {f : LaurentSeries ℤ} (hf : IsFixedRadiusLaurent r f) :
    IsFixedRadiusLaurent r (-f) := by
  rcases hf with ⟨r', hr', ht⟩
  refine ⟨r', hr', ?_⟩
  simpa [HahnSeries.coeff_neg, abs_neg] using ht

end CondensedAnalytic
