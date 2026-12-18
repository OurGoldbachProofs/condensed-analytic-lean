import Conjectures.Goldbach.GasPbanachSubaddGaseousInLp
import Conjectures.Goldbach.GasLpEscapesGaseous
import Conjectures.Goldbach.GasR1limMittagLeffler
import Conjectures.Goldbach.GasR1limPadicNonzero
import CondensedAnalytic.FullMasterGlue

/-!
# Unconditional Single-Theme Master Assemblies (Wave 3)

Two master assemblies in `Wave3Assembly` / `FullMasterGlue` are stated under pairs of input
hypotheses which are all already proved in the spine:

* `liquid_vs_gaseous_master_from_wave3b` — needs 6a `PBanachSubaddGaseousInLpInput` and
  6b `LpEscapesGaseousInput`;
  discharged by `GasPbanachSubaddGaseousInLp` and `GasLpEscapesGaseous`.
* `r1lim_dichotomy_master_from_wave3c` — needs 8a `R1LimMittagLefflerInput` and
  8b `R1LimPadicNonzeroInput`;
  discharged by `GasR1limMittagLeffler` and `GasR1limPadicNonzero`.

This file records the **secondary consequences**: both masters hold with their hypotheses
discharged.
-/

namespace CondensedAnalytic

open scoped Pointwise

/-- **Unconditional liquid-vs-gaseous strict boundary (Scholze `MO#467433`).**

For `0 < p < 1`: `(x+y)^p ≤ x^p + y^p` on nonnegative reals, geometrically decaying real
sequences have `p`-summable absolute values, and the specific sequence `(n+1)^{-2/p}` is
`p`-summable yet not geometrically decaying. -/
theorem liquid_vs_gaseous_unconditional
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ p ≤ x ^ p + y ^ p) ∧
    (∀ (l C : ℝ) (a : ℕ → ℝ), 0 < l → l < 1 → 0 ≤ C →
      (∀ n : ℕ, |a n| ≤ C * l ^ n) → Summable (fun n : ℕ => |a n| ^ p)) ∧
    (Summable (fun n : ℕ => |((n : ℝ) + 1) ^ (-(2 / p))| ^ p) ∧
      ∀ l : ℝ, 0 < l → l < 1 → ¬ ∃ C : ℝ, ∀ n : ℕ, |((n : ℝ) + 1) ^ (-(2 / p))| ≤ C * l ^ n) :=
  liquid_vs_gaseous_master_from_wave3b
    Conjectures.Goldbach.GasPbanachSubaddGaseousInLp
    Conjectures.Goldbach.GasLpEscapesGaseous
    p hp0 hp1

/-- **Unconditional derived `R¹lim` dichotomy (`Analytic.pdf` Lecture VIII Appendix).**

Mittag-Leffler surjectivity holds for every levelwise-surjective inverse system of abelian
groups, while the `p`-adic analogue fails for every prime `p ≥ 2`. -/
theorem r1lim_dichotomy_unconditional :
    (∀ (A : ℕ → Type) [∀ n, AddCommGroup (A n)] (f : ∀ n, A (n + 1) →+ A n),
      (∀ n, Function.Surjective (f n)) →
      Function.Surjective (fun (a : ∀ n, A n) (n : ℕ) => a n - f n (a (n + 1)))) ∧
    (∀ p : ℕ, 2 ≤ p → ¬ Function.Surjective
      (fun (a : ℕ → ℤ) (n : ℕ) => a n - (p : ℤ) * a (n + 1))) :=
  r1lim_dichotomy_master_from_wave3c
    Conjectures.Goldbach.GasR1limMittagLeffler
    Conjectures.Goldbach.GasR1limPadicNonzero

end CondensedAnalytic
