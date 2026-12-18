import CondensedAnalytic.TemperedSeries
import CondensedAnalytic.FixedRadiusRing
import CondensedAnalytic.HabiroRing
import CondensedAnalytic.LightGaseousBridge
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Typed Community Leaf Interfaces (`CondensedAnalytic.Interfaces`)

Each structure below corresponds 1-to-1 with a self-contained pure-Mathlib Wave-1
community task published via `goldbach-publish-tasks`. Discharging all fields wires directly into
`CondensedAnalytic.Assembly` with zero `sorry`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CondensedAnalytic

/-- Wave-1 Task 1: Cauchy-product closure of `ℤ[[q]]_temp`. -/
structure TemperedMulInput : Prop where
  mul_closed : ∀ f g : PowerSeries ℤ, IsTempered f → IsTempered g → IsTempered (f * g)

/-- Wave-1 Task 2: Every `1 - q^d` (`d ≥ 1`) is a unit in `ℤ[[q]]_temp`. -/
structure CyclotomicUnitsInput : Prop where
  one_sub_X_pow_unit : ∀ d : ℕ, 1 ≤ d →
    ∃ g : PowerSeries ℤ, IsTempered g ∧ (1 - PowerSeries.X ^ d) * g = 1

/-- Wave-1 Task 3: Archimedean evaluation `ℤ[[q]]_temp → ℝ` at `q = 1/m` (`m ≥ 2`) is surjective
with exact principal kernel `(1 - m q)`. -/
structure ArchimedeanKernelInput : Prop where
  eval_summable : ∀ (m : ℕ), 2 ≤ m → ∀ f : PowerSeries ℤ, IsTempered f →
    Summable (fun n : ℕ => ((PowerSeries.coeff n f : ℤ) : ℝ) * ((m : ℝ) ^ n)⁻¹)
  eval_surj : ∀ (m : ℕ), 2 ≤ m → ∀ x : ℝ,
    ∃ f : PowerSeries ℤ, IsTempered f ∧
      (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * ((m : ℝ) ^ n)⁻¹) = x
  eval_ker : ∀ (m : ℕ), 2 ≤ m → ∀ f : PowerSeries ℤ, IsTempered f →
    ((∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * ((m : ℝ) ^ n)⁻¹) = 0 ↔
      ∃ g : PowerSeries ℤ, IsTempered g ∧ f = (1 - (m : PowerSeries ℤ) * PowerSeries.X) * g)

/-- Wave-1 Task 4: `p`-adic evaluation `ℤ[[q]]_temp → ℤ_p` at `q = p` is surjective with exact
principal kernel `(q - p)`. -/
structure PadicKernelInput : Prop where
  eval_summable : ∀ (p : ℕ) [Fact p.Prime], ∀ f : PowerSeries ℤ, IsTempered f →
    Summable (fun n : ℕ => ((PowerSeries.coeff n f : ℤ) : ℤ_[p]) * (p : ℤ_[p]) ^ n)
  eval_surj : ∀ (p : ℕ) [Fact p.Prime], ∀ x : ℤ_[p],
    ∃ f : PowerSeries ℤ, IsTempered f ∧
      (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℤ_[p]) * (p : ℤ_[p]) ^ n) = x
  eval_ker : ∀ (p : ℕ) [Fact p.Prime], ∀ f : PowerSeries ℤ, IsTempered f →
    ((∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℤ_[p]) * (p : ℤ_[p]) ^ n) = 0 ↔
      ∃ g : PowerSeries ℤ, IsTempered g ∧ f = (PowerSeries.X - (p : PowerSeries ℤ)) * g)

/-- Wave-1 Task 5: Characteristic-`p` fiber `ℤ[[q]]_temp / (p) ≃+* (ZMod p)[[q]]`. -/
structure ModPFiberInput : Prop where
  surj : ∀ (p : ℕ) [Fact p.Prime], ∀ h : PowerSeries (ZMod p),
    ∃ f : PowerSeries ℤ, IsTempered f ∧
      ∀ n : ℕ, ((PowerSeries.coeff n f : ℤ) : ZMod p) = PowerSeries.coeff n h
  ker : ∀ (p : ℕ) [Fact p.Prime], ∀ f : PowerSeries ℤ, IsTempered f →
    ((∀ n : ℕ, ((PowerSeries.coeff n f : ℤ) : ZMod p) = 0) ↔
      ∃ g : PowerSeries ℤ, IsTempered g ∧ f = (p : PowerSeries ℤ) * g)

/-- Wave-1 Task 6: Pairwise comaximality of all finite-prime and real closed points in `ℤ[[q]]_temp`. -/
structure CrossPlaceComaximalInput : Prop where
  primes_comaximal : ∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime → p₁ ≠ p₂ →
    ∃ u v : PowerSeries ℤ, IsTempered u ∧ IsTempered v ∧
      u * (PowerSeries.X - (p₁ : PowerSeries ℤ)) + v * (PowerSeries.X - (p₂ : PowerSeries ℤ)) = 1
  prime_real_comaximal : ∀ p m : ℕ, p.Prime → 2 ≤ m →
    ∃ u v : PowerSeries ℤ, IsTempered u ∧ IsTempered v ∧
      u * (PowerSeries.X - (p : PowerSeries ℤ)) + v * (1 - (m : PowerSeries ℤ) * PowerSeries.X) = 1

/-- Wave-1 Task 7: Divisor series `∑ σ_k(n) q^n` and prime/Goldbach series live in `ℤ[[q]]_temp`. -/
structure ModularTemperedInput : Prop where
  sigma_tempered : ∀ k : ℕ,
    IsTempered (PowerSeries.mk (fun n : ℕ => (ArithmeticFunction.sigma k n : ℤ)))
  prime_and_goldbach_tempered :
    IsTempered (PowerSeries.mk (fun n : ℕ => if n.Prime then (1 : ℤ) else 0)) ∧
    IsTempered ((PowerSeries.mk (fun n : ℕ => if n.Prime then (1 : ℤ) else 0)) ^ 2)

/-- Wave-1 Task 8: Berkovich star-tree seminorms on `ℤ` (`|·|_p^t` and `|·|_∞^t`). -/
structure BerkovichNormsInput : Prop where
  arch_ray : ∀ t : ℝ, 0 < t → t ≤ 1 →
    (∀ a b : ℤ, (|(a * b : ℤ)| : ℝ) ^ t = (|a| : ℝ) ^ t * (|b| : ℝ) ^ t) ∧
    (∀ a b : ℤ, (|(a + b : ℤ)| : ℝ) ^ t ≤ (|a| : ℝ) ^ t + (|b| : ℝ) ^ t)
  padic_ray : ∀ (p : ℕ) [Fact p.Prime] (t : ℝ), 0 < t →
    (∀ a b : ℤ, (‖((a * b : ℤ) : ℚ_[p])‖ : ℝ) ^ t =
      (‖(a : ℚ_[p])‖ : ℝ) ^ t * (‖(b : ℚ_[p])‖ : ℝ) ^ t) ∧
    (∀ a b : ℤ, (‖((a + b : ℤ) : ℚ_[p])‖ : ℝ) ^ t ≤
      max ((‖(a : ℚ_[p])‖ : ℝ) ^ t) ((‖(b : ℚ_[p])‖ : ℝ) ^ t))

/-- Wave-1 Task 9: Fixed-radius ring closure (`ℤ((T))_{>r}`) + Scholze Lecture VII unit tail bound. -/
structure FixedRadiusFoundationInput : Prop where
  add_closed : ∀ r : ℝ, 0 < r → r < 1 → ∀ f g : LaurentSeries ℤ,
    IsFixedRadiusLaurent r f → IsFixedRadiusLaurent r g → IsFixedRadiusLaurent r (f + g)
  mul_closed : ∀ r : ℝ, 0 < r → r < 1 → ∀ f g : LaurentSeries ℤ,
    IsFixedRadiusLaurent r f → IsFixedRadiusLaurent r g → IsFixedRadiusLaurent r (f * g)
  scholze_unit_tail : ∀ (r : ℝ) (n : ℕ) (c : ℕ → ℝ),
    0 < r → r < 1 → r ^ n < 2 * (1 - r) → (∀ i : ℕ, |c i| ≤ (1 : ℝ) / 2) →
      (∑' k : ℕ, |c (n + k)| * r ^ (n + k)) < 1

/-- Wave-1 Task 10: Classical Habiro ring cyclotomic-power divisibility & root-of-unity vanishing. -/
structure HabiroEvalInput : Prop where
  cyclotomic_pow_dvd : ∀ m r n : ℕ, 1 ≤ m → r * m ≤ n →
    (Polynomial.cyclotomic m ℤ) ^ r ∣ qPochhammer n
  qPochhammer_eval_zero : ∀ m n : ℕ, 1 ≤ m → m ≤ n →
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
    Polynomial.aeval ζ (qPochhammer n) = 0

/-- Wave-1 Task 11 (Light-Condensed Bridge): Clausen Theorem 2.6 closure of `IsEndoLocal φ` under
kernels and cokernels in `LightCondMod R` when `P` is internally projective. -/
structure LightGaseousClosureInput : Prop where
  closed_under_isomorphisms : ∀ (R : Type) [CommRing R] {P M N : LightCondMod R}
    (φ : P ⟶ P), IsEndoLocal φ M → (M ≅ N) → IsEndoLocal φ N
  closed_under_kernel_cokernel : ∀ (R : Type) [CommRing R] {P M N : LightCondMod R}
    [CategoryTheory.InternallyProjective P] (φ : P ⟶ P) (f : M ⟶ N),
      IsEndoLocal φ M → IsEndoLocal φ N →
        IsEndoLocal φ (CategoryTheory.Limits.kernel f) ∧
        IsEndoLocal φ (CategoryTheory.Limits.cokernel f)

end CondensedAnalytic
