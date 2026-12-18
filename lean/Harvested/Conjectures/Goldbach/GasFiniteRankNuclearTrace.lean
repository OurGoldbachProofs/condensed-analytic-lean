import Mathlib

open LinearMap

theorem Conjectures.Goldbach.GasFiniteRankNuclearTrace :
    ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
      (n : ℕ) (φ : Fin n → (E →ₗ[ℝ] ℝ)) (y : Fin n → E) (f : Module.End ℝ E),
      (∀ x : E, f x = ∑ i : Fin n, φ i x • y i) →
      LinearMap.trace ℝ E f = ∑ i : Fin n, φ i (y i) := by
  intro E _ _ _ n φ y f h
  have hf : f = ∑ i : Fin n, (φ i).smulRight (y i) := by
    ext x
    rw [h x]
    simp [LinearMap.sum_apply, LinearMap.smulRight_apply]
  rw [hf]
  simp [map_sum]
