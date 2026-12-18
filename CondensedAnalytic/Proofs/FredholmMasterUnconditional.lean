import CondensedAnalytic.Proofs.FredholmCoker
import Conjectures.Goldbach.GasNuclearIsCompact

/-!
# Unconditional Fredholm–Nuclear Master Theorem

`Wave3Assembly.fredholm_nuclear_master_from_wave3b` states the Fredholm–nuclear package under three
*input hypotheses*: `NuclearIsCompactInput` (4a), `CompactFredholmKerRangeInput` (4b) and
`CompactFredholmCokerInput` (4c).

Each of those is now itself a proved theorem:

* 4a is `Conjectures.Goldbach.GasNuclearIsCompact` (already in the spine);
* 4b and 4c are `CondensedAnalytic.Proofs.compactFredholmKerRange_proved` and
  `CondensedAnalytic.Proofs.compactFredholmCokerInput_proved` (Riesz-lemma argument, in
  `Proofs/FredholmKerRange.lean` and `Proofs/FredholmCoker.lean`).

This file therefore records the **secondary consequence**: the master theorem holds with those three
hypotheses discharged.
-/

namespace CondensedAnalytic.Proofs

/-- **Unconditional Fredholm–nuclear master theorem.**

For every real Banach space `E` and every operator `f : E →L[ℝ] E` admitting a nuclear expansion
`f x = ∑' n, φ n x • y n` with `Summable (fun n => ‖φ n‖ * ‖y n‖)`, the operator `1 - f` has
finite-dimensional kernel, closed range, and finite-dimensional cokernel.

All three previously-hypothetical inputs are discharged by `GasNuclearIsCompact`,
`compactFredholmKerRange_proved` and `compactFredholmCokerInput_proved`, so the statement carries no
assumptions beyond the nuclear expansion. -/
theorem fredholm_nuclear_master_unconditional
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E →L[ℝ] E) (φ : ℕ → (E →L[ℝ] ℝ)) (y : ℕ → E)
    (hsum : Summable (fun n : ℕ => ‖φ n‖ * ‖y n‖))
    (hf : ∀ x : E, f x = ∑' n : ℕ, φ n x • y n) :
    FiniteDimensional ℝ (LinearMap.ker (ContinuousLinearMap.id ℝ E - f).toLinearMap) ∧
    IsClosed (Set.range (ContinuousLinearMap.id ℝ E - f)) ∧
    FiniteDimensional ℝ (E ⧸ LinearMap.range (ContinuousLinearMap.id ℝ E - f).toLinearMap) :=
  fredholm_nuclear_master_from_wave3b
    Conjectures.Goldbach.GasNuclearIsCompact
    compactFredholmKerRange_proved
    compactFredholmCokerInput_proved
    E f φ y hsum hf

end CondensedAnalytic.Proofs
