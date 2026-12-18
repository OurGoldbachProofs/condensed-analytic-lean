import Mathlib
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PadicLogarithmsLog

theorem Conjectures.Goldbach.GasPadicExpRadiusWall : (∀ (p : ℕ) [Fact p.Prime] (x : ℚ_[p]), Summable (fun n : ℕ => x ^ n / (Nat.factorial n : ℚ_[p])) ↔ ‖x‖ < (p : ℝ) ^ (-((1 : ℝ) / ((p : ℝ) - 1)))) := by
  intro p hp x
  rw [show (p : ℝ) ^ (-((1 : ℝ) / ((p : ℝ) - 1))) = PadicComplex.expRadius p by
    simp only [PadicComplex.expRadius, neg_div]]
  exact ⟨fun h => PadicComplex.LogTheory.norm_lt_of_exp_summable (p := p) h,
    fun h => (PadicComplex.LogTheory.hasSum_exp h).summable⟩
