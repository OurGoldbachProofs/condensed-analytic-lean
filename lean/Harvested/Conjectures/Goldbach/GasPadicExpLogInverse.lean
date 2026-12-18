import Mathlib
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PadicLogarithmsLog

theorem Conjectures.Goldbach.GasPadicExpLogInverse : (∀ (p : ℕ) [Fact p.Prime] (x : ℚ_[p]), ‖x‖ < (p : ℝ) ^ (-((1 : ℝ) / ((p : ℝ) - 1))) → let expP (z : ℚ_[p]) : ℚ_[p] := ∑' n : ℕ, z ^ n / (Nat.factorial n : ℚ_[p]); let logP (z : ℚ_[p]) : ℚ_[p] := ∑' n : ℕ, (-1 : ℚ_[p]) ^ n * z ^ (n + 1) / ((n + 1 : ℕ) : ℚ_[p]); expP (logP x) = 1 + x ∧ logP (expP x - 1) = x) := by
  intro p hp x hx
  dsimp only
  have h : ‖x‖ < PadicComplex.expRadius p := by
    simpa only [PadicComplex.expRadius, neg_div] using hx
  have h1 : ‖1 + x - 1‖ < PadicComplex.expRadius p := by
    rwa [add_sub_cancel_left]
  have hl := (PadicComplex.LogTheory.norm_log (Padic.isLog p) h1).trans_lt h1
  have he := (PadicComplex.LogTheory.norm_exp_sub_one h).trans_lt h
  have log_eq (y : ℚ_[p]) (hy : ‖y‖ < PadicComplex.expRadius p) :
      (∑' n : ℕ, (-1 : ℚ_[p]) ^ n * y ^ (n + 1) / ((n + 1 : ℕ) : ℚ_[p])) =
        Padic.log (1 + y) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (Padic.hasSum_log (hy.trans (PadicComplex.expRadius_lt_one p))).tsum_eq
  constructor
  · rw [log_eq x h, (PadicComplex.LogTheory.hasSum_exp hl).tsum_eq]
    exact PadicComplex.LogTheory.exp_log (Padic.isLog p) h1
  · rw [(PadicComplex.LogTheory.hasSum_exp h).tsum_eq, log_eq _ he, add_sub_cancel]
    exact PadicComplex.LogTheory.log_exp (Padic.isLog p) h
