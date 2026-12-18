import Mathlib

theorem Conjectures.Goldbach.GasNuclearTraceCyclic : (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (φ : ℕ → (E →L[ℝ] ℝ)) (y : ℕ → E) (g : E →L[ℝ] E), Summable (fun n : ℕ => ‖φ n‖ * ‖y n‖) → Summable (fun n : ℕ => ‖φ n‖ * ‖g (y n)‖) ∧ Summable (fun n : ℕ => ‖(φ n).comp g‖ * ‖y n‖) ∧ (∑' n : ℕ, φ n (g (y n))) = ∑' n : ℕ, ((φ n).comp g) (y n) ∧ ∀ (f : E →L[ℝ] E), (∀ x : E, f x = ∑' n : ℕ, φ n x • y n) → (∀ x : E, (g.comp f) x = ∑' n : ℕ, φ n x • g (y n)) ∧ (∀ x : E, (f.comp g) x = ∑' n : ℕ, ((φ n).comp g) x • y n)) := by
  intro E _ _ _ φ y g h
  have hg := h.mul_left ‖g‖
  refine ⟨?_, ?_, rfl, ?_⟩
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hg
    calc
      _ ≤ ‖φ n‖ * (‖g‖ * ‖y n‖) := mul_le_mul_of_nonneg_left (g.le_opNorm _) (norm_nonneg _)
      _ = _ := mul_left_comm _ _ _
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hg
    calc
      _ ≤ (‖φ n‖ * ‖g‖) * ‖y n‖ := mul_le_mul_of_nonneg_right ((φ n).opNorm_comp_le g) (norm_nonneg _)
      _ = _ := by ring
  · intro f hf
    refine ⟨?_, fun x => hf (g x)⟩
    intro x
    have hs : Summable (fun n => φ n x • y n) := by
      refine Summable.of_norm_bounded (h.mul_left ‖x‖) (fun n => ?_)
      rw [norm_smul]
      calc
        _ ≤ (‖φ n‖ * ‖x‖) * ‖y n‖ := mul_le_mul_of_nonneg_right ((φ n).le_opNorm x) (norm_nonneg _)
        _ = _ := by ring
    rw [ContinuousLinearMap.comp_apply, hf, g.map_tsum hs]
    simp only [map_smul]
