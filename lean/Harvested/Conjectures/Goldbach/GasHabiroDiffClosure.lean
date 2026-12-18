import Mathlib

open Polynomial

theorem Conjectures.Goldbach.GasHabiroDiffClosure :
    let Q (n : ℕ) : Polynomial ℤ := ∏ j ∈ Finset.Icc 1 n, (1 - Polynomial.X ^ j : Polynomial ℤ); (∀ a b : ℕ, Q a * Q b ∣ Q (a + b)) ∧ (∀ n : ℕ, Q n ∣ Polynomial.derivative (Q (2 * n))) := by
  intro Q
  have hQsucc : ∀ n : ℕ, Q (n + 1) = Q n * (1 - X ^ (n + 1)) := by
    intro n
    dsimp only [Q]
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
  have hQ0 : Q 0 = 1 := by
    dsimp only [Q]
    simp
  have hdiv : ∀ N : ℕ, ∀ a b : ℕ, a + b = N → Q a * Q b ∣ Q (a + b) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro a b hab
      rcases a with _ | a
      · simp [hQ0]
      rcases b with _ | b
      · simp [hQ0]
      · have e1 : (a + 1) + b = a + (b + 1) := by omega
        obtain ⟨R1, hR1⟩ := ih ((a + 1) + b) (by omega) (a + 1) b rfl
        obtain ⟨R2, hR2⟩ := ih (a + (b + 1)) (by omega) a (b + 1) rfl
        have hR1' : Q (a + (b + 1)) = (Q (a + 1) * Q b) * R1 := by
          rw [← e1]; exact hR1
        have hstep : Q ((a + 1) + (b + 1)) = Q (a + (b + 1)) * (1 - X ^ ((a + 1) + (b + 1))) := by
          have e : (a + 1) + (b + 1) = (a + (b + 1)) + 1 := by omega
          rw [e, hQsucc]
        have hX : (1 - X ^ ((a + 1) + (b + 1)) : Polynomial ℤ) = (1 - X ^ (b + 1)) + X ^ (b + 1) * (1 - X ^ (a + 1)) := by
          have ep : (X : Polynomial ℤ) ^ ((a + 1) + (b + 1)) = (X : Polynomial ℤ) ^ (b + 1) * (X : Polynomial ℤ) ^ (a + 1) := by
            rw [show (a + 1) + (b + 1) = (b + 1) + (a + 1) from by omega, pow_add]
          rw [ep]; ring
        refine ⟨R1 + X ^ (b + 1) * R2, ?_⟩
        calc Q ((a + 1) + (b + 1))
            = Q (a + (b + 1)) * ((1 - X ^ (b + 1)) + X ^ (b + 1) * (1 - X ^ (a + 1))) := by rw [hstep, hX]
          _ = Q (a + (b + 1)) * (1 - X ^ (b + 1)) + X ^ (b + 1) * (Q (a + (b + 1)) * (1 - X ^ (a + 1))) := by ring
          _ = (Q (a + 1) * Q b * R1) * (1 - X ^ (b + 1)) + X ^ (b + 1) * (Q a * Q (b + 1) * R2 * (1 - X ^ (a + 1))) := by
                nth_rewrite 1 [hR1']; rw [hR2]
          _ = Q (a + 1) * (Q b * (1 - X ^ (b + 1))) * R1 + X ^ (b + 1) * (Q a * (1 - X ^ (a + 1)) * Q (b + 1) * R2) := by ring
          _ = Q (a + 1) * Q (b + 1) * R1 + X ^ (b + 1) * (Q (a + 1) * Q (b + 1) * R2) := by rw [← hQsucc b, ← hQsucc a]
          _ = Q (a + 1) * Q (b + 1) * (R1 + X ^ (b + 1) * R2) := by ring
  have h1 : ∀ a b : ℕ, Q a * Q b ∣ Q (a + b) := fun a b => hdiv (a + b) a b rfl
  refine ⟨h1, ?_⟩
  intro n
  have h := h1 n n
  have e : n + n = 2 * n := by omega
  rw [e] at h
  obtain ⟨R, hR⟩ := h
  refine ⟨2 * (Q n).derivative * R + Q n * R.derivative, ?_⟩
  rw [hR]
  simp only [Polynomial.derivative_mul]
  ring
