import Mathlib

theorem Conjectures.Goldbach.GasModularTempered : ((∀ k : ℕ, ∃ N d : ℕ, ∀ n : ℕ, |PowerSeries.coeff n (PowerSeries.mk (fun m : ℕ => (ArithmeticFunction.sigma k m : ℤ)))| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ d) ∧ (∃ N d : ℕ, ∀ n : ℕ, |PowerSeries.coeff n ((PowerSeries.mk (fun m : ℕ => if m.Prime then (1 : ℤ) else 0)) ^ 2)| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ d)) := by
  constructor
  · intro k
    refine ⟨1, k + 1, fun n => ?_⟩
    rw [PowerSeries.coeff_mk]
    have hnat : ArithmeticFunction.sigma k n ≤ n ^ (k + 1) := by
      rw [ArithmeticFunction.sigma_apply]
      calc ∑ d ∈ n.divisors, d ^ k
          ≤ ∑ _d ∈ n.divisors, n ^ k := by
            apply Finset.sum_le_sum
            intro d hd
            exact Nat.pow_le_pow_left (Nat.divisor_le hd) k
        _ = n.divisors.card • n ^ k := Finset.sum_const _
        _ = n.divisors.card * n ^ k := by
            rw [nsmul_eq_mul]
            push_cast
            ring
        _ ≤ n * n ^ k := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)
        _ = n ^ (k + 1) := by rw [pow_succ', Nat.mul_comm]
    have hz : (ArithmeticFunction.sigma k n : ℤ) ≤ ((n : ℤ) + 1) ^ (k + 1) := by
      have h1 : (ArithmeticFunction.sigma k n : ℤ) ≤ (n : ℤ) ^ (k + 1) := by exact_mod_cast hnat
      have h2 : (n : ℤ) ^ (k + 1) ≤ ((n : ℤ) + 1) ^ (k + 1) :=
        pow_le_pow_left₀ (by positivity) (by omega) (k + 1)
      linarith
    have hnn : (0 : ℤ) ≤ (ArithmeticFunction.sigma k n : ℤ) := by positivity
    rw [abs_of_nonneg hnn]
    simpa using hz
  · refine ⟨1, 1, fun n => ?_⟩
    rw [pow_one, pow_two, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
    have hnonneg : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (0 : ℤ) ≤ (if p.1.Prime then (1 : ℤ) else 0) * (if p.2.Prime then (1 : ℤ) else 0) := by
      intro p hp
      split_ifs <;> norm_num
    have hle1 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (if p.1.Prime then (1 : ℤ) else 0) * (if p.2.Prime then (1 : ℤ) else 0) ≤ 1 := by
      intro p hp
      split_ifs <;> norm_num
    have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (if p.1.Prime then (1 : ℤ) else 0) * (if p.2.Prime then (1 : ℤ) else 0) ≤ ((n : ℤ) + 1) := by
      calc ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
            (if p.1.Prime then (1 : ℤ) else 0) * (if p.2.Prime then (1 : ℤ) else 0)
          ≤ ∑ _p ∈ Finset.HasAntidiagonal.antidiagonal n, (1 : ℤ) := Finset.sum_le_sum hle1
        _ = ((Finset.HasAntidiagonal.antidiagonal n).card : ℤ) * 1 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((n : ℤ) + 1) := by
            rw [Finset.Nat.card_antidiagonal]
            push_cast
            ring
    have hsum0 : (0 : ℤ) ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (if p.1.Prime then (1 : ℤ) else 0) * (if p.2.Prime then (1 : ℤ) else 0) :=
      Finset.sum_nonneg hnonneg
    rw [abs_of_nonneg hsum0]
    simpa using hsum

