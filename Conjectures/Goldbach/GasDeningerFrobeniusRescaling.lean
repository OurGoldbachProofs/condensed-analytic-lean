import Mathlib

theorem Conjectures.Goldbach.GasDeningerFrobeniusRescaling : (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (v : K → ℝ), (∀ x y : K, v (x * y) = v x * v y) → ∀ (k : ℕ) (x : K), v ((frobenius K p)^[k] x) = (v x) ^ (p ^ k)) := by
  intro p hp K _ _ v hmul k x
  have hpow : ∀ n : ℕ, 1 ≤ n → ∀ y : K, v (y ^ n) = (v y) ^ n := by
    intro n hn y
    induction n with
    | zero => omega
    | succ m ih =>
        cases m with
        | zero => simp
        | succ m =>
            rw [pow_succ, hmul, ih (Nat.succ_pos _), ← pow_succ]
  have hp1 : 1 ≤ p := Nat.Prime.one_le hp.out
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply, frobenius_def, ih (x ^ p), hpow p hp1 x, ← pow_mul, mul_comm p (p ^ k), ← pow_succ]
