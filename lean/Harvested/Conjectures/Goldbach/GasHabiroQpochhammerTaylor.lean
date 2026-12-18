import Mathlib

theorem Conjectures.Goldbach.GasHabiroQpochhammerTaylor : (∀ n : ℕ, let Q : Polynomial ℤ := ∏ j ∈ Finset.Icc 1 n, (1 - Polynomial.X ^ j : Polynomial ℤ); (∀ k : ℕ, k < n → (Q.comp (Polynomial.X + 1)).coeff k = 0) ∧ (Q.comp (Polynomial.X + 1)).coeff n = (-1 : ℤ) ^ n * (Nat.factorial n : ℤ)) := by
  classical
  intro n
  dsimp only
  let x : Polynomial ℤ := Polynomial.X
  let S (j : ℕ) : Polynomial ℤ := ∑ i ∈ Finset.range j, (x + 1) ^ i
  let T : Polynomial ℤ := ∏ j ∈ Finset.Icc 1 n, S j
  have hfac (j : ℕ) :
      (1 - x ^ j).comp (x + 1) = (-x) * S j := by
    calc
      (1 - x ^ j).comp (x + 1) = 1 - (x + 1) ^ j := by
        simp [x, Polynomial.sub_comp, Polynomial.pow_comp]
      _ = S j * (1 - (x + 1)) := (geom_sum_mul_neg (x + 1) j).symm
      _ = (-x) * S j := by ring
  have hQ :
      (∏ j ∈ Finset.Icc 1 n, (1 - x ^ j)).comp (x + 1) =
        Polynomial.C ((-1 : ℤ) ^ n) * (x ^ n * T) := by
    rw [Polynomial.prod_comp]
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    simp only [Nat.card_Icc, add_tsub_cancel_right]
    change (-x) ^ n * T = _
    rw [show -x = Polynomial.C (-1) * x by simp, mul_pow, ← Polynomial.C.map_pow, mul_assoc]
  have hS (j : ℕ) : (S j).eval 0 = (j : ℤ) := by
    simp [S, x, Polynomial.eval_finsetSum, Polynomial.eval_pow]
  have hfact (m : ℕ) : (∏ j ∈ Finset.Icc 1 m, (j : ℤ)) = (m.factorial : ℤ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ih,
        ← Nat.succ_eq_add_one, Nat.factorial_succ, Nat.cast_mul, mul_comm]
  have hT : T.coeff 0 = (n.factorial : ℤ) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    unfold T
    rw [Polynomial.eval_prod]
    simp_rw [hS]
    exact hfact n
  change (∀ k : ℕ, k < n → ((∏ j ∈ Finset.Icc 1 n, (1 - x ^ j)).comp (x + 1)).coeff k = 0)
      ∧ ((∏ j ∈ Finset.Icc 1 n, (1 - x ^ j)).comp (x + 1)).coeff n =
        (-1 : ℤ) ^ n * (n.factorial : ℤ)
  rw [hQ]
  constructor
  · intro k hk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_right (not_le.mpr hk), mul_zero]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, hT]
