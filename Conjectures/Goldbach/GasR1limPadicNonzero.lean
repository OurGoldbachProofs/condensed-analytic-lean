import Mathlib

theorem Conjectures.Goldbach.GasR1limPadicNonzero : (∀ p : ℕ, 2 ≤ p → ¬ Function.Surjective (fun (a : ℕ → ℤ) (n : ℕ) => a n - (p : ℤ) * a (n + 1))) := by
  intro p hp hsurj
  -- Test surjectivity against the sequence `n ↦ p^n`.
  obtain ⟨a, ha⟩ := hsurj (fun n : ℕ => (p : ℤ) ^ n)
  have ha' : ∀ n : ℕ, a n - (p : ℤ) * a (n + 1) = (p : ℤ) ^ n := fun n => congrFun ha n
  -- Iterating the recursion expresses `a 0` as a finite geometric sum plus a tail.
  have key : ∀ k : ℕ, a 0 = (∑ i ∈ Finset.range k, ((p : ℤ) ^ 2) ^ i) + (p : ℤ) ^ k * a k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : a k = (p : ℤ) ^ k + (p : ℤ) * a (k + 1) := by
        have := ha' k
        linarith
      have hpow : ((p : ℤ) ^ 2) ^ k = (p : ℤ) ^ k * (p : ℤ) ^ k := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
      rw [Finset.sum_range_succ, ih, hk, hpow]
      ring
  have hgeom : ∀ k : ℕ, (∑ i ∈ Finset.range k, ((p : ℤ) ^ 2) ^ i) * ((p : ℤ) ^ 2 - 1)
      = (p : ℤ) ^ (2 * k) - 1 := by
    intro k
    have h := geom_sum_mul ((p : ℤ) ^ 2) k
    have h2 : ((p : ℤ) ^ 2) ^ k = (p : ℤ) ^ (2 * k) := by rw [← pow_mul]
    rw [h2] at h
    exact h
  -- Clearing the denominator of the geometric sum leaves a fixed integer that must be
  -- divisible by every power of `p`.
  have hC : ∀ k : ℕ, (p : ℤ) ^ k ∣ ((p : ℤ) ^ 2 - 1) * a 0 + 1 := by
    intro k
    have hk := key k
    have hmul : ((p : ℤ) ^ 2 - 1) * a 0
        = (∑ i ∈ Finset.range k, ((p : ℤ) ^ 2) ^ i) * ((p : ℤ) ^ 2 - 1)
          + (p : ℤ) ^ k * a k * ((p : ℤ) ^ 2 - 1) := by
      rw [hk]
      ring
    rw [hgeom k] at hmul
    refine ⟨(p : ℤ) ^ k + ((p : ℤ) ^ 2 - 1) * a k, ?_⟩
    have hpow : (p : ℤ) ^ k * (p : ℤ) ^ k = (p : ℤ) ^ (2 * k) := by
      rw [← pow_add]
      congr 1
      ring
    have hexp : (p : ℤ) ^ k * ((p : ℤ) ^ k + ((p : ℤ) ^ 2 - 1) * a k)
        = (p : ℤ) ^ (2 * k) + (p : ℤ) ^ k * a k * ((p : ℤ) ^ 2 - 1) := by
      rw [mul_add, hpow]
      ring
    rw [hexp]
    linarith
  -- Take `k` so large that `p^k` exceeds the constant: it must vanish.
  obtain ⟨k, hk⟩ :
      ∃ k : ℕ, (((p : ℤ) ^ 2 - 1) * a 0 + 1).natAbs < ((p : ℤ) ^ k).natAbs := by
    refine ⟨(((p : ℤ) ^ 2 - 1) * a 0 + 1).natAbs + 1, ?_⟩
    have h3 : ((p : ℤ) ^ ((((p : ℤ) ^ 2 - 1) * a 0 + 1).natAbs + 1)).natAbs
        = p ^ ((((p : ℤ) ^ 2 - 1) * a 0 + 1).natAbs + 1) := by
      rw [Int.natAbs_pow, Int.natAbs_natCast]
    rw [h3]
    have h4 : 2 ^ ((((p : ℤ) ^ 2 - 1) * a 0 + 1).natAbs + 1)
        ≤ p ^ ((((p : ℤ) ^ 2 - 1) * a 0 + 1).natAbs + 1) :=
      Nat.pow_le_pow_left hp _
    have h5 : (((p : ℤ) ^ 2 - 1) * a 0 + 1).natAbs
        < 2 ^ ((((p : ℤ) ^ 2 - 1) * a 0 + 1).natAbs + 1) := by
      have := Nat.lt_two_pow_self (n := (((p : ℤ) ^ 2 - 1) * a 0 + 1).natAbs + 1)
      omega
    omega
  have hzero : ((p : ℤ) ^ 2 - 1) * a 0 + 1 = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hC k) hk
  -- But `(p^2 - 1) * a 0 = -1` is impossible because `p^2 - 1 ≥ 3`.
  have hd : (3 : ℤ) ≤ (p : ℤ) ^ 2 - 1 := by
    have h2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
    nlinarith
  have hdvd : ((p : ℤ) ^ 2 - 1) ∣ 1 := by
    refine ⟨-a 0, ?_⟩
    linarith
  have hle : (p : ℤ) ^ 2 - 1 ≤ 1 :=
    Int.le_of_dvd (a := (p : ℤ) ^ 2 - 1) (b := 1) (by norm_num) hdvd
  linarith
