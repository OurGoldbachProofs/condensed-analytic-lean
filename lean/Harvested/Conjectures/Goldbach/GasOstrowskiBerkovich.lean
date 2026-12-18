import Mathlib

namespace GasOstrowskiBerkovichAux

private lemma v_neg_one (v : ℤ → ℝ) (h1 : v 1 = 1) (hnn : ∀ n, 0 ≤ v n)
    (hmul : ∀ a b, v (a * b) = v a * v b) : v (-1) = 1 := by
  have hsq : v (-1) * v (-1) = 1 := by
    rw [← hmul (-1) (-1)]
    simpa using h1
  have h0 : 0 ≤ v (-1) := hnn (-1)
  nlinarith

private lemma v_natAbs (v : ℤ → ℝ) (h1 : v 1 = 1) (hnn : ∀ n, 0 ≤ v n)
    (hmul : ∀ a b, v (a * b) = v a * v b) (n : ℤ) : v n = v (n.natAbs : ℤ) := by
  rcases Int.natAbs_eq n with h | h
  · conv_lhs => rw [h]
  · conv_lhs => rw [h]
    rw [show -((n.natAbs : ℤ)) = (-1) * (n.natAbs : ℤ) by ring, hmul,
      v_neg_one v h1 hnn hmul, one_mul]

private lemma v_pow (v : ℤ → ℝ) (h1 : v 1 = 1) (hmul : ∀ a b, v (a * b) = v a * v b)
    (a : ℤ) : ∀ k : ℕ, v (a ^ k) = (v a) ^ k
  | 0 => by simpa using h1
  | k + 1 => by rw [pow_succ, pow_succ, hmul, v_pow v h1 hmul a k]

private lemma v_nat_le (v : ℤ → ℝ) (h0 : v 0 = 0) (h1 : v 1 = 1)
    (hadd : ∀ a b, v (a + b) ≤ v a + v b) : ∀ m : ℕ, v (m : ℤ) ≤ (m : ℝ)
  | 0 => by simp [h0]
  | m + 1 => by
      have ih := v_nat_le v h0 h1 hadd m
      have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      rw [hcast]
      have hle := hadd (m : ℤ) 1
      rw [h1] at hle
      push_cast
      linarith

private lemma v_list_prod_eq_one (v : ℤ → ℝ) (h1 : v 1 = 1)
    (hmul : ∀ a b, v (a * b) = v a * v b) :
    ∀ l : List ℕ, (∀ p ∈ l, v (p : ℤ) = 1) → v ((l.prod : ℕ) : ℤ) = 1
  | [], _ => by simpa using h1
  | a :: l, hl => by
      simp only [List.prod_cons, Nat.cast_mul, hmul]
      rw [hl a (by simp), one_mul]
      exact v_list_prod_eq_one v h1 hmul l (fun p hp => hl p (by simp [hp]))

private lemma base_bound (v : ℤ → ℝ) (h0 : v 0 = 0) (h1 : v 1 = 1) (hnn : ∀ n, 0 ≤ v n)
    (hmul : ∀ a b, v (a * b) = v a * v b) (hadd : ∀ a b, v (a + b) ≤ v a + v b)
    (b : ℕ) (hb : 2 ≤ b) :
    ∀ d m : ℕ, m < b ^ (d + 1) →
      v (m : ℤ) ≤ ((d + 1 : ℕ) : ℝ) * (b : ℝ) * (max 1 (v (b : ℤ))) ^ d
  | 0, m, hm => by
      simp only [zero_add, pow_one] at hm
      simp only [zero_add, pow_zero, mul_one, Nat.cast_one, one_mul]
      have hle := v_nat_le v h0 h1 hadd m
      have hmb : (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast hm.le
      linarith
  | d + 1, m, hm => by
      have hb_pos : 0 < b := by omega
      have hdiv_lt : m / b < b ^ (d + 1) := by
        rw [Nat.div_lt_iff_lt_mul hb_pos]
        simpa [pow_succ] using hm
      have hih := base_bound v h0 h1 hnn hmul hadd b hb d (m / b) hdiv_lt
      have hmod_lt : Nat.mod m b < b := Nat.mod_lt m hb_pos
      have hmod_le : v ((Nat.mod m b : ℕ) : ℤ) ≤ (b : ℝ) :=
        (v_nat_le v h0 h1 hadd _).trans (by exact_mod_cast hmod_lt.le)
      have hdecomp : (m : ℤ) = (b : ℤ) * ((m / b : ℕ) : ℤ) + ((Nat.mod m b : ℕ) : ℤ) := by
        have h := Nat.div_add_mod m b
        exact_mod_cast h.symm
      set M : ℝ := max 1 (v (b : ℤ))
      have hM1 : 1 ≤ M := le_max_left _ _
      have hM0 : 0 ≤ M := by linarith
      have hvbM : v (b : ℤ) ≤ M := le_max_right _ _
      have hpow_ge : 1 ≤ M ^ (d + 1) := one_le_pow₀ hM1
      have h1 : v (m : ℤ) ≤ v (b : ℤ) * v ((m / b : ℕ) : ℤ) + v ((Nat.mod m b : ℕ) : ℤ) := by
        rw [hdecomp]
        exact (hadd _ _).trans (by rw [hmul])
      have h2 : v (b : ℤ) * v ((m / b : ℕ) : ℤ) ≤ M * (((d + 1 : ℕ) : ℝ) * (b : ℝ) * M ^ d) :=
        mul_le_mul hvbM hih (hnn _) hM0
      have h3 : (b : ℝ) ≤ (b : ℝ) * M ^ (d + 1) := by
        have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
        nlinarith
      have h4 : M * (((d + 1 : ℕ) : ℝ) * (b : ℝ) * M ^ d) + (b : ℝ) * M ^ (d + 1) =
          (((d + 1 + 1 : ℕ) : ℝ) * (b : ℝ) * M ^ (d + 1)) := by
        push_cast
        rw [pow_succ]
        ring
      linarith

private lemma one_add_pow_ge_quad (δ : ℝ) (hδ : 0 ≤ δ) :
    ∀ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ k
  | 0 => by norm_num
  | 1 => by simp; linarith
  | k + 1 => by
      have ih := one_add_pow_ge_quad δ hδ k
      have h1 : 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k := one_add_mul_le_pow (by linarith) k
      have hstep : (1 + δ) ^ (k + 1) = (1 + δ) ^ k + δ * (1 + δ) ^ k := by rw [pow_succ]; ring
      rw [hstep]
      have h2 : δ * (1 + (k : ℝ) * δ) ≤ δ * (1 + δ) ^ k :=
        mul_le_mul_of_nonneg_left h1 hδ
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast
      nlinarith

private lemma exp_ge_quad (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h
  norm_num [Nat.factorial] at h
  linarith

end GasOstrowskiBerkovichAux

open GasOstrowskiBerkovichAux in
theorem Conjectures.Goldbach.GasOstrowskiBerkovich : (∀ v : ℤ → ℝ, v 0 = 0 → v 1 = 1 → (∀ n, 0 ≤ v n) → (∀ a b, v (a * b) = v a * v b) → (∀ a b, v (a + b) ≤ v a + v b) → (∀ n : ℤ, n ≠ 0 → v n = 1) ∨ (∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ n : ℤ, v n = (|n| : ℝ) ^ t) ∨ (∃ p : ℕ, p.Prime ∧ ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ n : ℤ, v n = if n = 0 then 0 else c ^ (n.natAbs.factorization p))) := by
  intro v h0 h1 hnn hmul hadd
  by_cases hbound : ∀ m : ℕ, 1 ≤ m → v (m : ℤ) ≤ 1
  · have hall_le : ∀ a : ℤ, v a ≤ 1 := by
      intro a
      by_cases ha : a = 0
      · subst ha; linarith
      · rw [v_natAbs v h1 hnn hmul a]
        exact hbound a.natAbs (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha))
    by_cases hall_prime : ∀ p : ℕ, p.Prime → v (p : ℤ) = 1
    · left
      intro n hn
      rw [v_natAbs v h1 hnn hmul n]
      have hm0 : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
      rw [← Nat.prod_primeFactorsList hm0]
      exact v_list_prod_eq_one v h1 hmul _ (fun p hp => hall_prime p (Nat.prime_of_mem_primeFactorsList hp))
    · right; right
      push_neg at hall_prime
      rcases hall_prime with ⟨p, hp, hvp_ne⟩
      have hvp_le : v (p : ℤ) ≤ 1 := hbound p hp.one_lt.le
      have hvp_lt : v (p : ℤ) < 1 := lt_of_le_of_ne hvp_le hvp_ne
      have hother : ∀ q : ℕ, q.Prime → q ≠ p → v (q : ℤ) = 1 := by
        intro q hq hne
        by_contra hvq_ne
        have hvq_lt : v (q : ℤ) < 1 := lt_of_le_of_ne (hbound q hq.one_lt.le) hvq_ne
        let r : ℝ := max (v (p : ℤ)) (v (q : ℤ))
        have hr0 : 0 ≤ r := le_trans (hnn (p : ℤ)) (le_max_left _ _)
        have hr1 : r < 1 := max_lt hvp_lt hvq_lt
        have htend : Filter.Tendsto (fun k : ℕ => r ^ k) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
        rcases (Metric.tendsto_atTop.mp htend) (1 / 2) (by norm_num) with ⟨k, hk⟩
        have hrk : r ^ k < 1 / 2 := by
          have hdist := hk k le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr0 k)] at hdist
          exact hdist
        have hpk : (v (p : ℤ)) ^ k < 1 / 2 :=
          lt_of_le_of_lt (pow_le_pow_left₀ (hnn _) (le_max_left _ _) k) hrk
        have hqk : (v (q : ℤ)) ^ k < 1 / 2 :=
          lt_of_le_of_lt (pow_le_pow_left₀ (hnn _) (le_max_right _ _) k) hrk
        have hcop : Nat.Coprime (p ^ k) (q ^ k) :=
          ((Nat.coprime_primes hp hq).mpr hne.symm).pow k k
        have hbez : (1 : ℤ) = ((p ^ k : ℕ) : ℤ) * Nat.gcdA (p ^ k) (q ^ k) +
            ((q ^ k : ℕ) : ℤ) * Nat.gcdB (p ^ k) (q ^ k) := by
          have h := Nat.gcd_eq_gcd_ab (p ^ k) (q ^ k)
          rw [hcop.gcd_eq_one, Nat.cast_one] at h
          exact h
        have h1le : (1 : ℝ) ≤ (v (p : ℤ)) ^ k + (v (q : ℤ)) ^ k := by
          calc (1 : ℝ) = v 1 := h1.symm
            _ = v (((p ^ k : ℕ) : ℤ) * Nat.gcdA (p ^ k) (q ^ k) +
                  ((q ^ k : ℕ) : ℤ) * Nat.gcdB (p ^ k) (q ^ k)) := by rw [← hbez]
            _ ≤ v (((p ^ k : ℕ) : ℤ) * Nat.gcdA (p ^ k) (q ^ k)) +
                  v (((q ^ k : ℕ) : ℤ) * Nat.gcdB (p ^ k) (q ^ k)) := hadd _ _
            _ = v ((p : ℤ) ^ k) * v (Nat.gcdA (p ^ k) (q ^ k)) +
                  v ((q : ℤ) ^ k) * v (Nat.gcdB (p ^ k) (q ^ k)) := by
                push_cast; rw [hmul, hmul]
            _ = (v (p : ℤ)) ^ k * v (Nat.gcdA (p ^ k) (q ^ k)) +
                  (v (q : ℤ)) ^ k * v (Nat.gcdB (p ^ k) (q ^ k)) := by
                rw [v_pow v h1 hmul, v_pow v h1 hmul]
            _ ≤ (v (p : ℤ)) ^ k * 1 + (v (q : ℤ)) ^ k * 1 := by
                gcongr
                · exact pow_nonneg (hnn _) k
                · exact hall_le _
                · exact pow_nonneg (hnn _) k
                · exact hall_le _
            _ = (v (p : ℤ)) ^ k + (v (q : ℤ)) ^ k := by ring
        linarith
      refine ⟨p, hp, v (p : ℤ), hnn _, hvp_lt, fun n => ?_⟩
      by_cases hn : n = 0
      · subst hn; simp [h0]
      · rw [if_neg hn, v_natAbs v h1 hnn hmul n]
        set m := n.natAbs
        have hm0 : m ≠ 0 := Int.natAbs_ne_zero.mpr hn
        set e := m.factorization p
        set r := m / p ^ e
        have hfac : p ^ e * r = m := Nat.ordProj_mul_ordCompl_eq_self m p
        have hr0 : r ≠ 0 := by
          intro h
          rw [h, mul_zero] at hfac
          exact hm0 hfac.symm
        have hndvd : ¬ p ∣ r := Nat.not_dvd_ordCompl hp hm0
        have hvr : v (r : ℤ) = 1 := by
          rw [← Nat.prod_primeFactorsList hr0]
          refine v_list_prod_eq_one v h1 hmul _ (fun q hq => ?_)
          have hqP : q.Prime := Nat.prime_of_mem_primeFactorsList hq
          have hqne : q ≠ p := by
            intro heq
            subst heq
            exact hndvd (Nat.dvd_of_mem_primeFactorsList hq)
          exact hother q hqP hqne
        rw [← hfac, Nat.cast_mul, hmul, Nat.cast_pow, v_pow v h1 hmul, hvr, mul_one]
  · right; left
    push_neg at hbound
    rcases hbound with ⟨m₀, hm₀1, hvm₀⟩
    have hm₀2 : 2 ≤ m₀ := by
      by_contra h
      have h1' : m₀ = 1 := by omega
      subst h1'
      simp [h1] at hvm₀
    have hall_gt : ∀ b : ℕ, 2 ≤ b → 1 < v (b : ℤ) := by
      intro b hb
      by_contra hle
      push_neg at hle
      have hM1 : max 1 (v (b : ℤ)) = 1 := max_eq_left hle
      set δ : ℝ := v (m₀ : ℤ) - 1
      have hδ : 0 < δ := by linarith
      have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
      have hlogm : 0 < Real.log (m₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m₀))
      set α : ℝ := Real.log (m₀ : ℝ) / Real.log (b : ℝ)
      have hα : 0 < α := div_pos hlogm hlogb
      have hbound_k : ∀ k : ℕ, 1 ≤ k →
          (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 ≤ ((k : ℝ) * α + 1) * (b : ℝ) := by
        intro k hk
        set d := Nat.log b (m₀ ^ k)
        have hlt : m₀ ^ k < b ^ (d + 1) := Nat.lt_pow_succ_log_self (by omega) _
        have hpow_le : b ^ d ≤ m₀ ^ k := Nat.pow_log_le_self b (pow_ne_zero k (by omega))
        have hd_le : (d : ℝ) ≤ (k : ℝ) * α := by
          have hlog : Real.log ((b ^ d : ℕ) : ℝ) ≤ Real.log ((m₀ ^ k : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast hpow_le)
          rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at hlog
          dsimp [α]
          rw [← mul_div_assoc]
          exact (le_div_iff₀ hlogb).mpr hlog
        have h1' := base_bound v h0 h1 hnn hmul hadd b hb d (m₀ ^ k) hlt
        rw [hM1, one_pow, mul_one, Nat.cast_pow, v_pow v h1 hmul] at h1'
        have h2' := one_add_pow_ge_quad δ hδ.le k
        have h3' : 1 + δ = v (m₀ : ℤ) := by dsimp [δ]; ring
        rw [h3'] at h2'
        have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
        have h4' : ((d + 1 : ℕ) : ℝ) * (b : ℝ) ≤ ((k : ℝ) * α + 1) * (b : ℝ) := by
          push_cast; nlinarith
        linarith
      let k : ℕ := ⌈(2 * α * (b : ℝ) + 2 * (b : ℝ)) / δ ^ 2⌉₊ + 2
      have hk1 : 1 ≤ k := by omega
      have hbk := hbound_k k hk1
      have hk_ge : (2 * α * (b : ℝ) + 2 * (b : ℝ)) / δ ^ 2 + 2 ≤ (k : ℝ) := by
        dsimp [k]; push_cast; linarith [Nat.le_ceil ((2 * α * (b : ℝ) + 2 * (b : ℝ)) / δ ^ 2)]
      have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
      have hkm1 : (2 * α * (b : ℝ) + 2 * (b : ℝ)) / δ ^ 2 + 1 ≤ (k : ℝ) - 1 := by linarith
      have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hprod : ((k : ℝ) - 1) * δ ^ 2 ≥ 2 * α * (b : ℝ) + 2 * (b : ℝ) + δ ^ 2 := by
        have := (div_le_iff₀ hδ2).mp (show (2 * α * (b : ℝ) + 2 * (b : ℝ)) / δ ^ 2 ≤ (k : ℝ) - 1 - 1 by linarith)
        linarith
      nlinarith
    have hratio : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b →
        Real.log (v (a : ℤ)) / Real.log (a : ℝ) ≤ Real.log (v (b : ℤ)) / Real.log (b : ℝ) := by
      intro a b ha hb
      have hva : 1 < v (a : ℤ) := hall_gt a ha
      have hvb : 1 < v (b : ℤ) := hall_gt b hb
      have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
      have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
      have hlogvb : 0 < Real.log (v (b : ℤ)) := Real.log_pos hvb
      by_contra hgt
      push_neg at hgt
      set η : ℝ := Real.log (v (a : ℤ)) - Real.log (a : ℝ) / Real.log (b : ℝ) * Real.log (v (b : ℤ))
      have hη : 0 < η := by
        have := (div_lt_div_iff₀ hlogb hloga).mp hgt
        have h1' : Real.log (a : ℝ) / Real.log (b : ℝ) * Real.log (v (b : ℤ)) < Real.log (v (a : ℤ)) := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hlogb]
          linarith
        linarith
      set α : ℝ := Real.log (a : ℝ) / Real.log (b : ℝ)
      have hα : 0 < α := div_pos hloga hlogb
      have hM : max 1 (v (b : ℤ)) = v (b : ℤ) := max_eq_right hvb.le
      have hexp_bound : ∀ k : ℕ, 1 ≤ k →
          Real.exp ((k : ℝ) * η) ≤ ((k : ℝ) * α + 1) * (b : ℝ) := by
        intro k hk
        set d := Nat.log b (a ^ k)
        have hlt : a ^ k < b ^ (d + 1) := Nat.lt_pow_succ_log_self (by omega) _
        have hpow_le : b ^ d ≤ a ^ k := Nat.pow_log_le_self b (pow_ne_zero k (by omega))
        have hd_le : (d : ℝ) ≤ (k : ℝ) * α := by
          have hlog : Real.log ((b ^ d : ℕ) : ℝ) ≤ Real.log ((a ^ k : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast hpow_le)
          rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at hlog
          dsimp [α]
          rw [← mul_div_assoc]
          exact (le_div_iff₀ hlogb).mpr hlog
        have h1' := base_bound v h0 h1 hnn hmul hadd b hb d (a ^ k) hlt
        rw [hM, Nat.cast_pow, v_pow v h1 hmul] at h1'
        have hvb_pow : (v (b : ℤ)) ^ d ≤ Real.exp ((k : ℝ) * α * Real.log (v (b : ℤ))) := by
          have hpos : 0 < v (b : ℤ) := by linarith
          rw [show (v (b : ℤ)) ^ d = Real.exp ((d : ℝ) * Real.log (v (b : ℤ))) by
            rw [mul_comm, Real.exp_mul, Real.exp_log hpos, Real.rpow_natCast]]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd_le hlogvb.le)
        have hva_pow : (v (a : ℤ)) ^ k = Real.exp ((k : ℝ) * Real.log (v (a : ℤ))) := by
          have hpos : 0 < v (a : ℤ) := by linarith
          rw [mul_comm, Real.exp_mul, Real.exp_log hpos, Real.rpow_natCast]
        have h2' : Real.exp ((k : ℝ) * Real.log (v (a : ℤ))) ≤
            ((k : ℝ) * α + 1) * (b : ℝ) * Real.exp ((k : ℝ) * α * Real.log (v (b : ℤ))) := by
          have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
          have hd1 : ((d + 1 : ℕ) : ℝ) * (b : ℝ) ≤ ((k : ℝ) * α + 1) * (b : ℝ) := by
            push_cast; nlinarith
          have h3' : ((d + 1 : ℕ) : ℝ) * (b : ℝ) * (v (b : ℤ)) ^ d ≤
              ((k : ℝ) * α + 1) * (b : ℝ) * Real.exp ((k : ℝ) * α * Real.log (v (b : ℤ))) :=
            mul_le_mul hd1 hvb_pow (pow_nonneg (by linarith) d) (by positivity)
          linarith
        have hsplit : Real.exp ((k : ℝ) * Real.log (v (a : ℤ))) =
            Real.exp ((k : ℝ) * η) * Real.exp ((k : ℝ) * α * Real.log (v (b : ℤ))) := by
          rw [← Real.exp_add]
          congr 1
          dsimp [η, α]
          ring
        rw [hsplit] at h2'
        exact le_of_mul_le_mul_right h2' (Real.exp_pos _)
      let k : ℕ := ⌈(2 * α * (b : ℝ) + 2 * (b : ℝ)) / η ^ 2⌉₊ + 1
      have hk1 : 1 ≤ k := by omega
      have hq := exp_ge_quad ((k : ℝ) * η) (mul_nonneg (Nat.cast_nonneg k) hη.le)
      have he := hexp_bound k hk1
      have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
      have hk_ge : (2 * α * (b : ℝ) + 2 * (b : ℝ)) / η ^ 2 + 1 ≤ (k : ℝ) := by
        dsimp [k]; push_cast; linarith [Nat.le_ceil ((2 * α * (b : ℝ) + 2 * (b : ℝ)) / η ^ 2)]
      have hprod : (k : ℝ) * η ^ 2 ≥ 2 * α * (b : ℝ) + 2 * (b : ℝ) + η ^ 2 := by
        have := (div_le_iff₀ hη2).mp (show (2 * α * (b : ℝ) + 2 * (b : ℝ)) / η ^ 2 ≤ (k : ℝ) - 1 by linarith)
        linarith
      have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith
    set t : ℝ := Real.log (v (2 : ℤ)) / Real.log (2 : ℝ)
    have hv2_gt : 1 < v (2 : ℤ) := hall_gt 2 le_rfl
    have hv2_le : v (2 : ℤ) ≤ 2 := by simpa using v_nat_le v h0 h1 hadd 2
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have ht0 : 0 < t := div_pos (Real.log_pos hv2_gt) hlog2
    have ht1 : t ≤ 1 := (div_le_one hlog2).mpr (Real.log_le_log (by linarith) hv2_le)
    refine ⟨t, ht0, ht1, fun n => ?_⟩
    rw [v_natAbs v h1 hnn hmul n]
    have habs : |(n : ℝ)| = (n.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
    rcases eq_or_ne n.natAbs 0 with hm0 | hm0
    · rw [hm0, Nat.cast_zero, Nat.cast_zero, h0, Real.zero_rpow ht0.ne']
    · rcases eq_or_ne n.natAbs 1 with hm1 | hm1
      · rw [hm1, Nat.cast_one, Nat.cast_one, h1, Real.one_rpow]
      · have hm2 : 2 ≤ n.natAbs := by omega
        have heq : Real.log (v (n.natAbs : ℤ)) / Real.log (n.natAbs : ℝ) = t :=
          le_antisymm (hratio n.natAbs 2 hm2 le_rfl) (hratio 2 n.natAbs le_rfl hm2)
        have hlogm : 0 < Real.log (n.natAbs : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < n.natAbs))
        have hlogv : Real.log (v (n.natAbs : ℤ)) = Real.log (n.natAbs : ℝ) * t := by
          rw [← heq, mul_div_cancel₀ _ hlogm.ne']
        have hvm_pos : 0 < v (n.natAbs : ℤ) := lt_trans zero_lt_one (hall_gt n.natAbs hm2)
        have hm_pos : (0 : ℝ) < (n.natAbs : ℝ) := by exact_mod_cast (by omega : 0 < n.natAbs)
        rw [Real.rpow_def_of_pos hm_pos, ← hlogv, Real.exp_log hvm_pos]
