import Mathlib

theorem Conjectures.Goldbach.GasTeichmullerLiftPadic : (∀ (p : ℕ) [Fact p.Prime], ∃ ω : ℤ_[p] →* ℤ_[p], (∀ a : ℤ_[p], Filter.Tendsto (fun n : ℕ => a ^ (p ^ n)) Filter.atTop (nhds (ω a))) ∧ (∀ a : ℤ_[p], (ω a) ^ p = ω a) ∧ (∀ a : ℤ_[p], ‖ω a - a‖ < 1) ∧ (∀ a b : ℤ_[p], ‖a - b‖ < 1 → ω a = ω b)) := by
  intro p hp
  let r : ℤ_[p] →+* ZMod p := PadicInt.toZMod
  let I : Ideal ℤ_[p] := Ideal.span {(p : ℤ_[p])}
  have hker : RingHom.ker r = I :=
    PadicInt.ker_toZMod.trans PadicInt.maximalIdeal_eq_span_p
  have hres (a b : ℤ_[p]) : ‖a - b‖ < 1 ↔ r a = r b := by
    rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton,
      ← sub_eq_zero (a := r a), ← map_sub, ← RingHom.mem_ker, hker]
  have hpow (a : ℤ_[p]) (n : ℕ) : r (a ^ (p ^ n)) = r a := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, map_pow, ih, ZMod.pow_card]
  have hbound (a b : ℤ_[p]) (hab : r a = r b) (n k : ℕ) (hk : k ≤ n) :
      dist (a ^ (p ^ n)) (b ^ (p ^ n)) ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    have h : a ≡ b [SMOD I] := by
      rw [SModEq.sub_mem, ← hker, RingHom.mem_ker, map_sub, sub_eq_zero]
      exact hab
    have hpI : (p : ℤ_[p]) ∈ I := Ideal.subset_span (Set.mem_singleton _)
    have h' := (SModEq.pow_pow_add_one hpI h n).mono
      (Ideal.pow_le_pow_right (hk.trans (Nat.le_succ n)))
    rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← Ideal.span_singleton_pow]
    exact SModEq.sub_mem.mp h'
  have hlim (a : ℤ_[p]) : ∃ x : ℤ_[p],
      Filter.Tendsto (fun n : ℕ => a ^ (p ^ n)) Filter.atTop (nhds x) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨k, ?_⟩
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm k m, pow_add, pow_mul]
    exact (hbound _ _ (hpow a m) k k le_rfl).trans_lt hk
  choose f hf using hlim
  let ω : ℤ_[p] →* ℤ_[p] :=
    { toFun := f
      map_one' := by
        apply tendsto_nhds_unique (hf 1)
        simpa only [one_pow] using
          (show Filter.Tendsto (fun _ : ℕ => (1 : ℤ_[p])) Filter.atTop (nhds 1)
            from tendsto_const_nhds)
      map_mul' := by
        intro a b
        apply tendsto_nhds_unique (hf (a * b))
        simpa only [mul_pow] using (hf a).mul (hf b) }
  refine ⟨ω, hf, ?_, ?_, ?_⟩
  · intro a
    apply tendsto_nhds_unique ((hf a).pow p)
    change Filter.Tendsto (fun n : ℕ => (a ^ (p ^ n)) ^ p) Filter.atTop (nhds (f a))
    simpa only [Function.comp_def, pow_succ, pow_mul] using
      (hf a).comp (Filter.tendsto_add_atTop_nat 1)
  · intro a
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp (hf a) 1 zero_lt_one
    have h := hk k le_rfl
    rw [dist_eq_norm, hres, hpow] at h
    exact (hres _ _).mpr h.symm
  · intro a b hab
    apply tendsto_nhds_unique _ (hf b)
    apply tendsto_of_tendsto_of_dist (hf a)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨k, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact (hbound a b ((hres a b).mp hab) n k hn).trans_lt hk
