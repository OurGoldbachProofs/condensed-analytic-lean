import Mathlib

theorem Conjectures.Goldbach.GasBanachGaseousSum :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (l : ℝ), |l| < 1 →
      (∀ b : ℕ → E, (∃ C : ℝ, ∀ n : ℕ, ‖b n‖ ≤ C) → ∃! a : ℕ → E,
          (∃ M : ℝ, ∀ n : ℕ, ‖a n‖ ≤ M) ∧ ∀ n : ℕ, a n - l • a (n + 1) = b n) ∧
      (∀ b : ℕ → E, Filter.Tendsto b Filter.atTop (nhds 0) → ∃ a : ℕ → E,
          Filter.Tendsto a Filter.atTop (nhds 0) ∧ ∀ n : ℕ, a n - l • a (n + 1) = b n) := by
  intro E _ _ _ l hl
  have hl0 : (0 : ℝ) ≤ |l| := abs_nonneg l
  have hgeom : Summable (fun k : ℕ => |l| ^ k) := summable_geometric_of_lt_one hl0 hl
  have hsum : ∀ (b : ℕ → E) (C : ℝ), (∀ n, ‖b n‖ ≤ C) → ∀ n,
      Summable (fun k : ℕ => l ^ k • b (n + k)) := by
    intro b C hC n
    refine Summable.of_norm_bounded (g := fun k : ℕ => C * |l| ^ k)
      (hgeom.mul_left C) (fun k => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    calc |l| ^ k * ‖b (n + k)‖ ≤ |l| ^ k * C :=
          mul_le_mul_of_nonneg_left (hC (n + k)) (pow_nonneg hl0 k)
      _ = C * |l| ^ k := mul_comm _ _
  have heq : ∀ (b : ℕ → E) (C : ℝ), (∀ n, ‖b n‖ ≤ C) → ∀ n,
      (∑' k : ℕ, l ^ k • b (n + k)) - l • (∑' k : ℕ, l ^ k • b ((n + 1) + k)) = b n := by
    intro b C hC n
    have h1 := hsum b C hC n
    have hA : (∑' k : ℕ, l ^ k • b (n + k)) =
        b n + ∑' k : ℕ, l ^ (k + 1) • b (n + (k + 1)) := by
      rw [h1.tsum_eq_zero_add]
      congr 1
      · simp
    have hB : l • (∑' k : ℕ, l ^ k • b ((n + 1) + k)) =
        ∑' k : ℕ, l ^ (k + 1) • b (n + (k + 1)) := by
      rw [← tsum_const_smul'' (g := l)]
      refine tsum_congr (fun k => ?_)
      have h1 : l • (l ^ k • b (n + 1 + k)) = (l * l ^ k) • b (n + 1 + k) :=
        smul_smul l (l ^ k) (b (n + 1 + k))
      have hidx : n + 1 + k = n + (k + 1) := by omega
      rw [h1, ← pow_succ', hidx]
    rw [hA, hB]
    abel
  have hbdd : ∀ (b : ℕ → E) (C : ℝ), (∀ n, ‖b n‖ ≤ C) → ∀ n,
      ‖∑' k : ℕ, l ^ k • b (n + k)‖ ≤ C * (1 - |l|)⁻¹ := by
    intro b C hC n
    have h1n : Summable (fun k : ℕ => ‖l ^ k • b (n + k)‖) := by
      refine Summable.of_norm_bounded (g := fun k : ℕ => C * |l| ^ k)
        (hgeom.mul_left C) (fun k => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs, abs_pow]
      calc |l| ^ k * ‖b (n + k)‖ ≤ |l| ^ k * C :=
            mul_le_mul_of_nonneg_left (hC (n + k)) (pow_nonneg hl0 k)
        _ = C * |l| ^ k := mul_comm _ _
    have h2 : (∑' k : ℕ, ‖l ^ k • b (n + k)‖) ≤ ∑' k : ℕ, C * |l| ^ k := by
      refine h1n.tsum_le_tsum (fun k => ?_) (hgeom.mul_left C)
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      calc |l| ^ k * ‖b (n + k)‖ ≤ |l| ^ k * C :=
            mul_le_mul_of_nonneg_left (hC (n + k)) (pow_nonneg hl0 k)
        _ = C * |l| ^ k := mul_comm _ _
    calc ‖∑' k : ℕ, l ^ k • b (n + k)‖
        ≤ ∑' k : ℕ, ‖l ^ k • b (n + k)‖ := norm_tsum_le_tsum_norm h1n
      _ ≤ ∑' k : ℕ, C * |l| ^ k := h2
      _ = C * (1 - |l|)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hl0 hl]
  have haeq : ∀ (a : ℕ → E) (b : ℕ → E), (∀ n, a n - l • a (n + 1) = b n) → ∀ n,
      a n = b n + l • a (n + 1) := by
    intro a b h n
    rw [← h n]
    abel
  constructor
  · intro b hb
    obtain ⟨C, hC⟩ := hb
    refine ⟨fun n => ∑' k : ℕ, l ^ k • b (n + k), ⟨⟨C * (1 - |l|)⁻¹, hbdd b C hC⟩, heq b C hC⟩, ?_⟩
    rintro a' ⟨⟨M', hM'⟩, hrec⟩
    funext n
    have hd : ∀ m, a' m - (∑' k : ℕ, l ^ k • b (m + k)) =
        l • (a' (m + 1) - (∑' k : ℕ, l ^ k • b ((m + 1) + k))) := by
      intro m
      have h1 := hrec m
      have h2 := heq b C hC m
      rw [smul_sub]
      calc a' m - (∑' k : ℕ, l ^ k • b (m + k))
          = (a' m - l • a' (m + 1)) + (l • a' (m + 1) - (∑' k : ℕ, l ^ k • b (m + k))) := by
            abel
        _ = b m + (l • a' (m + 1) - (∑' k : ℕ, l ^ k • b (m + k))) := by rw [h1]
        _ = l • a' (m + 1) - ((∑' k : ℕ, l ^ k • b (m + k)) - b m) := by abel
        _ = l • a' (m + 1) - l • (∑' k : ℕ, l ^ k • b ((m + 1) + k)) := by
            have h3 : (∑' k : ℕ, l ^ k • b (m + k)) - b m =
                l • (∑' k : ℕ, l ^ k • b ((m + 1) + k)) := by
              rw [← h2]
              abel
            rw [h3]
    have hstep : ∀ K : ℕ, a' n - (∑' k : ℕ, l ^ k • b (n + k)) =
        l ^ K • (a' (n + K) - (∑' k : ℕ, l ^ k • b ((n + K) + k))) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
          rw [ih, hd (n + K), smul_smul, ← pow_succ]
          simp only [Nat.add_succ]
    have hbound : ∀ K : ℕ, ‖a' n - (∑' k : ℕ, l ^ k • b (n + k))‖ ≤
        |l| ^ K * (M' + C * (1 - |l|)⁻¹) := by
      intro K
      rw [hstep K, norm_smul, Real.norm_eq_abs, abs_pow]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hl0 K)
      calc ‖a' (n + K) - (∑' k : ℕ, l ^ k • b ((n + K) + k))‖
          ≤ ‖a' (n + K)‖ + ‖∑' k : ℕ, l ^ k • b ((n + K) + k)‖ := norm_sub_le _ _
        _ ≤ M' + C * (1 - |l|)⁻¹ := add_le_add (hM' (n + K)) (hbdd b C hC (n + K))
    have hlim : Filter.Tendsto (fun K : ℕ => |l| ^ K * (M' + C * (1 - |l|)⁻¹))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hl0 hl).mul_const
        (M' + C * (1 - |l|)⁻¹)
    have hzero : ‖a' n - (∑' k : ℕ, l ^ k • b (n + k))‖ ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbound
    have hzero' : a' n - (∑' k : ℕ, l ^ k • b (n + k)) = 0 :=
      norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _))
    exact sub_eq_zero.mp hzero'
  · intro b hb
    have hbdd' : ∃ C : ℝ, ∀ n : ℕ, ‖b n‖ ≤ C := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hb 1 one_pos
      refine ⟨1 + ∑ k ∈ Finset.range N, ‖b k‖, fun n => ?_⟩
      have hS0 : (0 : ℝ) ≤ ∑ k ∈ Finset.range N, ‖b k‖ :=
        Finset.sum_nonneg (fun i _ => norm_nonneg (b i))
      by_cases hn : n < N
      · have hle : ‖b n‖ ≤ ∑ k ∈ Finset.range N, ‖b k‖ :=
          Finset.single_le_sum (f := fun k => ‖b k‖) (fun i _ => norm_nonneg (b i))
            (Finset.mem_range.mpr hn)
        linarith
      · have hle : ‖b n‖ ≤ 1 := by
          have h := hN n (Nat.le_of_not_lt hn)
          rw [dist_eq_norm, sub_zero] at h
          exact le_of_lt h
        linarith
    obtain ⟨C, hC⟩ := hbdd'
    have hC0 : (0 : ℝ) ≤ C := le_trans (norm_nonneg _) (hC 0)
    have hden : (0 : ℝ) < 1 - |l| := by linarith
    have hD0 : (0 : ℝ) ≤ C * (1 - |l|)⁻¹ := by positivity
    set a : ℕ → E := fun n => ∑' k : ℕ, l ^ k • b (n + k) with ha
    have haeq' : ∀ n, a n = b n + l • a (n + 1) := by
      intro n
      rw [ha]
      exact haeq (fun m => ∑' k : ℕ, l ^ k • b (m + k)) b (heq b C hC) n
    have hiter : ∀ n K : ℕ, a n =
        (∑ k ∈ Finset.range K, l ^ k • b (n + k)) + l ^ K • a (n + K) := by
      intro n K
      induction K with
      | zero => simp
      | succ K ih =>
          rw [ih, haeq' (n + K), smul_add, smul_smul, ← pow_succ, Finset.sum_range_succ]
          simp only [Nat.add_succ]
          abel
    refine ⟨a, ?_, ?_⟩
    · rw [Metric.tendsto_atTop]
      intro ε hε
      have htail : Filter.Tendsto (fun K : ℕ => |l| ^ K * (C * (1 - |l|)⁻¹))
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hl0 hl).mul_const
          (C * (1 - |l|)⁻¹)
      obtain ⟨K0, hK0⟩ := Metric.tendsto_atTop.mp htail (ε / 2) (by positivity)
      have hK0' : |l| ^ K0 * (C * (1 - |l|)⁻¹) < ε / 2 := by
        have h := hK0 K0 le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
        exact h
      have hpow : |l| ^ (K0 + 1) * (C * (1 - |l|)⁻¹) ≤ |l| ^ K0 * (C * (1 - |l|)⁻¹) := by
        refine mul_le_mul_of_nonneg_right ?_ hD0
        calc |l| ^ (K0 + 1) = |l| ^ K0 * |l| := pow_succ _ _
          _ ≤ |l| ^ K0 * 1 := mul_le_mul_of_nonneg_left (le_of_lt hl) (pow_nonneg hl0 K0)
          _ = |l| ^ K0 := mul_one _
      set S : ℝ := ∑ k ∈ Finset.range (K0 + 1), |l| ^ k with hS
      have hSpos : 0 < S := by
        have hmem : 0 ∈ Finset.range (K0 + 1) := Finset.mem_range.mpr (Nat.succ_pos K0)
        have hle : |l| ^ 0 ≤ S := by
          rw [hS]
          exact Finset.single_le_sum (f := fun k => |l| ^ k) (fun i _ => pow_nonneg hl0 i) hmem
        have h1 : (1 : ℝ) ≤ S := by simpa using hle
        linarith
      have hthr : ∀ k : ℕ, ∃ Nk : ℕ, ∀ m : ℕ, Nk ≤ m →
          ‖b m‖ < ε / 2 / S := by
        intro k
        have hp : (0 : ℝ) < ε / 2 / S := by positivity
        have := Metric.tendsto_atTop.mp hb (ε / 2 / S) hp
        obtain ⟨Nk, hNk⟩ := this
        exact ⟨Nk, fun m hm => by simpa [dist_eq_norm, sub_zero] using hNk m hm⟩
      choose Nk hNk using hthr
      refine ⟨∑ k ∈ Finset.range (K0 + 1), Nk k, fun n hn => ?_⟩
      have hnk : ∀ k ∈ Finset.range (K0 + 1), Nk k ≤ n + k := by
        intro k hk
        have h1 : Nk k ≤ ∑ j ∈ Finset.range (K0 + 1), Nk j :=
          Finset.single_le_sum (f := fun j => Nk j) (fun i _ => Nat.zero_le _) hk
        omega
      have hfin : ‖∑ k ∈ Finset.range (K0 + 1), l ^ k • b (n + k)‖ ≤ ε / 2 := by
        calc ‖∑ k ∈ Finset.range (K0 + 1), l ^ k • b (n + k)‖
            ≤ ∑ k ∈ Finset.range (K0 + 1), ‖l ^ k • b (n + k)‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range (K0 + 1), |l| ^ k * (ε / 2 / S) := by
              refine Finset.sum_le_sum (fun k hk => ?_)
              rw [norm_smul, Real.norm_eq_abs, abs_pow]
              exact mul_le_mul_of_nonneg_left
                (le_of_lt (hNk k (n + k) (hnk k hk))) (pow_nonneg hl0 k)
          _ = S * (ε / 2 / S) := by
              rw [hS, Finset.sum_mul]
          _ = ε / 2 := by
              field_simp
      have hlast : ‖l ^ (K0 + 1) • a (n + (K0 + 1))‖ ≤ |l| ^ (K0 + 1) * (C * (1 - |l|)⁻¹) := by
        rw [norm_smul, Real.norm_eq_abs, abs_pow]
        exact mul_le_mul_of_nonneg_left (hbdd b C hC (n + (K0 + 1))) (pow_nonneg hl0 _)
      rw [hiter n (K0 + 1), dist_eq_norm, sub_zero]
      calc ‖(∑ k ∈ Finset.range (K0 + 1), l ^ k • b (n + k)) + l ^ (K0 + 1) • a (n + (K0 + 1))‖
          ≤ ‖∑ k ∈ Finset.range (K0 + 1), l ^ k • b (n + k)‖ +
            ‖l ^ (K0 + 1) • a (n + (K0 + 1))‖ := norm_add_le _ _
        _ ≤ ε / 2 + |l| ^ (K0 + 1) * (C * (1 - |l|)⁻¹) := add_le_add hfin hlast
        _ ≤ ε / 2 + |l| ^ K0 * (C * (1 - |l|)⁻¹) := by linarith
        _ < ε := by linarith
    · intro n
      rw [ha]
      exact heq b C hC n
