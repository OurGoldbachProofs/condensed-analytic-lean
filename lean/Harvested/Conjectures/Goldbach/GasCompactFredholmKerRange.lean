import Mathlib

theorem Conjectures.Goldbach.GasCompactFredholmKerRange : (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] E), IsCompactOperator T → FiniteDimensional ℝ (LinearMap.ker (ContinuousLinearMap.id ℝ E - T).toLinearMap) ∧ IsClosed (Set.range (ContinuousLinearMap.id ℝ E - T))) := by
  intro E _ _ _ T hT
  let S : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - T
  let K : Submodule ℝ E := LinearMap.ker S.toLinearMap
  have hK_closed : IsClosed (K : Set E) := by
    have hEq : (K : Set E) = S ⁻¹' {0} := by
      ext x
      simp [K]
    rw [hEq]
    exact isClosed_singleton.preimage S.continuous
  have hT_eq_on_K : ∀ x ∈ K, T x = x := by
    intro x hx
    have h0 : x - T x = 0 := by simpa [K, S] using hx
    exact (sub_eq_zero.mp h0).symm
  have hK_fin : FiniteDimensional ℝ K := by
    apply FiniteDimensional.of_isCompactOperator_id (𝕜 := ℝ)
    have hT_mem : ∀ v ∈ K, T.toLinearMap v ∈ K := by
      intro v hv
      simpa [hT_eq_on_K v hv] using hv
    have hcomp : IsCompactOperator (T.toLinearMap.restrict hT_mem) :=
      hT.restrict hT_mem hK_closed
    have hid : (T.toLinearMap.restrict hT_mem : K → K) = id := by
      ext ⟨v, hv⟩
      exact hT_eq_on_K v hv
    rwa [hid] at hcomp
  have hS_closed : IsClosed (Set.range S) := by
    rw [← isSeqClosed_iff_isClosed]
    intro yseq y hyseq hy_tendsto
    have hx_exists : ∀ n, ∃ x : E, S x = yseq n := fun n => hyseq n
    choose x hx using hx_exists
    have hu_exists : ∀ n, ∃ u : E, S u = yseq n ∧ ∀ k ∈ K, ‖u‖ ≤ 2 * ‖u - k‖ := by
      intro n
      by_cases hxn : x n ∈ K
      · refine ⟨0, ?_, by simp⟩
        have h0 : S (x n) = 0 := by simpa [K] using hxn
        rw [map_zero, ← hx n, h0]
      · have hne : (K : Set E).Nonempty := ⟨0, by simp [K]⟩
        have hd_pos : 0 < Metric.infDist (x n) (K : Set E) := by
          have hne0 : Metric.infDist (x n) (K : Set E) ≠ 0 := by
            intro hd0
            have hmem : x n ∈ closure (K : Set E) :=
              (Metric.mem_closure_iff_infDist_zero hne).mpr hd0
            rw [hK_closed.closure_eq] at hmem
            exact hxn hmem
          exact lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hne0)
        have hlt : Metric.infDist (x n) (K : Set E) < 2 * Metric.infDist (x n) (K : Set E) := by
          linarith
        obtain ⟨kn, hkn, hdist⟩ := (Metric.infDist_lt_iff hne).mp hlt
        refine ⟨x n - kn, ?_, ?_⟩
        · have hkn0 : S kn = 0 := by simpa [K] using hkn
          rw [map_sub, hkn0, sub_zero, hx n]
        · intro k hk
          have hsum : kn + k ∈ K := by
            have h1 : S kn = 0 := by simpa [K] using hkn
            have h2 : S k = 0 := by simpa [K] using hk
            simp [K, map_add, h1, h2]
          have hle : Metric.infDist (x n) (K : Set E) ≤ dist (x n) (kn + k) :=
            Metric.infDist_le_dist_of_mem hsum
          have hdist_eq : dist (x n) (kn + k) = ‖x n - kn - k‖ := by
            rw [dist_eq_norm, sub_sub]
          have hnorm_eq : ‖x n - kn‖ = dist (x n) kn := (dist_eq_norm (x n) kn).symm
          linarith
    choose u huS hu_min using hu_exists
    have hu_bdd : ∃ R : ℝ, ∀ n, ‖u n‖ ≤ R := by
      by_contra hnot
      push Not at hnot
      have hstep : ∀ (m : ℕ) (R : ℝ), ∃ n : ℕ, m < n ∧ R < ‖u n‖ := by
        intro m R
        let M : ℝ := max R (∑ i ∈ Finset.range (m + 1), ‖u i‖)
        obtain ⟨n, hn⟩ := hnot M
        refine ⟨n, ?_, lt_of_le_of_lt (le_max_left _ _) hn⟩
        by_contra hle
        push Not at hle
        have hmem : n ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
        have hsum_ge : ‖u n‖ ≤ ∑ i ∈ Finset.range (m + 1), ‖u i‖ :=
          Finset.single_le_sum (fun i _ => norm_nonneg (u i)) hmem
        have hleM : ‖u n‖ ≤ M := le_trans hsum_ge (le_max_right _ _)
        linarith
      let φ : ℕ → ℕ := Nat.rec
        (Classical.choose (hnot (1 : ℝ)))
        (fun j prev => Classical.choose (hstep prev ((j + 2 : ℕ) : ℝ)))
      have hφ_strict : StrictMono φ := by
        apply strictMono_nat_of_lt_succ
        intro j
        exact (Classical.choose_spec (hstep (φ j) ((j + 2 : ℕ) : ℝ))).1
      have hφ_grow : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) < ‖u (φ j)‖ := by
        intro j
        cases j with
        | zero =>
          simpa [φ] using Classical.choose_spec (hnot (1 : ℝ))
        | succ j =>
          have h := (Classical.choose_spec (hstep (φ j) ((j + 2 : ℕ) : ℝ))).2
          change ((j + 2 : ℕ) : ℝ) < ‖u (Classical.choose (hstep (φ j) ((j + 2 : ℕ) : ℝ)))‖
          exact h
      have hnorm_pos : ∀ j : ℕ, 0 < ‖u (φ j)‖ := by
        intro j
        have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        exact lt_trans hpos (hφ_grow j)
      let v : ℕ → E := fun j => (‖u (φ j)‖⁻¹ : ℝ) • u (φ j)
      have hv_norm : ∀ j : ℕ, ‖v j‖ = 1 := by
        intro j
        have hp : 0 < ‖u (φ j)‖ := hnorm_pos j
        simp [v, norm_smul, inv_mul_cancel₀ (ne_of_gt hp)]
      have hv_dist : ∀ j : ℕ, ∀ k ∈ K, (1 / 2 : ℝ) ≤ ‖v j - k‖ := by
        intro j k hk
        have hp : 0 < ‖u (φ j)‖ := hnorm_pos j
        have hsk : ‖u (φ j)‖ • k ∈ K := K.smul_mem ‖u (φ j)‖ hk
        have hmin := hu_min (φ j) (‖u (φ j)‖ • k) hsk
        have hscale : u (φ j) - ‖u (φ j)‖ • k = ‖u (φ j)‖ • (v j - k) := by
          simp [v, smul_sub, smul_smul, mul_inv_cancel₀ (ne_of_gt hp)]
        rw [hscale, norm_smul, Real.norm_of_nonneg (le_of_lt hp)] at hmin
        nlinarith
      have hinv_tendsto : Filter.Tendsto (fun j : ℕ => ‖u (φ j)‖⁻¹) Filter.atTop (nhds (0 : ℝ)) := by
        refine squeeze_zero (fun j => inv_nonneg.mpr (le_of_lt (hnorm_pos j))) ?_
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        intro j
        have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have h2 : (j : ℝ) + 1 ≤ ‖u (φ j)‖ := by
          have := le_of_lt (hφ_grow j)
          simpa [Nat.cast_add, Nat.cast_one] using this
        rw [one_div]
        exact inv_anti₀ h1 h2
      have hSv_tendsto : Filter.Tendsto (fun j : ℕ => S (v j)) Filter.atTop (nhds (0 : E)) := by
        have h1 : Filter.Tendsto (fun j : ℕ => (‖u (φ j)‖⁻¹ : ℝ) • yseq (φ j))
            Filter.atTop (nhds ((0 : ℝ) • y)) :=
          hinv_tendsto.smul (hy_tendsto.comp hφ_strict.tendsto_atTop)
        simpa [v, map_smul, huS] using h1
      obtain ⟨C, hC, hC'⟩ := hT.image_closedBall_subset_compact (1 : ℝ)
      have hTv_mem : ∀ j : ℕ, T (v j) ∈ C := by
        intro j
        refine hC' ⟨v j, ?_, rfl⟩
        simp [Metric.mem_closedBall, dist_zero_right, hv_norm j]
      obtain ⟨w, _, ψ, hψ_strict, hw_tendsto⟩ := hC.tendsto_subseq hTv_mem
      have hv_tendsto : Filter.Tendsto (fun m : ℕ => v (ψ m)) Filter.atTop (nhds w) := by
        have hEq : ∀ m : ℕ, v (ψ m) = S (v (ψ m)) + T (v (ψ m)) := by
          intro m
          simp [S]
        have hsum : Filter.Tendsto (fun m : ℕ => S (v (ψ m)) + T (v (ψ m)))
            Filter.atTop (nhds w) := by
          simpa using (hSv_tendsto.comp hψ_strict.tendsto_atTop).add hw_tendsto
        exact hsum.congr (fun m => (hEq m).symm)
      have hw_ker : w ∈ K := by
        have h1 : Filter.Tendsto (fun m : ℕ => S (v (ψ m))) Filter.atTop (nhds (S w)) :=
          S.continuous.continuousAt.tendsto.comp hv_tendsto
        have h2 : Filter.Tendsto (fun m : ℕ => S (v (ψ m))) Filter.atTop (nhds (0 : E)) :=
          hSv_tendsto.comp hψ_strict.tendsto_atTop
        have hSw : S w = 0 := tendsto_nhds_unique h1 h2
        simpa [K] using hSw
      have hdiff_tendsto : Filter.Tendsto (fun m : ℕ => ‖v (ψ m) - w‖) Filter.atTop (nhds (0 : ℝ)) := by
        have hsub : Filter.Tendsto (fun m : ℕ => v (ψ m) - w) Filter.atTop (nhds (w - w)) :=
          hv_tendsto.sub tendsto_const_nhds
        simpa using hsub.norm
      have hge : (1 / 2 : ℝ) ≤ 0 :=
        ge_of_tendsto' hdiff_tendsto (fun m => hv_dist (ψ m) w hw_ker)
      linarith
    obtain ⟨R, hR⟩ := hu_bdd
    obtain ⟨C, hC, hC'⟩ := hT.image_closedBall_subset_compact R
    have hTu_mem : ∀ n : ℕ, T (u n) ∈ C := by
      intro n
      refine hC' ⟨u n, ?_, rfl⟩
      simp [Metric.mem_closedBall, dist_zero_right, hR n]
    obtain ⟨z, _, ψ, hψ_strict, hz_tendsto⟩ := hC.tendsto_subseq hTu_mem
    have hu_tendsto : Filter.Tendsto (fun m : ℕ => u (ψ m)) Filter.atTop (nhds (y + z)) := by
      have hEq : ∀ m : ℕ, u (ψ m) = yseq (ψ m) + T (u (ψ m)) := by
        intro m
        have h1 : S (u (ψ m)) = yseq (ψ m) := huS (ψ m)
        simp [S] at h1
        rw [← h1]
        abel
      have hsum : Filter.Tendsto (fun m : ℕ => yseq (ψ m) + T (u (ψ m)))
          Filter.atTop (nhds (y + z)) :=
        (hy_tendsto.comp hψ_strict.tendsto_atTop).add hz_tendsto
      exact hsum.congr (fun m => (hEq m).symm)
    have hS_yz : S (y + z) = y := by
      have h1 : Filter.Tendsto (fun m : ℕ => S (u (ψ m))) Filter.atTop (nhds (S (y + z))) :=
        S.continuous.continuousAt.tendsto.comp hu_tendsto
      have h2 : Filter.Tendsto (fun m : ℕ => S (u (ψ m))) Filter.atTop (nhds y) := by
        exact (hy_tendsto.comp hψ_strict.tendsto_atTop).congr (fun m => (huS (ψ m)).symm)
      exact tendsto_nhds_unique h1 h2
    exact ⟨y + z, hS_yz⟩
  exact ⟨hK_fin, hS_closed⟩
