import Mathlib

theorem Conjectures.Goldbach.GasVanishingChainNonnoetherian : (∀ (S : Subring (PowerSeries ℂ)), (∀ f : PowerSeries ℂ, f ∈ S ↔ ∃ (C : ℝ) (k : ℕ), ∀ m : ℕ, ‖PowerSeries.coeff m f‖ ≤ C * ((m : ℝ) + 1) ^ k) → ∀ (z : ℕ → ℂ), (∀ k : ℕ, ‖z k‖ < 1) → ∀ (b : ℕ → S), (∀ N k : ℕ, (N ≤ k → (∑' m : ℕ, PowerSeries.coeff m (b N : PowerSeries ℂ) * (z k) ^ m) = 0) ∧ (k < N → (∑' m : ℕ, PowerSeries.coeff m (b N : PowerSeries ℂ) * (z k) ^ m) ≠ 0)) → ¬ IsNoetherianRing S) := by
  intro S hS z hz b hb hnoeth
  have hsummable_norm : ∀ (f : S) (w : ℂ), ‖w‖ < 1 →
      Summable (fun m : ℕ => ‖PowerSeries.coeff m (f : PowerSeries ℂ) * w ^ m‖) := by
    intro f w hw
    obtain ⟨C, k, hC⟩ := (hS f.1).mp f.2
    have hpoly : Summable (fun m : ℕ => ((m : ℝ) + 1) ^ k * ‖w‖ ^ m) := by
      by_cases hw0 : ‖w‖ = 0
      · refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
        have hm0 : m ≠ 0 := by simpa using hm
        simp [hw0, zero_pow hm0]
      · have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
        have hgeom : Summable (fun m : ℕ => (m : ℝ) ^ k * ‖w‖ ^ m) :=
          summable_pow_mul_geometric_of_norm_lt_one k (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w)] using hw)
        have hshift : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ k * ‖w‖ ^ (m + 1)) :=
          hgeom.comp_injective Nat.succ_injective
        have hdiv : Summable (fun m : ℕ => ‖w‖⁻¹ * (((m + 1 : ℕ) : ℝ) ^ k * ‖w‖ ^ (m + 1))) :=
          hshift.mul_left ‖w‖⁻¹
        refine hdiv.congr fun m => ?_
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        field_simp [hw0]
    refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) (hpoly.mul_left (max C 0))
    rw [norm_mul, norm_pow]
    have h1 : ‖PowerSeries.coeff m (f : PowerSeries ℂ)‖ ≤ max C 0 * ((m : ℝ) + 1) ^ k := by
      refine le_trans (hC m) ?_
      exact mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (by positivity) k)
    calc ‖PowerSeries.coeff m (f : PowerSeries ℂ)‖ * ‖w‖ ^ m
        ≤ (max C 0 * ((m : ℝ) + 1) ^ k) * ‖w‖ ^ m :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg w) m)
      _ = max C 0 * (((m : ℝ) + 1) ^ k * ‖w‖ ^ m) := by ring
  let ev : ℂ → S → ℂ := fun w f => ∑' m : ℕ, PowerSeries.coeff m (f : PowerSeries ℂ) * w ^ m
  have hev_zero : ∀ w : ℂ, ev w 0 = 0 := by
    intro w
    simp [ev]
  have hev_add : ∀ (w : ℂ), ‖w‖ < 1 → ∀ (f g : S), ev w (f + g) = ev w f + ev w g := by
    intro w hw f g
    simp only [ev, Subring.coe_add, map_add, add_mul]
    exact Summable.tsum_add (hsummable_norm f w hw).of_norm (hsummable_norm g w hw).of_norm
  have hev_mul : ∀ (w : ℂ), ‖w‖ < 1 → ∀ (f g : S), ev w (f * g) = ev w f * ev w g := by
    intro w hw f g
    symm
    have hmul := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (hsummable_norm f w hw) (hsummable_norm g w hw)
    rw [hmul]
    refine tsum_congr fun m => ?_
    simp only [Subring.coe_mul, PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    have hkl_sum : kl.1 + kl.2 = m := by simpa using hkl
    rw [← hkl_sum, pow_add]
    ring
  have hev_one : ∀ w : ℂ, ev w 1 = 1 := by
    intro w
    have h1 : (fun m : ℕ => PowerSeries.coeff m (1 : PowerSeries ℂ) * w ^ m) =
        fun m : ℕ => if m = 0 then (1 : ℂ) else 0 := by
      ext m
      cases m with
      | zero => simp
      | succ n => simp [PowerSeries.coeff_one]
    change ∑' m : ℕ, PowerSeries.coeff m (1 : PowerSeries ℂ) * w ^ m = 1
    rw [h1, tsum_ite_eq]
  let evHom : ∀ (w : ℂ), ‖w‖ < 1 → S →+* ℂ := fun w hw =>
    { toFun := ev w
      map_one' := hev_one w
      map_mul' := hev_mul w hw
      map_zero' := hev_zero w
      map_add' := hev_add w hw }
  let I : ℕ → Ideal S := fun N =>
    ⨅ (k : ℕ) (_ : N ≤ k), RingHom.ker (evHom (z k) (hz k))
  have hmem_I : ∀ (N : ℕ) (f : S), f ∈ I N ↔ ∀ k : ℕ, N ≤ k → ev (z k) f = 0 := by
    intro N f
    simp [I, RingHom.mem_ker, evHom]
  have hstrict : ∀ N : ℕ, I N < I (N + 1) := by
    intro N
    refine lt_of_le_of_ne ?_ ?_
    · intro f hf
      rw [hmem_I] at hf ⊢
      intro k hk
      exact hf k (Nat.le_of_succ_le hk)
    · intro heq
      have hmem : b (N + 1) ∈ I (N + 1) := (hmem_I (N + 1) (b (N + 1))).mpr fun k hk => (hb (N + 1) k).1 hk
      rw [← heq, hmem_I] at hmem
      exact (hb (N + 1) N).2 (Nat.lt_succ_self N) (hmem N le_rfl)
  have hwf : WellFounded ((· > ·) : Ideal S → Ideal S → Prop) := wellFounded_gt
  have hne : (Set.range I).Nonempty := ⟨I 0, 0, rfl⟩
  obtain ⟨n, hn⟩ := hwf.min_mem (Set.range I) hne
  have hlt : I n < I (n + 1) := hstrict n
  rw [hn] at hlt
  exact hwf.not_lt_min (Set.range I) ⟨n + 1, rfl⟩ hlt
