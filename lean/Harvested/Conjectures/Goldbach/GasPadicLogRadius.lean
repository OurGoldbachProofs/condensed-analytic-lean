import Mathlib

open Filter
open scoped Topology

private lemma sb121_natCast_norm_ge_inv (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : 0 < m) :
    ((m : ℝ))⁻¹ ≤ ‖(m : ℚ_[p])‖ := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hdvd : p ∣ m
    · rcases hdvd with ⟨m', rfl⟩
      have hm' : 0 < m' := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
      have hlt : m' < p * m' := by
        have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
        nlinarith
      have ihm := ih m' hlt hm'
      push_cast
      rw [mul_inv, norm_mul, Padic.norm_p]
      exact mul_le_mul_of_nonneg_left ihm (by positivity)
    · have hcop : p.Coprime m := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hdvd
      rw [Padic.norm_natCast_eq_one_iff.mpr hcop]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      exact inv_le_one_of_one_le₀ hm1

private lemma sb121_term_norm (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) (n : ℕ) :
    ‖(-1 : ℚ_[p]) ^ n * x ^ (n + 1) / ((n + 1 : ℕ) : ℚ_[p])‖
      = ‖x‖ ^ (n + 1) / ‖((n + 1 : ℕ) : ℚ_[p])‖ := by
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]

theorem Conjectures.Goldbach.GasPadicLogRadius :
    (∀ (p : ℕ) [Fact p.Prime] (x : ℚ_[p]),
      Summable (fun n : ℕ => (-1 : ℚ_[p]) ^ n * x ^ (n + 1) / ((n + 1 : ℕ) : ℚ_[p])) ↔ ‖x‖ < 1) := by
  intro p hp x
  refine ⟨?_, ?_⟩
  · intro hsum
    by_contra hx
    push_neg at hx
    have hpne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    have hinj : Function.Injective (fun k : ℕ => p * k) := fun a b hab =>
      Nat.mul_left_cancel (Nat.pos_of_ne_zero hpne) hab
    have hsub : Summable (fun k : ℕ =>
        (-1 : ℚ_[p]) ^ (p * k) * x ^ (p * k + 1) / ((p * k + 1 : ℕ) : ℚ_[p])) :=
      hsum.comp_injective hinj
    have ht := hsub.tendsto_atTop_zero
    have hnd : ∀ k : ℕ, ¬ p ∣ p * k + 1 := by
      intro k hd
      exact (Fact.out : p.Prime).not_dvd_one
        ((Nat.dvd_add_right (dvd_mul_right p k)).mp hd)
    have hnorm : ∀ k : ℕ,
        ‖(-1 : ℚ_[p]) ^ (p * k) * x ^ (p * k + 1) / ((p * k + 1 : ℕ) : ℚ_[p])‖
          = ‖x‖ ^ (p * k + 1) := by
      intro k
      rw [sb121_term_norm]
      have hcop : p.Coprime (p * k + 1) :=
        (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (hnd k)
      rw [Padic.norm_natCast_eq_one_iff.mpr hcop, div_one]
    have hge : ∀ k : ℕ,
        (1 : ℝ) ≤ ‖(-1 : ℚ_[p]) ^ (p * k) * x ^ (p * k + 1) / ((p * k + 1 : ℕ) : ℚ_[p])‖ := by
      intro k
      rw [hnorm k]
      exact one_le_pow₀ hx
    have hlim : Tendsto (fun k : ℕ =>
        ‖(-1 : ℚ_[p]) ^ (p * k) * x ^ (p * k + 1) / ((p * k + 1 : ℕ) : ℚ_[p])‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp ht
    have hev : ∀ᶠ k : ℕ in atTop,
        ‖(-1 : ℚ_[p]) ^ (p * k) * x ^ (p * k + 1) / ((p * k + 1 : ℕ) : ℚ_[p])‖ < 1 := by
      filter_upwards [hlim.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with k hk
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hk
    obtain ⟨k, hk1, hk2⟩ := (hev.and (Eventually.of_forall hge)).exists
    linarith
  · intro hx
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hxabs : ‖(‖x‖ : ℝ)‖ < 1 := by
      rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
    have hgeom : Summable (fun n : ℕ => ‖x‖ ^ n) :=
      summable_geometric_of_norm_lt_one hxabs
    have hngeom : Summable (fun n : ℕ => (n : ℝ) * ‖x‖ ^ n) := by
      have h := summable_norm_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := ‖x‖) hxabs
      convert h using 1
      funext n
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_one]
    have hg : Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖x‖ ^ (n + 1)) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) * ‖x‖ ^ n + ‖x‖ ^ n) := hngeom.add hgeom
      have h2 := h1.mul_left ‖x‖
      convert h2 using 1
      funext n
      rw [pow_succ]
      ring
    refine squeeze_zero (fun n => norm_nonneg _) ?_ hg.tendsto_atTop_zero
    intro n
    rw [sb121_term_norm]
    have hle := sb121_natCast_norm_ge_inv p (n + 1) (Nat.succ_pos n)
    have hmposR : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hnormpos : (0 : ℝ) < ‖((n + 1 : ℕ) : ℚ_[p])‖ :=
      norm_pos_iff.mpr (by exact_mod_cast (Nat.succ_ne_zero n))
    have hinv : (‖((n + 1 : ℕ) : ℚ_[p])‖)⁻¹ ≤ ((n + 1 : ℕ) : ℝ) :=
      (inv_le_comm₀ hnormpos hmposR).mpr hle
    calc ‖x‖ ^ (n + 1) / ‖((n + 1 : ℕ) : ℚ_[p])‖
        = ‖x‖ ^ (n + 1) * (‖((n + 1 : ℕ) : ℚ_[p])‖)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ ‖x‖ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = ((n : ℝ) + 1) * ‖x‖ ^ (n + 1) := by push_cast; ring
