import Mathlib.Analysis.Complex.LocallyUniformLimit

open Complex Filter Metric Set Topology

namespace GasBlaschkeBoundedHolomorphicAux

noncomputable def a (k : ℕ) : ℝ := 1 - ((2 : ℝ)⁻¹) ^ (k + 1)

lemma a_pos (k : ℕ) : 0 < a k := by
  have hpow : ((2 : ℝ)⁻¹) ^ (k + 1) ≤ (2 : ℝ)⁻¹ := by
    have hle : (2 : ℝ)⁻¹ ≤ 1 := by norm_num
    have hnonneg : (0 : ℝ) ≤ (2 : ℝ)⁻¹ := by norm_num
    simpa using pow_le_pow_of_le_one hnonneg hle (Nat.succ_pos k)
  unfold a
  linarith

lemma a_lt_one (k : ℕ) : a k < 1 := by
  have hpow : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ (k + 1) := by positivity
  unfold a
  linarith

lemma one_sub_a (k : ℕ) : 1 - a k = ((2 : ℝ)⁻¹) ^ (k + 1) := by
  unfold a
  ring

lemma a_strictMono : StrictMono a := by
  intro i j hij
  unfold a
  have h : ((2 : ℝ)⁻¹) ^ (j + 1) < ((2 : ℝ)⁻¹) ^ (i + 1) :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

noncomputable def b (k : ℕ) (z : ℂ) : ℂ := ((a k : ℂ) - z) / (1 - (a k : ℂ) * z)

lemma denom_norm_ge (k : ℕ) {z : ℂ} (_hz : ‖z‖ < 1) : 1 - ‖z‖ ≤ ‖1 - (a k : ℂ) * z‖ := by
  have ha0 : 0 ≤ a k := (a_pos k).le
  have ha1 : a k ≤ 1 := (a_lt_one k).le
  have hmul : ‖(a k : ℂ) * z‖ ≤ ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0]
    exact mul_le_of_le_one_left (norm_nonneg z) ha1
  have htri : ‖(1 : ℂ)‖ - ‖(a k : ℂ) * z‖ ≤ ‖1 - (a k : ℂ) * z‖ := norm_sub_norm_le 1 ((a k : ℂ) * z)
  simp only [norm_one] at htri
  linarith

lemma denom_ne_zero (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) : 1 - (a k : ℂ) * z ≠ 0 := by
  have hpos : 0 < ‖1 - (a k : ℂ) * z‖ := by linarith [denom_norm_ge k hz]
  exact norm_ne_zero_iff.mp hpos.ne'

lemma norm_b_le_one (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) : ‖b k z‖ ≤ 1 := by
  have hden : 0 < ‖1 - (a k : ℂ) * z‖ := by linarith [denom_norm_ge k hz]
  unfold b
  rw [norm_div, div_le_one hden]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  have ha1 : a k ^ 2 ≤ 1 := by
    have ha0 : 0 ≤ a k := (a_pos k).le
    have hale : a k ≤ 1 := (a_lt_one k).le
    nlinarith
  have hz1 : Complex.normSq z ≤ 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg z]
  have hid : Complex.normSq (1 - (a k : ℂ) * z) - Complex.normSq ((a k : ℂ) - z) =
      (1 - a k ^ 2) * (1 - Complex.normSq z) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hnonneg : 0 ≤ (1 - a k ^ 2) * (1 - Complex.normSq z) :=
    mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hz1)
  linarith

lemma norm_b_sub_one (k : ℕ) {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖b k z - 1‖ ≤ (2 / (1 - r)) * ((2 : ℝ)⁻¹) ^ (k + 1) := by
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz hr
  have hne : 1 - (a k : ℂ) * z ≠ 0 := denom_ne_zero k hz1
  have heq : b k z - 1 = (-((1 - a k : ℝ) : ℂ) * (1 + z)) / (1 - (a k : ℂ) * z) := by
    unfold b
    rw [div_sub_one hne]
    push_cast
    ring
  rw [heq, norm_div, norm_mul, norm_neg, Complex.norm_real]
  have h1a : ‖1 - a k‖ = ((2 : ℝ)⁻¹) ^ (k + 1) := by
    rw [one_sub_a k, Real.norm_of_nonneg (by positivity)]
  have h1z : ‖1 + z‖ ≤ 2 := by
    calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le 1 z
      _ = 1 + ‖z‖ := by simp
      _ ≤ 2 := by linarith
  have hden_ge : 1 - r ≤ ‖1 - (a k : ℂ) * z‖ := by
    have h1 := denom_norm_ge k hz1
    linarith
  have hden_pos : 0 < 1 - r := by linarith
  have hnum_le : ‖1 - a k‖ * ‖1 + z‖ ≤ ((2 : ℝ)⁻¹) ^ (k + 1) * 2 := by
    rw [h1a]
    exact mul_le_mul_of_nonneg_left h1z (by positivity)
  calc ‖1 - a k‖ * ‖1 + z‖ / ‖1 - (a k : ℂ) * z‖
      ≤ (((2 : ℝ)⁻¹) ^ (k + 1) * 2) / ‖1 - (a k : ℂ) * z‖ :=
        div_le_div_of_nonneg_right hnum_le (norm_nonneg _)
    _ ≤ (((2 : ℝ)⁻¹) ^ (k + 1) * 2) / (1 - r) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
    _ = (2 / (1 - r)) * ((2 : ℝ)⁻¹) ^ (k + 1) := by ring

noncomputable def P (N n : ℕ) (z : ℂ) : ℂ := ∏ j ∈ Finset.range n, b (N + j) z

lemma norm_P_le_one (N n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) : ‖P N n z‖ ≤ 1 := by
  induction n with
  | zero => simp [P]
  | succ m ih =>
    rw [P, Finset.prod_range_succ, norm_mul]
    calc ‖P N m z‖ * ‖b (N + m) z‖ ≤ 1 * 1 :=
          mul_le_mul ih (norm_b_le_one (N + m) hz) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

lemma P_succ_sub (N n : ℕ) (z : ℂ) : P N (n + 1) z - P N n z = P N n z * (b (N + n) z - 1) := by
  unfold P
  rw [Finset.prod_range_succ]
  ring

lemma norm_P_succ_sub_le (N n : ℕ) {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖P N (n + 1) z - P N n z‖ ≤ (2 / (1 - r)) * ((2 : ℝ)⁻¹) ^ (n + 1) := by
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz hr
  rw [P_succ_sub, norm_mul]
  have hP : ‖P N n z‖ ≤ 1 := norm_P_le_one N n hz1
  have hb : ‖b (N + n) z - 1‖ ≤ (2 / (1 - r)) * ((2 : ℝ)⁻¹) ^ (N + n + 1) :=
    norm_b_sub_one (N + n) hr hz
  have hpow : ((2 : ℝ)⁻¹) ^ (N + n + 1) ≤ ((2 : ℝ)⁻¹) ^ (n + 1) := by
    have hle : (2 : ℝ)⁻¹ ≤ 1 := by norm_num
    have hnonneg : (0 : ℝ) ≤ (2 : ℝ)⁻¹ := by norm_num
    exact pow_le_pow_of_le_one hnonneg hle (by omega)
  have hrpos : 0 ≤ 2 / (1 - r) := by
    have : 0 < 1 - r := by linarith
    positivity
  calc ‖P N n z‖ * ‖b (N + n) z - 1‖
      ≤ 1 * ‖b (N + n) z - 1‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
    _ = ‖b (N + n) z - 1‖ := one_mul _
    _ ≤ (2 / (1 - r)) * ((2 : ℝ)⁻¹) ^ (N + n + 1) := hb
    _ ≤ (2 / (1 - r)) * ((2 : ℝ)⁻¹) ^ (n + 1) := mul_le_mul_of_nonneg_left hpow hrpos

lemma P_differentiableOn (N n : ℕ) : DifferentiableOn ℂ (P N n) (Metric.ball (0 : ℂ) 1) := by
  induction n with
  | zero =>
    exact (differentiableOn_const (1 : ℂ)).congr (fun z _ => by simp [P])
  | succ m ih =>
    have hEq : P N (m + 1) = fun z => P N m z * b (N + m) z := by
      ext z
      simp [P, Finset.prod_range_succ]
    rw [hEq]
    refine ih.mul ?_
    unfold b
    have hb_num : DifferentiableOn ℂ (fun z : ℂ => (a (N + m) : ℂ) - z) (Metric.ball (0 : ℂ) 1) :=
      (differentiableOn_const (a (N + m) : ℂ)).sub differentiableOn_id
    have hb_den : DifferentiableOn ℂ (fun z : ℂ => 1 - (a (N + m) : ℂ) * z) (Metric.ball (0 : ℂ) 1) :=
      (differentiableOn_const (1 : ℂ)).sub ((differentiableOn_const (a (N + m) : ℂ)).mul differentiableOn_id)
    exact hb_num.div hb_den (fun z hz => denom_ne_zero (N + m) (by simpa [Metric.mem_ball, dist_zero_right] using hz))

noncomputable def f (N : ℕ) (z : ℂ) : ℂ := 1 + ∑' n : ℕ, (P N (n + 1) z - P N n z)

lemma summable_bound {r : ℝ} (_hr : r < 1) :
    Summable (fun n : ℕ => (2 / (1 - r)) * ((2 : ℝ)⁻¹) ^ (n + 1)) := by
  have hgeom : Summable (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hshift : Summable (fun n : ℕ => ((2 : ℝ)⁻¹) ^ (n + 1)) := by
    simpa [pow_succ] using hgeom.mul_right (2 : ℝ)⁻¹
  exact hshift.mul_left (2 / (1 - r))

lemma tendsto_P_f (N : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Tendsto (fun n : ℕ => P N n z) atTop (nhds (f N z)) := by
  have hzn : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hs : Summable (fun n : ℕ => P N (n + 1) z - P N n z) :=
    Summable.of_norm_bounded (summable_bound hzn) (fun n => norm_P_succ_sub_le N n hzn le_rfl)
  have hsum : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, (P N (j + 1) z - P N j z)) atTop
      (nhds (∑' n : ℕ, (P N (n + 1) z - P N n z))) := hs.hasSum.tendsto_sum_nat
  have htel : ∀ n : ℕ, P N n z = 1 + ∑ j ∈ Finset.range n, (P N (j + 1) z - P N j z) := by
    intro n
    rw [Finset.sum_range_sub (fun j => P N j z) n]
    have h0 : P N 0 z = 1 := by simp [P]
    rw [h0]
    ring
  have h1 : Tendsto (fun n : ℕ => 1 + ∑ j ∈ Finset.range n, (P N (j + 1) z - P N j z)) atTop (nhds (f N z)) :=
    tendsto_const_nhds.add hsum
  simpa only [← htel] using h1

lemma f_differentiableOn (N : ℕ) : DifferentiableOn ℂ (f N) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hzn : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  set r : ℝ := (‖z‖ + 1) / 2
  have hzr : z ∈ Metric.ball (0 : ℂ) r := by
    simp only [Metric.mem_ball, dist_zero_right]
    dsimp only [r]
    linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hsub : Metric.ball (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr1.le
  have hdiff_terms : ∀ n : ℕ, DifferentiableOn ℂ (fun w => P N (n + 1) w - P N n w) (Metric.ball (0 : ℂ) r) :=
    fun n => ((P_differentiableOn N (n + 1)).mono hsub).sub ((P_differentiableOn N n).mono hsub)
  have htsum_diff : DifferentiableOn ℂ (fun w => ∑' n : ℕ, (P N (n + 1) w - P N n w)) (Metric.ball (0 : ℂ) r) :=
    Complex.differentiableOn_tsum_of_summable_norm (summable_bound hr1) hdiff_terms Metric.isOpen_ball
      (fun n w hw => norm_P_succ_sub_le N n hr1 (show ‖w‖ < r by simpa [Metric.mem_ball, dist_zero_right] using hw).le)
  have hf_r : DifferentiableOn ℂ (f N) (Metric.ball (0 : ℂ) r) :=
    (differentiableOn_const 1).add htsum_diff
  exact (hf_r.differentiableAt (Metric.isOpen_ball.mem_nhds hzr)).differentiableWithinAt

lemma f_norm_le_one (N : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖f N z‖ ≤ 1 := by
  have hzn : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  exact le_of_tendsto (tendsto_P_f N hz).norm (Eventually.of_forall (fun n => norm_P_le_one N n hzn))

lemma f_zero_of_le (N k : ℕ) (hk : N ≤ k) : f N ((a k : ℝ) : ℂ) = 0 := by
  have ha_ball : ((a k : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (a_pos k).le]
    exact a_lt_one k
  have hP0 : ∀ n : ℕ, k - N + 1 ≤ n → P N n ((a k : ℝ) : ℂ) = 0 := by
    intro n hn
    unfold P
    refine Finset.prod_eq_zero (i := k - N) (Finset.mem_range.mpr (by omega)) ?_
    have hidx : N + (k - N) = k := by omega
    rw [hidx]
    simp [b]
  have hlim0 : Tendsto (fun n : ℕ => P N n ((a k : ℝ) : ℂ)) atTop (nhds 0) :=
    tendsto_atTop_of_eventually_const hP0
  exact tendsto_nhds_unique (tendsto_P_f N ha_ball) hlim0

private lemma one_sub_sum_le_prod (t : ℕ → ℝ) (n : ℕ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) :
    1 - ∑ i ∈ Finset.range n, t i ≤ ∏ i ∈ Finset.range n, (1 - t i) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have htm0 : 0 ≤ t m := (ht m).1
    have htm1 : t m ≤ 1 := (ht m).2
    have h1 : 0 ≤ 1 - t m := by linarith
    have hS_nonneg : 0 ≤ ∑ i ∈ Finset.range m, t i := Finset.sum_nonneg (fun i _ => (ht i).1)
    calc 1 - (∑ i ∈ Finset.range m, t i + t m)
        ≤ (1 - ∑ i ∈ Finset.range m, t i) * (1 - t m) := by nlinarith [hS_nonneg, htm0]
      _ ≤ (∏ i ∈ Finset.range m, (1 - t i)) * (1 - t m) := mul_le_mul_of_nonneg_right ih h1

lemma f_ne_zero_of_lt (N k : ℕ) (hk : k < N) : f N ((a k : ℝ) : ℂ) ≠ 0 := by
  have hak0 : 0 < a k := a_pos k
  have hak1 : a k < 1 := a_lt_one k
  have ha_ball : ((a k : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hak0.le]
    exact hak1
  let c (m : ℕ) : ℝ := (a m - a k) / (1 - a m * a k)
  have hc_eq : ∀ m : ℕ, b m ((a k : ℝ) : ℂ) = ((c m : ℝ) : ℂ) := by
    intro m
    unfold b c
    push_cast
    rfl
  have hc_pos : ∀ m : ℕ, N ≤ m → 0 < c m := by
    intro m hm
    have hlt : a k < a m := a_strictMono (by omega)
    have hden : 0 < 1 - a m * a k := by nlinarith [a_pos m, a_lt_one m]
    exact div_pos (by linarith) hden
  have hc_lt_one : ∀ m : ℕ, N ≤ m → c m < 1 := by
    intro m hm
    have ham1 : a m < 1 := a_lt_one m
    have hden : 0 < 1 - a m * a k := by nlinarith [a_pos m, ham1]
    rw [div_lt_one hden]
    nlinarith [a_pos m, ham1]
  have h1c_bound : ∀ m : ℕ, N ≤ m → 1 - c m ≤ (2 / (1 - a k)) * ((2 : ℝ)⁻¹) ^ (m + 1) := by
    intro m hm
    have ham1 : a m < 1 := a_lt_one m
    have hden_ge : 1 - a k ≤ 1 - a m * a k := by nlinarith [a_pos m, ham1]
    have hden_pos : 0 < 1 - a m * a k := by linarith
    have heq : 1 - c m = (1 - a m) * (1 + a k) / (1 - a m * a k) := by
      dsimp only [c]
      rw [one_sub_div hden_pos.ne']
      ring
    rw [heq, one_sub_a m]
    have hnum : ((2 : ℝ)⁻¹) ^ (m + 1) * (1 + a k) ≤ ((2 : ℝ)⁻¹) ^ (m + 1) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc ((2 : ℝ)⁻¹) ^ (m + 1) * (1 + a k) / (1 - a m * a k)
        ≤ ((2 : ℝ)⁻¹) ^ (m + 1) * 2 / (1 - a m * a k) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
      _ ≤ ((2 : ℝ)⁻¹) ^ (m + 1) * 2 / (1 - a k) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hden_ge
      _ = (2 / (1 - a k)) * ((2 : ℝ)⁻¹) ^ (m + 1) := by ring
  have hCpos : 0 < 2 / (1 - a k) := by
    have : 0 < 1 - a k := by linarith
    positivity
  obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (1 - a k) / 4 by linarith) (show (2 : ℝ)⁻¹ < 1 by norm_num)
  set K₀ : ℕ := max M₀ N
  have hK₀_tail : (2 / (1 - a k)) * ((2 : ℝ)⁻¹) ^ K₀ ≤ 1 / 2 := by
    have hpow : ((2 : ℝ)⁻¹) ^ K₀ ≤ ((2 : ℝ)⁻¹) ^ M₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
    have h1 : (2 / (1 - a k)) * ((2 : ℝ)⁻¹) ^ K₀ ≤ (2 / (1 - a k)) * ((2 : ℝ)⁻¹) ^ M₀ :=
      mul_le_mul_of_nonneg_left hpow hCpos.le
    have h2 : (2 / (1 - a k)) * ((2 : ℝ)⁻¹) ^ M₀ < 1 / 2 := by
      have hne : 1 - a k ≠ 0 := by linarith
      calc (2 / (1 - a k)) * ((2 : ℝ)⁻¹) ^ M₀
          < (2 / (1 - a k)) * ((1 - a k) / 4) := mul_lt_mul_of_pos_left hM₀ hCpos
        _ = 1 / 2 := by field_simp; ring
    linarith
  set pref : ℝ := ∏ j ∈ Finset.range (K₀ - N), c (N + j)
  have hpref_pos : 0 < pref :=
    Finset.prod_pos (fun j _ => hc_pos (N + j) (by omega))
  have hP_re : ∀ n : ℕ, (P N n ((a k : ℝ) : ℂ)).re = ∏ j ∈ Finset.range n, c (N + j) := by
    intro n
    have h1 : P N n ((a k : ℝ) : ℂ) = ((∏ j ∈ Finset.range n, c (N + j) : ℝ) : ℂ) := by
      unfold P
      push_cast
      refine Finset.prod_congr rfl (fun j _ => hc_eq (N + j))
    rw [h1, Complex.ofReal_re]
  have hP_ge : ∀ n : ℕ, K₀ - N ≤ n → pref / 2 ≤ (P N n ((a k : ℝ) : ℂ)).re := by
    intro n hn
    rw [hP_re n]
    have hsplit : ∏ j ∈ Finset.range n, c (N + j) =
        pref * ∏ j ∈ Finset.range (n - (K₀ - N)), c (N + (K₀ - N) + j) := by
      have hn_eq : n = (K₀ - N) + (n - (K₀ - N)) := by omega
      conv_lhs => rw [hn_eq, Finset.prod_range_add]
      congr 1
      refine Finset.prod_congr rfl (fun j _ => by ring_nf)
    rw [hsplit]
    let t : ℕ → ℝ := fun j => 1 - c (N + (K₀ - N) + j)
    have ht : ∀ j : ℕ, 0 ≤ t j ∧ t j ≤ 1 := by
      intro j
      have h1 := hc_pos (N + (K₀ - N) + j) (by omega)
      have h2 := hc_lt_one (N + (K₀ - N) + j) (by omega)
      exact ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
    have hprod_ge : 1 - ∑ j ∈ Finset.range (n - (K₀ - N)), t j ≤
        ∏ j ∈ Finset.range (n - (K₀ - N)), c (N + (K₀ - N) + j) := by
      have hsub := one_sub_sum_le_prod t (n - (K₀ - N)) ht
      convert hsub using 2 with j _
      dsimp only [t]
      ring
    have hsum_le : ∑ j ∈ Finset.range (n - (K₀ - N)), t j ≤ 1 / 2 := by
      have hterm : ∀ j : ℕ, t j ≤ (2 / (1 - a k)) * ((2 : ℝ)⁻¹) ^ (K₀ + j + 1) := by
        intro j
        have h1 := h1c_bound (N + (K₀ - N) + j) (by omega)
        have hidx : N + (K₀ - N) + j = K₀ + j := by omega
        dsimp only [t]
        simpa [hidx] using h1
      have hsum1 : ∑ j ∈ Finset.range (n - (K₀ - N)), t j ≤
          ∑ j ∈ Finset.range (n - (K₀ - N)), (2 / (1 - a k)) * ((2 : ℝ)⁻¹) ^ (K₀ + j + 1) :=
        Finset.sum_le_sum (fun j _ => hterm j)
      have hsum2 : ∑ j ∈ Finset.range (n - (K₀ - N)), (2 / (1 - a k)) * ((2 : ℝ)⁻¹) ^ (K₀ + j + 1) =
          (2 / (1 - a k)) * ((2 : ℝ)⁻¹) ^ K₀ * ∑ j ∈ Finset.range (n - (K₀ - N)), ((2 : ℝ)⁻¹) ^ (j + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [show K₀ + j + 1 = K₀ + (j + 1) by omega, pow_add]
        ring
      have hgeom_sum : ∑ j ∈ Finset.range (n - (K₀ - N)), ((2 : ℝ)⁻¹) ^ (j + 1) ≤ 1 := by
        have hmul : ∑ j ∈ Finset.range (n - (K₀ - N)), ((2 : ℝ)⁻¹) ^ (j + 1) =
            (2 : ℝ)⁻¹ * ∑ j ∈ Finset.range (n - (K₀ - N)), ((2 : ℝ)⁻¹) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by rw [pow_succ'])
        rw [hmul, geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
        have hpow_pos : 0 ≤ ((2 : ℝ)⁻¹) ^ (n - (K₀ - N)) := by positivity
        have hsimp : (2 : ℝ)⁻¹ * ((((2 : ℝ)⁻¹) ^ (n - (K₀ - N)) - 1) / ((2 : ℝ)⁻¹ - 1)) =
            1 - ((2 : ℝ)⁻¹) ^ (n - (K₀ - N)) := by ring
        rw [hsimp]
        linarith
      have hprod_le : (2 / (1 - a k)) * ((2 : ℝ)⁻¹) ^ K₀ *
          ∑ j ∈ Finset.range (n - (K₀ - N)), ((2 : ℝ)⁻¹) ^ (j + 1) ≤
          (2 / (1 - a k)) * ((2 : ℝ)⁻¹) ^ K₀ * 1 :=
        mul_le_mul_of_nonneg_left hgeom_sum (mul_nonneg hCpos.le (by positivity))
      linarith
    have htail_half : 1 / 2 ≤ ∏ j ∈ Finset.range (n - (K₀ - N)), c (N + (K₀ - N) + j) := by linarith
    calc pref / 2 = pref * (1 / 2) := by ring
      _ ≤ pref * ∏ j ∈ Finset.range (n - (K₀ - N)), c (N + (K₀ - N) + j) :=
          mul_le_mul_of_nonneg_left htail_half hpref_pos.le
  have hlim_re : Tendsto (fun n : ℕ => (P N n ((a k : ℝ) : ℂ)).re) atTop (nhds (f N ((a k : ℝ) : ℂ)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (tendsto_P_f N ha_ball)
  have hf_re_ge : pref / 2 ≤ (f N ((a k : ℝ) : ℂ)).re :=
    ge_of_tendsto hlim_re (eventually_atTop.mpr ⟨K₀ - N, hP_ge⟩)
  intro h0
  rw [h0, Complex.zero_re] at hf_re_ge
  linarith

end GasBlaschkeBoundedHolomorphicAux

theorem Conjectures.Goldbach.GasBlaschkeBoundedHolomorphic : (∀ N : ℕ, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧ (∀ k : ℕ, N ≤ k → f ((1 - ((2 : ℝ)⁻¹) ^ (k + 1) : ℝ) : ℂ) = 0) ∧ (∀ k : ℕ, k < N → f ((1 - ((2 : ℝ)⁻¹) ^ (k + 1) : ℝ) : ℂ) ≠ 0)) := by
  intro N
  refine ⟨GasBlaschkeBoundedHolomorphicAux.f N,
    GasBlaschkeBoundedHolomorphicAux.f_differentiableOn N,
    fun z hz => GasBlaschkeBoundedHolomorphicAux.f_norm_le_one N hz,
    fun k hk => GasBlaschkeBoundedHolomorphicAux.f_zero_of_le N k hk,
    fun k hk => GasBlaschkeBoundedHolomorphicAux.f_ne_zero_of_lt N k hk⟩
