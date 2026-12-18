import Mathlib

namespace Conjectures.Goldbach

open Filter

private abbrev Tempered (f : PowerSeries ℤ) : Prop :=
  ∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k

private noncomputable abbrev padicTerm (p : ℕ) [Fact p.Prime] (f : PowerSeries ℤ) (n : ℕ) : ℤ_[p] :=
  ((PowerSeries.coeff n f : ℤ) : ℤ_[p]) * (p : ℤ_[p]) ^ n

private lemma inv_p_nonneg (p : ℕ) : (0 : ℝ) ≤ (p : ℝ)⁻¹ :=
  inv_nonneg.mpr (Nat.cast_nonneg p)

private lemma inv_p_lt_one (p : ℕ) [Fact p.Prime] : (p : ℝ)⁻¹ < 1 := by
  have hp : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact inv_lt_one_of_one_lt₀ hp

private lemma summable_inv_p_pow (p : ℕ) [Fact p.Prime] :
    Summable (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) :=
  summable_geometric_of_lt_one (inv_p_nonneg p) (inv_p_lt_one p)

private lemma norm_intCast_mul_p_pow_le (p : ℕ) [Fact p.Prime] (a : ℤ) (n : ℕ) :
    ‖(a : ℤ_[p]) * (p : ℤ_[p]) ^ n‖ ≤ ((p : ℝ)⁻¹) ^ n := by
  calc
    ‖(a : ℤ_[p]) * (p : ℤ_[p]) ^ n‖
        ≤ ‖(a : ℤ_[p])‖ * ‖(p : ℤ_[p]) ^ n‖ := norm_mul_le _ _
    _ ≤ 1 * ‖(p : ℤ_[p]) ^ n‖ :=
      mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (norm_nonneg _)
    _ = ‖(p : ℤ_[p]) ^ n‖ := one_mul _
    _ ≤ ‖(p : ℤ_[p])‖ ^ n := norm_pow_le _ _
    _ = ((p : ℝ)⁻¹) ^ n := by rw [PadicInt.norm_p]

private lemma summable_intSeq_mul_p_pow (p : ℕ) [Fact p.Prime] (a : ℕ → ℤ) :
    Summable (fun n : ℕ => (a n : ℤ_[p]) * (p : ℤ_[p]) ^ n) :=
  Summable.of_norm_bounded (summable_inv_p_pow p) (fun n => norm_intCast_mul_p_pow_le p (a n) n)

private lemma evalSummable (p : ℕ) [Fact p.Prime] (f : PowerSeries ℤ) :
    Summable (padicTerm p f) :=
  summable_intSeq_mul_p_pow p (fun n => PowerSeries.coeff n f)

private lemma tendsto_of_norm_sub_le_inv_pow (p : ℕ) [Fact p.Prime]
    (s : ℕ → ℤ_[p]) (x : ℤ_[p]) (h : ∀ n : ℕ, ‖s n - x‖ ≤ ((p : ℝ)⁻¹) ^ n) :
    Tendsto s atTop (nhds x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) h
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_p_nonneg p) (inv_p_lt_one p))

private lemma surj_padic (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    ∃ f : PowerSeries ℤ, Tempered f ∧ (∑' n : ℕ, padicTerm p f n) = x := by
  let c : ℕ → ℕ := fun n => (x.appr (n + 1) - x.appr n) / p ^ n
  have hmul : ∀ n : ℕ, c n * p ^ n = x.appr (n + 1) - x.appr n := fun n =>
    Nat.div_mul_cancel (PadicInt.dvd_appr_sub_appr x n (n + 1) n.le_succ)
  have hlt : ∀ n : ℕ, c n < p := by
    intro n
    have h1 : c n * p ^ n < p * p ^ n := by
      rw [hmul n, ← pow_succ']
      exact lt_of_le_of_lt (Nat.sub_le _ _) (PadicInt.appr_lt x (n + 1))
    exact Nat.lt_of_mul_lt_mul_right h1
  let f : PowerSeries ℤ := PowerSeries.mk (fun n => (c n : ℤ))
  have htemp : Tempered f := by
    refine ⟨p, 0, fun n => ?_⟩
    simp only [f, PowerSeries.coeff_mk, pow_zero, mul_one,
      abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (c n))]
    exact_mod_cast (hlt n).le
  have hsum_nat : ∀ K : ℕ, (∑ n ∈ Finset.range K, c n * p ^ n) = x.appr K := by
    intro K
    induction K with
    | zero =>
      simp [PadicInt.appr]
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, hmul K]
      exact Nat.add_sub_of_le (PadicInt.appr_mono x K.le_succ)
  have hsum_padic :
      ∀ K : ℕ, (∑ n ∈ Finset.range K, padicTerm p f n) = (x.appr K : ℤ_[p]) := by
    intro K
    have hK := congrArg (Nat.cast (R := ℤ_[p])) (hsum_nat K)
    simpa only [padicTerm, f, PowerSeries.coeff_mk, Int.cast_natCast, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow] using hK
  have hlim : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, padicTerm p f n) atTop (nhds x) := by
    apply tendsto_of_norm_sub_le_inv_pow p _ x
    intro K
    rw [hsum_padic K, norm_sub_rev]
    have hspec := PadicInt.appr_spec K x
    rw [Ideal.mem_span_singleton] at hspec
    obtain ⟨q, hq⟩ := hspec
    rw [hq]
    calc
      ‖(p : ℤ_[p]) ^ K * q‖ ≤ ‖(p : ℤ_[p]) ^ K‖ * ‖q‖ := norm_mul_le _ _
      _ ≤ ‖(p : ℤ_[p]) ^ K‖ * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one q) (norm_nonneg _)
      _ = ‖(p : ℤ_[p]) ^ K‖ := mul_one _
      _ ≤ ‖(p : ℤ_[p])‖ ^ K := norm_pow_le _ _
      _ = ((p : ℝ)⁻¹) ^ K := by rw [PadicInt.norm_p]
  have hlim' :
      Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, padicTerm p f n) atTop
        (nhds (∑' n : ℕ, padicTerm p f n)) :=
    (evalSummable p f).hasSum.tendsto_sum_nat
  exact ⟨f, htemp, tendsto_nhds_unique hlim' hlim⟩

private lemma coeff_X_sub_p_mul_zero (p : ℕ) (g : PowerSeries ℤ) :
    PowerSeries.coeff 0 ((PowerSeries.X - (p : PowerSeries ℤ)) * g) =
      -((p : ℤ) * PowerSeries.coeff 0 g) := by
  have hpC : (p : PowerSeries ℤ) = PowerSeries.C (p : ℤ) := by simp
  rw [sub_mul, map_sub, PowerSeries.coeff_zero_X_mul, zero_sub, hpC, PowerSeries.coeff_C_mul]

private lemma coeff_X_sub_p_mul_succ (p : ℕ) (g : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff (n + 1) ((PowerSeries.X - (p : PowerSeries ℤ)) * g) =
      PowerSeries.coeff n g - (p : ℤ) * PowerSeries.coeff (n + 1) g := by
  have hpC : (p : PowerSeries ℤ) = PowerSeries.C (p : ℤ) := by simp
  rw [sub_mul, map_sub, PowerSeries.coeff_succ_X_mul, hpC, PowerSeries.coeff_C_mul]

private lemma factor_eval_zero (p : ℕ) [Fact p.Prime] {f g : PowerSeries ℤ}
    (hfg : f = (PowerSeries.X - (p : PowerSeries ℤ)) * g) :
    (∑' n : ℕ, padicTerm p f n) = 0 := by
  have hsum : ∀ K : ℕ,
      (∑ n ∈ Finset.range (K + 1), padicTerm p f n) =
        -((PowerSeries.coeff K g : ℤ) : ℤ_[p]) * (p : ℤ_[p]) ^ (K + 1) := by
    intro K
    induction K with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, padicTerm, hfg, coeff_X_sub_p_mul_zero,
        pow_zero, mul_one, pow_one, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
      ring
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [padicTerm, hfg, coeff_X_sub_p_mul_succ, Int.cast_sub, Int.cast_mul,
        Int.cast_natCast]
      ring
  have hlim0 :
      Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (K + 1), padicTerm p f n) atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd : ∀ K : ℕ,
        ‖(∑ n ∈ Finset.range (K + 1), padicTerm p f n) - 0‖ ≤ ((p : ℝ)⁻¹) ^ (K + 1) := by
      intro K
      rw [sub_zero, hsum K, neg_mul, norm_neg]
      exact norm_intCast_mul_p_pow_le p (PowerSeries.coeff K g) (K + 1)
    have hpow : Tendsto (fun K : ℕ => ((p : ℝ)⁻¹) ^ (K + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_p_nonneg p) (inv_p_lt_one p)).comp
        (tendsto_add_atTop_nat 1)
    exact squeeze_zero (fun K => norm_nonneg _) hbd hpow
  have hlim1 :
      Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (K + 1), padicTerm p f n) atTop
        (nhds (∑' n : ℕ, padicTerm p f n)) :=
    (evalSummable p f).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hlim1 hlim0

private lemma sum_range_pow_lt_pow (p : ℕ) (hp : 2 ≤ p) :
    ∀ m : ℕ, (∑ n ∈ Finset.range m, p ^ n) < p ^ m := by
  intro m
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have h2 : p ^ m + p ^ m ≤ p * p ^ m := by
      calc
        p ^ m + p ^ m = 2 * p ^ m := by ring
        _ ≤ p * p ^ m := Nat.mul_le_mul_right _ hp
    exact lt_of_lt_of_le (Nat.add_lt_add_right ih _) h2

private lemma kernel_factor (p : ℕ) [Fact p.Prime] {f : PowerSeries ℤ}
    (hf : Tempered f) (hz : (∑' n : ℕ, padicTerm p f n) = 0) :
    ∃ g : PowerSeries ℤ, Tempered g ∧ f = (PowerSeries.X - (p : PowerSeries ℤ)) * g := by
  obtain ⟨N, k, hN⟩ := hf
  let S : ℕ → ℤ := fun K => ∑ n ∈ Finset.range (K + 1), PowerSeries.coeff n f * (p : ℤ) ^ n
  have hdvd : ∀ K : ℕ, (p : ℤ) ^ (K + 1) ∣ S K := by
    intro K
    have hu : Summable (padicTerm p f) := evalSummable p f
    have hsplit :
        (∑ n ∈ Finset.range (K + 1), padicTerm p f n) +
          (∑' j : ℕ, padicTerm p f (j + (K + 1))) = 0 := by
      rw [hu.sum_add_tsum_nat_add (K + 1), hz]
    let v : ℕ → ℤ_[p] := fun j => ((PowerSeries.coeff (j + (K + 1)) f : ℤ) : ℤ_[p]) * (p : ℤ_[p]) ^ j
    have hv : Summable v := summable_intSeq_mul_p_pow p (fun j => PowerSeries.coeff (j + (K + 1)) f)
    have htail_eq :
        (fun j : ℕ => padicTerm p f (j + (K + 1))) = fun j : ℕ => (p : ℤ_[p]) ^ (K + 1) * v j := by
      funext j
      simp only [padicTerm, v, pow_add]
      ring
    have htail :
        (∑' j : ℕ, padicTerm p f (j + (K + 1))) = (p : ℤ_[p]) ^ (K + 1) * ∑' j : ℕ, v j := by
      rw [htail_eq]
      exact (hv.hasSum.mul_left ((p : ℤ_[p]) ^ (K + 1))).tsum_eq
    have hS_cast : (S K : ℤ_[p]) = ∑ n ∈ Finset.range (K + 1), padicTerm p f n := by
      simp only [S, padicTerm, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    have hpadic_dvd : (p : ℤ_[p]) ^ (K + 1) ∣ (S K : ℤ_[p]) := by
      refine ⟨-(∑' j : ℕ, v j), ?_⟩
      rw [hS_cast, mul_neg, eq_neg_iff_add_eq_zero, ← htail]
      exact hsplit
    simpa only [Nat.cast_pow] using (PadicInt.pow_p_dvd_int_iff (K + 1) (S K)).mp hpadic_dvd
  let b : ℕ → ℤ := fun K => -(S K / (p : ℤ) ^ (K + 1))
  have hb_mul : ∀ K : ℕ, (p : ℤ) ^ (K + 1) * b K = -S K := by
    intro K
    simp only [b, mul_neg, Int.mul_ediv_cancel' (hdvd K)]
  let g : PowerSeries ℤ := PowerSeries.mk b
  have hfg : f = (PowerSeries.X - (p : PowerSeries ℤ)) * g := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero =>
      rw [coeff_X_sub_p_mul_zero]
      simp only [g, PowerSeries.coeff_mk]
      have h0 := hb_mul 0
      simp only [S, zero_add, Finset.sum_range_one, pow_zero, mul_one, pow_one] at h0
      linarith
    | succ n =>
      rw [coeff_X_sub_p_mul_succ]
      simp only [g, PowerSeries.coeff_mk]
      have hp_ne : (p : ℤ) ^ (n + 1) ≠ 0 := by
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      apply mul_left_cancel₀ hp_ne
      have hSn1 : S (n + 1) = S n + PowerSeries.coeff (n + 1) f * (p : ℤ) ^ (n + 1) := by
        simp only [S, Finset.sum_range_succ]
      have h1 := hb_mul n
      have h2 := hb_mul (n + 1)
      have hcalc :
          (p : ℤ) ^ (n + 1) * (b n - (p : ℤ) * b (n + 1)) =
            (p : ℤ) ^ (n + 1) * b n - (p : ℤ) ^ (n + 2) * b (n + 1) := by
        ring
      rw [hcalc, h1, h2, hSn1]
      ring
  have htemp_g : Tempered g := by
    refine ⟨N, k, fun K => ?_⟩
    simp only [g, PowerSeries.coeff_mk]
    have hp_pos : (0 : ℤ) < (p : ℤ) ^ (K + 1) := by
      exact pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
    have hN_nonneg : (0 : ℤ) ≤ (N : ℤ) * ((K : ℤ) + 1) ^ k := by positivity
    have hpow_sum : (∑ n ∈ Finset.range (K + 1), (p : ℤ) ^ n) ≤ (p : ℤ) ^ (K + 1) := by
      have hnat := (sum_range_pow_lt_pow p (Fact.out : p.Prime).two_le (K + 1)).le
      exact_mod_cast hnat
    have hS_abs : |S K| ≤ (N : ℤ) * ((K : ℤ) + 1) ^ k * (p : ℤ) ^ (K + 1) := by
      calc
        |S K| ≤ ∑ n ∈ Finset.range (K + 1), |PowerSeries.coeff n f * (p : ℤ) ^ n| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ n ∈ Finset.range (K + 1), |PowerSeries.coeff n f| * (p : ℤ) ^ n := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [abs_mul, abs_of_nonneg (a := (p : ℤ) ^ n) (pow_nonneg (Nat.cast_nonneg p) n)]
        _ ≤ ∑ n ∈ Finset.range (K + 1), ((N : ℤ) * ((K : ℤ) + 1) ^ k) * (p : ℤ) ^ n := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnK : n ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          have hbase : (n : ℤ) + 1 ≤ (K : ℤ) + 1 := by omega
          have hpow : ((n : ℤ) + 1) ^ k ≤ ((K : ℤ) + 1) ^ k :=
            pow_le_pow_left₀ (by positivity) hbase k
          have hcoeff : |PowerSeries.coeff n f| ≤ (N : ℤ) * ((K : ℤ) + 1) ^ k :=
            le_trans (hN n) (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg N))
          exact mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (Nat.cast_nonneg p) n)
        _ = ((N : ℤ) * ((K : ℤ) + 1) ^ k) * ∑ n ∈ Finset.range (K + 1), (p : ℤ) ^ n := by
          rw [← Finset.mul_sum]
        _ ≤ ((N : ℤ) * ((K : ℤ) + 1) ^ k) * (p : ℤ) ^ (K + 1) :=
          mul_le_mul_of_nonneg_left hpow_sum hN_nonneg
    have hmul_abs : (p : ℤ) ^ (K + 1) * |b K| ≤ (p : ℤ) ^ (K + 1) * ((N : ℤ) * ((K : ℤ) + 1) ^ k) := by
      have h1 : (p : ℤ) ^ (K + 1) * |b K| = |S K| := by
        rw [← abs_of_pos hp_pos, ← abs_mul, hb_mul K, abs_neg]
      rw [h1, mul_comm ((p : ℤ) ^ (K + 1))]
      exact hS_abs
    exact le_of_mul_le_mul_left hmul_abs hp_pos
  exact ⟨g, htemp_g, hfg⟩

theorem GasPadicKernel : ∀ (p : ℕ) [Fact p.Prime], (∀ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) → Summable (fun n : ℕ => ((PowerSeries.coeff n f : ℤ) : ℤ_[p]) * (p : ℤ_[p]) ^ n)) ∧ (∀ x : ℤ_[p], ∃ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℤ_[p]) * (p : ℤ_[p]) ^ n) = x) ∧ (∀ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) → ((∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℤ_[p]) * (p : ℤ_[p]) ^ n) = 0 ↔ ∃ g : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n g| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ f = (PowerSeries.X - (p : PowerSeries ℤ)) * g)) := by
  intro p _
  refine ⟨fun f _ => evalSummable p f, surj_padic p, fun f hf => ?_⟩
  exact ⟨kernel_factor p hf, fun ⟨_, _, hfg⟩ => factor_eval_zero p hfg⟩

end Conjectures.Goldbach
