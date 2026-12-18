import Mathlib

namespace Conjectures.Goldbach.GasHarbaterPidAux

open Filter Metric Set Topology
open scoped ComplexConjugate

private abbrev DecaysAt (f : LaurentSeries ℤ) (ρ : ℝ) : Prop :=
  Tendsto (fun n : ℕ => |(f.coeff (n : ℤ) : ℝ)| * ρ ^ n) atTop (nhds 0)

private abbrev DecaysAtPS (f : PowerSeries ℤ) (ρ : ℝ) : Prop :=
  Tendsto (fun n : ℕ => |((PowerSeries.coeff n f : ℤ) : ℝ)| * ρ ^ n) atTop (nhds 0)

private abbrev DecaysAtR (f : PowerSeries ℝ) (ρ : ℝ) : Prop :=
  Tendsto (fun n : ℕ => |PowerSeries.coeff n f| * ρ ^ n) atTop (nhds 0)

private noncomputable def evalR (f : PowerSeries ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((PowerSeries.coeff n f : ℝ) : ℂ) * z ^ n

private noncomputable def evalZ (f : PowerSeries ℤ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℂ) * z ^ n

private lemma evalZ_eq_evalR (f : PowerSeries ℤ) (z : ℂ) :
    evalZ f z = evalR (f.map (Int.castRingHom ℝ)) z := by
  unfold evalZ evalR
  refine tsum_congr fun n => ?_
  simp [PowerSeries.coeff_map]

private lemma decaysAtPS_mono {f : PowerSeries ℤ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) (hf : DecaysAtPS f r₂) : DecaysAtPS f r₁ :=
  squeeze_zero (fun _ => by positivity)
    (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.le hle n) (abs_nonneg _)) hf

private lemma summable_norm_of_decaysAtR {f : PowerSeries ℝ} {ρ r : ℝ}
    (hρ : 0 < ρ) (hr0 : 0 ≤ r) (hr : r < ρ) (hf : DecaysAtR f ρ) :
    Summable (fun n : ℕ => |PowerSeries.coeff n f| * r ^ n) := by
  obtain ⟨M, hM⟩ := hf.bddAbove_range
  have hq0 : 0 ≤ r / ρ := div_nonneg hr0 hρ.le
  have hq1 : r / ρ < 1 := (div_lt_one hρ).mpr hr
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left M)
  have hn : |PowerSeries.coeff n f| * ρ ^ n ≤ M := hM ⟨n, rfl⟩
  calc |PowerSeries.coeff n f| * r ^ n
      = (|PowerSeries.coeff n f| * ρ ^ n) * (r / ρ) ^ n := by
        rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hρ.ne']
    _ ≤ M * (r / ρ) ^ n := mul_le_mul_of_nonneg_right hn (pow_nonneg hq0 n)

private lemma summable_evalR_of_summable {f : PowerSeries ℝ} {R : ℝ}
    (hf : Summable (fun n : ℕ => |PowerSeries.coeff n f| * R ^ n)) {z : ℂ} (hz : ‖z‖ ≤ R) :
    Summable (fun n : ℕ => ((PowerSeries.coeff n f : ℝ) : ℂ) * z ^ n) := by
  refine Summable.of_norm_bounded hf fun n => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n) (abs_nonneg _)

private lemma summable_norm_mul_R {f g : PowerSeries ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : Summable (fun n : ℕ => |PowerSeries.coeff n f| * R ^ n))
    (hg : Summable (fun n : ℕ => |PowerSeries.coeff n g| * R ^ n)) :
    Summable (fun n : ℕ => |PowerSeries.coeff n (f * g)| * R ^ n) := by
  have hconv := summable_sum_mul_antidiagonal_of_summable_mul
    (Summable.mul_of_nonneg hf hg (fun _ => by positivity) (fun _ => by positivity))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hconv
  rw [PowerSeries.coeff_mul]
  calc |∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g| * R ^ n
      ≤ (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, |PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g|) * R ^ n :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hR n)
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (|PowerSeries.coeff p.1 f| * R ^ p.1) * (|PowerSeries.coeff p.2 g| * R ^ p.2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp_eq : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [abs_mul, ← hp_eq, pow_add]
        ring

private lemma evalR_mul_of_summable {f g : PowerSeries ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : Summable (fun n : ℕ => |PowerSeries.coeff n f| * R ^ n))
    (hg : Summable (fun n : ℕ => |PowerSeries.coeff n g| * R ^ n))
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    evalR (f * g) z = evalR f z * evalR g z := by
  have hfn : Summable (fun n : ℕ => ‖((PowerSeries.coeff n f : ℝ) : ℂ) * z ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n) (abs_nonneg _)) hf
  have hgn : Summable (fun n : ℕ => ‖((PowerSeries.coeff n g : ℝ) : ℂ) * z ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n) (abs_nonneg _)) hg
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn
  rw [evalR, evalR, evalR, hprod]
  refine tsum_congr fun n => ?_
  simp only [PowerSeries.coeff_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
  ring

private lemma evalZ_mul_of_decays {f g : PowerSeries ℤ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : DecaysAtPS f ρ) (hg : DecaysAtPS g ρ) {z : ℂ} (hz : ‖z‖ < ρ) :
    evalZ (f * g) z = evalZ f z * evalZ g z := by
  set R : ℝ := (‖z‖ + ρ) / 2
  have hR0 : 0 ≤ R := by dsimp [R]; linarith [norm_nonneg z]
  have hRρ : R < ρ := by dsimp [R]; linarith
  have hzR : ‖z‖ ≤ R := by dsimp [R]; linarith
  have hfR : DecaysAtR (f.map (Int.castRingHom ℝ)) ρ := by
    simpa [DecaysAtR, DecaysAtPS, PowerSeries.coeff_map] using hf
  have hgR : DecaysAtR (g.map (Int.castRingHom ℝ)) ρ := by
    simpa [DecaysAtR, DecaysAtPS, PowerSeries.coeff_map] using hg
  rw [evalZ_eq_evalR, evalZ_eq_evalR, evalZ_eq_evalR, map_mul]
  exact evalR_mul_of_summable hR0 (summable_norm_of_decaysAtR hρ hR0 hRρ hfR)
    (summable_norm_of_decaysAtR hρ hR0 hRρ hgR) hzR

private lemma evalZ_star {f : PowerSeries ℤ} {ρ : ℝ} (hρ : 0 < ρ) (hf : DecaysAtPS f ρ)
    {z : ℂ} (hz : ‖z‖ < ρ) :
    evalZ f (conj z) = conj (evalZ f z) := by
  have hfR : DecaysAtR (f.map (Int.castRingHom ℝ)) ρ := by
    simpa [DecaysAtR, DecaysAtPS, PowerSeries.coeff_map] using hf
  have hsum : Summable (fun n : ℕ => ((PowerSeries.coeff n f : ℤ) : ℂ) * z ^ n) := by
    have h1 := summable_evalR_of_summable
      (summable_norm_of_decaysAtR hρ (norm_nonneg z) hz hfR) le_rfl
    simpa [PowerSeries.coeff_map] using h1
  unfold evalZ
  have hmap : HasSum (fun n : ℕ => conj (((PowerSeries.coeff n f : ℤ) : ℂ) * z ^ n))
      (conj (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℂ) * z ^ n)) :=
    hsum.hasSum.map Complex.conjCLE.toAddMonoidHom Complex.conjCLE.continuous
  rw [← hmap.tsum_eq]
  refine tsum_congr fun n => ?_
  simp

private lemma evalZ_zero (f : PowerSeries ℤ) : evalZ f 0 = ((PowerSeries.coeff 0 f : ℤ) : ℂ) := by
  unfold evalZ
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

private noncomputable def toFMSeriesC (f : PowerSeries ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (PowerSeries.coeff n f)

private lemma toFMSeriesC_coeff (f : PowerSeries ℂ) (n : ℕ) :
    (toFMSeriesC f).coeff n = PowerSeries.coeff n f := by
  simp [FormalMultilinearSeries.coeff, toFMSeriesC]

private lemma norm_toFMSeriesC (f : PowerSeries ℂ) (n : ℕ) :
    ‖toFMSeriesC f n‖ = ‖PowerSeries.coeff n f‖ := by
  simp [toFMSeriesC, ContinuousMultilinearMap.norm_mkPiRing]

private lemma toFMSeriesC_eq_of_fm (p : FormalMultilinearSeries ℂ ℂ ℂ) :
    p = toFMSeriesC (PowerSeries.mk fun n => p n (fun _ => 1)) := by
  funext n
  ext
  simp [toFMSeriesC]

private lemma hasFPowerSeriesOnBall_evalC {f : PowerSeries ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : Tendsto (fun n : ℕ => ‖PowerSeries.coeff n f‖ * ρ ^ n) atTop (nhds 0)) :
    HasFPowerSeriesOnBall (fun z => ∑' n : ℕ, PowerSeries.coeff n f * z ^ n)
      (toFMSeriesC f) 0 (ENNReal.ofReal ρ) where
  r_le := by
    obtain ⟨C, hC⟩ := hf.bddAbove_range
    rw [ENNReal.ofReal_eq_coe_nnreal hρ.le]
    refine (toFMSeriesC f).le_radius_of_bound C fun n => ?_
    rw [norm_toFMSeriesC]
    exact hC ⟨n, rfl⟩
  r_pos := ENNReal.ofReal_pos.mpr hρ
  hasSum := fun {y} hy => by
    have hy' : ‖y‖ < ρ := by
      rw [Metric.mem_eball, edist_zero_right] at hy
      have h1 : ENNReal.ofReal ‖y‖ < ENNReal.ofReal ρ := by
        simpa [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg y)] using hy
      exact (ENNReal.ofReal_lt_ofReal_iff hρ).mp h1
    obtain ⟨M, hM⟩ := hf.bddAbove_range
    have hq0 : 0 ≤ ‖y‖ / ρ := div_nonneg (norm_nonneg y) hρ.le
    have hq1 : ‖y‖ / ρ < 1 := (div_lt_one hρ).mpr hy'
    have hsum : Summable (fun n : ℕ => PowerSeries.coeff n f * y ^ n) := by
      refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left M) fun n => ?_
      rw [norm_mul, norm_pow]
      have hn : ‖PowerSeries.coeff n f‖ * ρ ^ n ≤ M := hM ⟨n, rfl⟩
      calc ‖PowerSeries.coeff n f‖ * ‖y‖ ^ n
          = (‖PowerSeries.coeff n f‖ * ρ ^ n) * (‖y‖ / ρ) ^ n := by
            rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hρ.ne']
        _ ≤ M * (‖y‖ / ρ) ^ n := mul_le_mul_of_nonneg_right hn (pow_nonneg hq0 n)
    have hsum' := hsum.hasSum
    simpa [toFMSeriesC_coeff, zero_add, mul_comm] using hsum'

private lemma hasFPowerSeriesOnBall_evalZ {f : PowerSeries ℤ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : DecaysAtPS f ρ) :
    HasFPowerSeriesOnBall (evalZ f) (toFMSeriesC (f.map (Int.castRingHom ℂ))) 0 (ENNReal.ofReal ρ) := by
  have h1 : Tendsto (fun n : ℕ => ‖PowerSeries.coeff n (f.map (Int.castRingHom ℂ))‖ * ρ ^ n) atTop (nhds 0) := by
    simpa [PowerSeries.coeff_map, DecaysAtPS] using hf
  have h2 := hasFPowerSeriesOnBall_evalC hρ h1
  convert h2 using 1
  funext z; unfold evalZ; refine tsum_congr fun n => ?_; simp [PowerSeries.coeff_map]

private lemma analyticOnNhd_evalZ {f : PowerSeries ℤ} {ρ : ℝ} (hρ : 0 < ρ) (hf : DecaysAtPS f ρ) :
    AnalyticOnNhd ℂ (evalZ f) (Metric.ball 0 ρ) := by
  have hball := (hasFPowerSeriesOnBall_evalZ hρ hf).analyticOnNhd
  convert hball using 1
  ext z
  simp only [Metric.mem_ball, Metric.mem_eball, dist_zero_right, edist_zero_right, eNorm_eq_nnNorm,
    ENNReal.ofReal_eq_coe_nnreal hρ.le]
  exact_mod_cast Iff.rfl

private lemma evalC_mul_of_decays {f g : PowerSeries ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : Tendsto (fun n : ℕ => ‖PowerSeries.coeff n f‖ * ρ ^ n) atTop (nhds 0))
    (hg : Tendsto (fun n : ℕ => ‖PowerSeries.coeff n g‖ * ρ ^ n) atTop (nhds 0))
    {z : ℂ} (hz : ‖z‖ < ρ) :
    (∑' n : ℕ, PowerSeries.coeff n (f * g) * z ^ n) =
      (∑' n : ℕ, PowerSeries.coeff n f * z ^ n) * (∑' n : ℕ, PowerSeries.coeff n g * z ^ n) := by
  have hfn : Summable (fun n : ℕ => ‖PowerSeries.coeff n f * z ^ n‖) := by
    obtain ⟨M, hM⟩ := hf.bddAbove_range
    have hq0 : 0 ≤ ‖z‖ / ρ := div_nonneg (norm_nonneg z) hρ.le
    have hq1 : ‖z‖ / ρ < 1 := (div_lt_one hρ).mpr hz
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left M)
    rw [norm_mul, norm_pow]
    calc ‖PowerSeries.coeff n f‖ * ‖z‖ ^ n
        = (‖PowerSeries.coeff n f‖ * ρ ^ n) * (‖z‖ / ρ) ^ n := by
          rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hρ.ne']
      _ ≤ M * (‖z‖ / ρ) ^ n := mul_le_mul_of_nonneg_right (hM ⟨n, rfl⟩) (pow_nonneg hq0 n)
  have hgn : Summable (fun n : ℕ => ‖PowerSeries.coeff n g * z ^ n‖) := by
    obtain ⟨M, hM⟩ := hg.bddAbove_range
    have hq0 : 0 ≤ ‖z‖ / ρ := div_nonneg (norm_nonneg z) hρ.le
    have hq1 : ‖z‖ / ρ < 1 := (div_lt_one hρ).mpr hz
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left M)
    rw [norm_mul, norm_pow]
    calc ‖PowerSeries.coeff n g‖ * ‖z‖ ^ n
        = (‖PowerSeries.coeff n g‖ * ρ ^ n) * (‖z‖ / ρ) ^ n := by
          rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hρ.ne']
      _ ≤ M * (‖z‖ / ρ) ^ n := mul_le_mul_of_nonneg_right (hM ⟨n, rfl⟩) (pow_nonneg hq0 n)
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]; ring

private lemma decays_mul_C {f g : PowerSeries ℂ} {ρ r' : ℝ}
    (hr' : 0 < r') (hlt : r' < ρ)
    (hf : Tendsto (fun n : ℕ => ‖PowerSeries.coeff n f‖ * ρ ^ n) atTop (nhds 0))
    (hg : Tendsto (fun n : ℕ => ‖PowerSeries.coeff n g‖ * ρ ^ n) atTop (nhds 0)) :
    Tendsto (fun n : ℕ => ‖PowerSeries.coeff n (f * g)‖ * r' ^ n) atTop (nhds 0) := by
  have hρ : 0 < ρ := hr'.trans hlt
  obtain ⟨A, hA⟩ := hf.bddAbove_range
  obtain ⟨B, hB⟩ := hg.bddAbove_range
  have hA0 : 0 ≤ A := le_trans (by positivity) (hA ⟨0, rfl⟩)
  set q : ℝ := r' / ρ
  have hq0 : 0 ≤ q := (div_pos hr' hρ).le
  have hq1 : q < 1 := (div_lt_one hρ).mpr hlt
  have hlim : Tendsto (fun n : ℕ => (((n : ℝ) + 1) * (A * B)) * q ^ n) atTop (nhds 0) := by
    have h1 := ((tendsto_self_mul_const_pow_of_lt_one hq0 hq1).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)).mul_const (A * B)
    have h2 : Tendsto (fun n : ℕ => (A * B) * ((n : ℝ) * q ^ n + q ^ n)) atTop (nhds 0) := by
      simpa [mul_comm] using h1
    refine h2.congr fun n => ?_
    ring
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_) hlim
  have hconv : ‖PowerSeries.coeff n (f * g)‖ * ρ ^ n ≤ ((n : ℝ) + 1) * (A * B) := by
    rw [PowerSeries.coeff_mul]
    calc ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖ * ρ ^ n
        ≤ (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ‖PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖) * ρ ^ n :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
      _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (‖PowerSeries.coeff p.1 f‖ * ρ ^ p.1) * (‖PowerSeries.coeff p.2 g‖ * ρ ^ p.2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [norm_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]; ring
      _ ≤ ∑ _p ∈ Finset.HasAntidiagonal.antidiagonal n, (A * B) := Finset.sum_le_sum fun p _ =>
          mul_le_mul (hA ⟨p.1, rfl⟩) (hB ⟨p.2, rfl⟩) (by positivity) hA0
      _ = ((n : ℝ) + 1) * (A * B) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.Nat.card_antidiagonal]; push_cast; ring
  calc ‖PowerSeries.coeff n (f * g)‖ * r' ^ n
      = (‖PowerSeries.coeff n (f * g)‖ * ρ ^ n) * q ^ n := by
        dsimp [q]; rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hρ.ne']
    _ ≤ (((n : ℝ) + 1) * (A * B)) * q ^ n := mul_le_mul_of_nonneg_right hconv (pow_nonneg hq0 n)

private lemma quotient_decays_of_analytic_quotient
    {r ρ R : ℝ} (hr0 : 0 < r) (hrR : r < R) (hRρ : R < ρ)
    {f g q : PowerSeries ℤ} (hf_ne : f ≠ 0) (hf : DecaysAtPS f ρ) (hg : DecaysAtPS g ρ)
    (heq : g = f * q)
    {Q : ℂ → ℂ} {pQ : FormalMultilinearSeries ℂ ℂ ℂ}
    (hpQ : HasFPowerSeriesOnBall Q pQ 0 (ENNReal.ofReal R))
    (hmul : ∀ z ∈ Metric.ball (0 : ℂ) R, evalZ f z * Q z = evalZ g z) :
    ∃ r' : ℝ, r < r' ∧ DecaysAtPS q r' := by
  have hR0 : 0 < R := hr0.trans hrR
  have hρ0 : 0 < ρ := hR0.trans hRρ
  set r₁ : ℝ := (r + R) / 2
  have hr_r1 : r < r₁ := by dsimp [r₁]; linarith
  have hr1_R : r₁ < R := by dsimp [r₁]; linarith
  have hr1_pos : 0 < r₁ := hr0.trans hr_r1
  set r₂ : ℝ := (r + r₁) / 2
  have hr_r2 : r < r₂ := by dsimp [r₂]; linarith
  have hr2_r1 : r₂ < r₁ := by dsimp [r₂]; linarith
  have hr2_pos : 0 < r₂ := hr0.trans hr_r2
  set qC : PowerSeries ℂ := PowerSeries.mk fun n => pQ n (fun _ => 1)
  have hpQ_eq : pQ = toFMSeriesC qC := toFMSeriesC_eq_of_fm pQ
  let r1NN : NNReal := ⟨r₁, hr1_pos.le⟩
  have hr1_lt_rad : (r1NN : ENNReal) < pQ.radius := by
    refine lt_of_lt_of_le ?_ hpQ.r_le
    rw [ENNReal.ofReal_eq_coe_nnreal hR0.le]
    exact_mod_cast hr1_R
  have hqC_sum : Summable (fun n : ℕ => ‖PowerSeries.coeff n qC‖ * r₁ ^ n) := by
    have h1 := pQ.summable_norm_mul_pow hr1_lt_rad
    refine h1.congr fun n => ?_
    rw [hpQ_eq, norm_toFMSeriesC]; rfl
  have hqC_dec : Tendsto (fun n : ℕ => ‖PowerSeries.coeff n qC‖ * r₁ ^ n) atTop (nhds 0) :=
    hqC_sum.tendsto_atTop_zero
  have hfC_dec : Tendsto (fun n : ℕ => ‖PowerSeries.coeff n (f.map (Int.castRingHom ℂ))‖ * r₁ ^ n) atTop (nhds 0) := by
    have h1 := decaysAtPS_mono hr1_pos (hr1_R.trans hRρ).le hf
    simpa [PowerSeries.coeff_map, DecaysAtPS] using h1
  have hprod_dec := decays_mul_C hr2_pos hr2_r1 hfC_dec hqC_dec
  have hprod_ps := hasFPowerSeriesOnBall_evalC hr2_pos hprod_dec
  have hprod_eq_g : ∀ z ∈ Metric.ball (0 : ℂ) r₂,
      (∑' n : ℕ, PowerSeries.coeff n (f.map (Int.castRingHom ℂ) * qC) * z ^ n) = evalZ g z := by
    intro z hz
    have hz_r2 : ‖z‖ < r₂ := by simpa [Metric.mem_ball] using hz
    have hz_r1 : ‖z‖ < r₁ := hz_r2.trans hr2_r1
    have hz_R : z ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]; exact hz_r1.trans hr1_R
    rw [evalC_mul_of_decays hr1_pos hfC_dec hqC_dec hz_r1]
    have hQ_eq : Q z = ∑' n : ℕ, PowerSeries.coeff n qC * z ^ n := by
      have hz_eb : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) := by
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal hR0.le]
        exact_mod_cast (hz_r1.trans hr1_R)
      have hs := hpQ.hasSum hz_eb
      rw [zero_add] at hs
      have hts := hs.tsum_eq.symm
      rw [hpQ_eq] at hts
      simpa [toFMSeriesC_coeff, mul_comm] using hts
    rw [← hQ_eq]
    have hf_eq : (∑' n : ℕ, PowerSeries.coeff n (f.map (Int.castRingHom ℂ)) * z ^ n) = evalZ f z := by
      unfold evalZ; refine tsum_congr fun n => ?_; simp [PowerSeries.coeff_map]
    rw [hf_eq]
    exact hmul z hz_R
  have hps_prod_at : HasFPowerSeriesAt (evalZ g) (toFMSeriesC (f.map (Int.castRingHom ℂ) * qC)) 0 := by
    refine HasFPowerSeriesAt.congr hprod_ps.hasFPowerSeriesAt ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr2_pos] with z hz
    exact hprod_eq_g z hz
  have hps_g_at : HasFPowerSeriesAt (evalZ g) (toFMSeriesC (g.map (Int.castRingHom ℂ))) 0 :=
    (hasFPowerSeriesOnBall_evalZ hρ0 hg).hasFPowerSeriesAt
  have hfm_eq := hps_prod_at.eq_formalMultilinearSeries hps_g_at
  have hps_eq : f.map (Int.castRingHom ℂ) * qC = g.map (Int.castRingHom ℂ) := by
    ext n
    have h1 := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) hfm_eq
    simpa [toFMSeriesC_coeff] using h1
  have hfg_C : g.map (Int.castRingHom ℂ) = f.map (Int.castRingHom ℂ) * q.map (Int.castRingHom ℂ) := by
    rw [heq, map_mul]
  have hfC_ne : f.map (Int.castRingHom ℂ) ≠ 0 := by
    intro h0; apply hf_ne; ext n
    have := congrArg (PowerSeries.coeff n) h0
    simp [PowerSeries.coeff_map] at this; exact this
  have hqC_eq : qC = q.map (Int.castRingHom ℂ) :=
    mul_left_cancel₀ hfC_ne (hps_eq.trans hfg_C)
  refine ⟨r₁, hr_r1, ?_⟩
  simpa [hqC_eq, PowerSeries.coeff_map, DecaysAtPS] using hqC_dec

private lemma quotient_decays_of_nonvanishing
    {r ρ : ℝ} (hr0 : 0 < r) (hrρ : r < ρ)
    {f g q : PowerSeries ℤ} (hf_ne : f ≠ 0) (hf : DecaysAtPS f ρ) (hg : DecaysAtPS g ρ)
    (heq : g = f * q)
    (hnz : ∀ z : ℂ, ‖z‖ ≤ r → evalZ f z ≠ 0) :
    ∃ r' : ℝ, r < r' ∧ DecaysAtPS q r' := by
  have hρ0 : 0 < ρ := hr0.trans hrρ
  have hf_an := analyticOnNhd_evalZ hρ0 hf
  have hg_an := analyticOnNhd_evalZ hρ0 hg
  have hex_R : ∃ R : ℝ, r < R ∧ R < ρ ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) R, evalZ f z ≠ 0 := by
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ z : ℂ, ‖z‖ ≤ r + (ρ - r) / ((n : ℝ) + 2) ∧ evalZ f z = 0 := by
      intro n
      set Rn : ℝ := r + (ρ - r) / ((n : ℝ) + 2)
      have hRn1 : r < Rn := by dsimp [Rn]; linarith [div_pos (sub_pos.mpr hrρ) (show (0 : ℝ) < n + 2 by positivity)]
      have hRn2 : Rn < ρ := by
        dsimp [Rn]
        have : (ρ - r) / ((n : ℝ) + 2) < ρ - r := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [sub_pos.mpr hrρ]
        linarith
      obtain ⟨z, hz, hfz⟩ := hno Rn hRn1 hRn2
      exact ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using hz, hfz⟩
    choose z hz_norm hfz using hseq
    have hz_in : ∀ n : ℕ, z n ∈ Metric.closedBall (0 : ℂ) ((r + ρ) / 2) := fun n => by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (hz_norm n).trans ?_
      have : (ρ - r) / ((n : ℝ) + 2) ≤ (ρ - r) / 2 :=
        div_le_div_of_nonneg_left (sub_pos.mpr hrρ).le (by norm_num) (by linarith)
      linarith
    obtain ⟨w, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) ((r + ρ) / 2)).tendsto_subseq hz_in
    have hw_norm : ‖w‖ ≤ r := by
      have h1 : Tendsto (fun n => ‖z (φ n)‖) atTop (nhds ‖w‖) := hφ_lim.norm
      have h2 : Tendsto (fun n => r + (ρ - r) / ((φ n : ℝ) + 2)) atTop (nhds r) := by
        have hinf : Tendsto (fun n : ℕ => ((φ n : ℝ) + 2)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
        have hdiv : Tendsto (fun n : ℕ => (ρ - r) / ((φ n : ℝ) + 2)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hinf
        simpa using tendsto_const_nhds.add hdiv
      exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n => hz_norm (φ n))
    have hw_ball : w ∈ Metric.ball (0 : ℂ) ρ := by
      rw [Metric.mem_ball, dist_zero_right]; exact hw_norm.trans_lt hrρ
    have hcont_w : ContinuousAt (evalZ f) w := (hf_an w hw_ball).continuousAt
    have hfz_lim : Tendsto (fun n => evalZ f (z (φ n))) atTop (nhds (evalZ f w)) :=
      hcont_w.tendsto.comp hφ_lim
    have hfz0 : evalZ f w = 0 := tendsto_nhds_unique hfz_lim (by simp [hfz])
    exact hnz w hw_norm hfz0
  obtain ⟨R, hrR, hRρ, hnz_R⟩ := hex_R
  have hR0 : 0 < R := hr0.trans hrR
  set Q : ℂ → ℂ := fun z => evalZ g z / evalZ f z
  have hdiff_Q : DifferentiableOn ℂ Q (Metric.closedBall 0 R) := by
    intro z hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) ρ := by
      rw [Metric.mem_ball, dist_zero_right]
      have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact hzR.trans_lt hRρ
    exact ((hg_an z hz_ball).differentiableAt.div (hf_an z hz_ball).differentiableAt (hnz_R z hz)).differentiableWithinAt
  let RNN : NNReal := ⟨R, hR0.le⟩
  have hpQ := hdiff_Q.hasFPowerSeriesOnBall (R := RNN) (by exact_mod_cast hR0)
  have hRNN_eq : (RNN : ENNReal) = ENNReal.ofReal R := (ENNReal.ofReal_eq_coe_nnreal hR0.le).symm
  rw [hRNN_eq] at hpQ
  refine quotient_decays_of_analytic_quotient hr0 hrR hRρ hf_ne hf hg heq hpQ fun z hz => ?_
  have hz_cl : z ∈ Metric.closedBall (0 : ℂ) R := Metric.ball_subset_closedBall hz
  dsimp [Q]
  exact mul_div_cancel₀ _ (hnz_R z hz_cl)

/-! ## Section 2: Exponential leading zeroing, Harbater rounding, and complex kernel prime -/

private noncomputable def expMonomial (q : ℝ) (j : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => if j ∣ n then q ^ (n / j) / ((n / j).factorial : ℝ) else 0

private lemma expMonomial_coeff_zero (q : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    PowerSeries.coeff 0 (expMonomial q j) = 1 := by
  simp [expMonomial]

private lemma expMonomial_coeff_lt (q : ℝ) {j k : ℕ} (hk0 : 1 ≤ k) (hkj : k < j) :
    PowerSeries.coeff k (expMonomial q j) = 0 := by
  simp only [expMonomial, PowerSeries.coeff_mk]
  rw [if_neg]
  intro hdvd
  have := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma expMonomial_coeff_self (q : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    PowerSeries.coeff j (expMonomial q j) = q := by
  simp [expMonomial, Nat.div_self (show 0 < j by omega)]

private lemma summable_expMonomial (q : ℝ) {j : ℕ} (hj : 1 ≤ j) {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun n : ℕ => |PowerSeries.coeff n (expMonomial q j)| * R ^ n) := by
  have h1 : Summable (fun m : ℕ => (|q| * R ^ j) ^ m / (m.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (|q| * R ^ j)
  have hinj : Function.Injective (fun m : ℕ => m * j) :=
    fun a b h => Nat.eq_of_mul_eq_mul_right (show 0 < j by omega) h
  refine (hinj.summable_iff (f := fun n : ℕ => |PowerSeries.coeff n (expMonomial q j)| * R ^ n)
    fun n hn => ?_).mp (h1.congr fun m => ?_)
  · have hnd : ¬ j ∣ n := by rintro ⟨m, rfl⟩; exact hn ⟨m, mul_comm m j⟩
    simp [expMonomial, hnd]
  · change (|q| * R ^ j) ^ m / (m.factorial : ℝ) = |PowerSeries.coeff (m * j) (expMonomial q j)| * R ^ (m * j)
    have hd : j ∣ m * j := dvd_mul_left j m
    have hdiv : (m * j) / j = m := Nat.mul_div_cancel m (show 0 < j by omega)
    rw [expMonomial, PowerSeries.coeff_mk, ite_eq_left hd, hdiv, abs_div, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m.factorial), mul_pow, mul_comm m j, pow_mul]
    ring

private lemma evalR_expMonomial (q : ℝ) {j : ℕ} (hj : 1 ≤ j) (z : ℂ) :
    evalR (expMonomial q j) z = Complex.exp ((q : ℂ) * z ^ j) := by
  have h1 : HasSum (fun m : ℕ => ((q : ℂ) * z ^ j) ^ m / (m.factorial : ℂ)) (Complex.exp ((q : ℂ) * z ^ j)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp ((q : ℂ) * z ^ j)
  have hinj : Function.Injective (fun m : ℕ => m * j) :=
    fun a b h => Nat.eq_of_mul_eq_mul_right (show 0 < j by omega) h
  have h2 := hinj.hasSum_iff (f := fun n : ℕ => ((PowerSeries.coeff n (expMonomial q j) : ℝ) : ℂ) * z ^ n)
    (a := Complex.exp ((q : ℂ) * z ^ j))
    (fun n hn => by
      have hnd : ¬ j ∣ n := by rintro ⟨m, rfl⟩; exact hn ⟨m, mul_comm m j⟩
      simp [expMonomial, hnd])
  have h3 : ((fun n : ℕ => ((PowerSeries.coeff n (expMonomial q j) : ℝ) : ℂ) * z ^ n) ∘ fun m : ℕ => m * j) =
      fun m : ℕ => ((q : ℂ) * z ^ j) ^ m / (m.factorial : ℂ) := by
    funext m
    change ((PowerSeries.coeff (m * j) (expMonomial q j) : ℝ) : ℂ) * z ^ (m * j) = _
    have hd : j ∣ m * j := dvd_mul_left j m
    have hdiv : (m * j) / j = m := Nat.mul_div_cancel m (show 0 < j by omega)
    rw [expMonomial, PowerSeries.coeff_mk, ite_eq_left hd, hdiv]
    push_cast
    rw [mul_pow, mul_comm m j, pow_mul]
    ring
  rw [evalR]
  exact (h2.mp (h3.symm ▸ h1)).tsum_eq

private lemma zero_leading_by_exp (N : ℕ) {g : PowerSeries ℝ}
    (hg0 : PowerSeries.coeff 0 g = 1)
    (hg_sum : ∀ R : ℝ, 0 ≤ R → Summable (fun n : ℕ => |PowerSeries.coeff n g| * R ^ n)) :
    ∃ (H : PowerSeries ℝ) (E : ℂ → ℂ),
      PowerSeries.coeff 0 H = 1 ∧
      (∀ k : ℕ, 1 ≤ k → k < N → PowerSeries.coeff k H = 0) ∧
      (∀ R : ℝ, 0 ≤ R → Summable (fun n : ℕ => |PowerSeries.coeff n H| * R ^ n)) ∧
      Continuous E ∧
      (∀ z : ℂ, evalR H z = evalR g z * E z ∧ E z ≠ 0) := by
  induction N with
  | zero =>
    exact ⟨g, fun _ => 1, hg0, fun _ _ hk => by omega, hg_sum, continuous_const,
      fun z => ⟨by ring, one_ne_zero⟩⟩
  | succ m ih =>
    obtain ⟨H, E, hH0, hHlt, hHsum, hEcont, hHE⟩ := ih
    by_cases hm : m = 0
    · subst hm
      exact ⟨H, E, hH0, fun k hk1 hkl => by omega, hHsum, hEcont, hHE⟩
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      set q : ℝ := -PowerSeries.coeff m H
      set M : PowerSeries ℝ := expMonomial q m
      refine ⟨H * M, fun z => E z * Complex.exp ((q : ℂ) * z ^ m), ?_, ?_, ?_, ?_, ?_⟩
      · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, hH0, expMonomial_coeff_zero q hm1, mul_one]
      · intro k hk1 hkm
        rw [PowerSeries.coeff_mul]
        by_cases hkm_eq : k = m
        · subst hkm_eq
          have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, PowerSeries.coeff p.1 H * PowerSeries.coeff p.2 M =
              PowerSeries.coeff k H * PowerSeries.coeff 0 M + PowerSeries.coeff 0 H * PowerSeries.coeff k M := by
            have hsub : ({(k, 0), (0, k)} : Finset (ℕ × ℕ)) ⊆ Finset.HasAntidiagonal.antidiagonal k := by
              intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl <;> simp
            rw [← Finset.sum_subset hsub]
            · rw [Finset.sum_pair (by intro h; have := congrArg Prod.fst h; omega)]
            · intro p hp hnot
              have hp_eq : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              have hp2_ne0 : p.2 ≠ 0 := fun h0 => hnot.1 (Prod.ext (by omega) h0)
              have hp2_lt : p.2 < k := by
                by_contra hge
                have hp2_eq : p.2 = k := by omega
                exact hnot.2 (Prod.ext (by omega) hp2_eq)
              rw [expMonomial_coeff_lt q (by omega) hp2_lt, mul_zero]
          rw [hsum, hH0, expMonomial_coeff_zero q hm1, expMonomial_coeff_self q hm1]
          dsimp [q]; ring
        · have hkl : k < m := by omega
          refine Finset.sum_eq_zero fun p hp => ?_
          have hp_eq : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          by_cases hp2 : p.2 = 0
          · rw [hp2, add_zero] at hp_eq; rw [hp_eq, hHlt k hk1 hkl, zero_mul]
          · rw [expMonomial_coeff_lt q (by omega) (by omega), mul_zero]
      · intro R hR
        exact summable_norm_mul_R hR (hHsum R hR) (summable_expMonomial q hm1 hR)
      · exact hEcont.mul (Complex.continuous_exp.comp (continuous_const.mul (continuous_pow m)))
      · intro z
        rw [evalR_mul_of_summable (norm_nonneg z) (hHsum ‖z‖ (norm_nonneg z))
          (summable_expMonomial q hm1 (norm_nonneg z)) le_rfl,
          (hHE z).1, evalR_expMonomial q hm1 z]
        exact ⟨by ring, mul_ne_zero (hHE z).2 (Complex.exp_ne_zero _)⟩

private noncomputable def roundCoeffAux (H : PowerSeries ℝ) (N : ℕ) (n : ℕ) : ℝ :=
  if n < N then 0
  else
    let s : ℝ := PowerSeries.coeff n H +
      ∑ j ∈ (Finset.Ico N n).attach, roundCoeffAux H N j.1 * PowerSeries.coeff (n - j.1) H
    (round s : ℝ) - s
termination_by n
decreasing_by exact (Finset.mem_Ico.mp j.2).2

private lemma roundCoeffAux_lt (H : PowerSeries ℝ) (N n : ℕ) (hn : n < N) :
    roundCoeffAux H N n = 0 := by
  rw [roundCoeffAux, if_pos hn]

private lemma roundCoeffAux_ge (H : PowerSeries ℝ) (N n : ℕ) (hn : N ≤ n) :
    roundCoeffAux H N n =
      (round (PowerSeries.coeff n H + ∑ j ∈ Finset.Ico N n, roundCoeffAux H N j * PowerSeries.coeff (n - j) H) : ℝ) -
      (PowerSeries.coeff n H + ∑ j ∈ Finset.Ico N n, roundCoeffAux H N j * PowerSeries.coeff (n - j) H) := by
  conv_lhs => rw [roundCoeffAux]
  rw [if_neg (by omega)]
  have hsum : ∑ j ∈ (Finset.Ico N n).attach, roundCoeffAux H N j.1 * PowerSeries.coeff (n - j.1) H =
      ∑ j ∈ Finset.Ico N n, roundCoeffAux H N j * PowerSeries.coeff (n - j) H :=
    Finset.sum_attach (Finset.Ico N n) fun j => roundCoeffAux H N j * PowerSeries.coeff (n - j) H
  dsimp only
  rw [hsum]

private lemma abs_roundCoeffAux_le_half (H : PowerSeries ℝ) (N n : ℕ) :
    |roundCoeffAux H N n| ≤ 1 / 2 := by
  by_cases hn : n < N
  · rw [roundCoeffAux_lt H N n hn, abs_zero]; norm_num
  · rw [roundCoeffAux_ge H N n (by omega), abs_sub_comm]
    exact abs_sub_round _

private lemma harbater_round {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {N : ℕ}
    (hN1 : 1 ≤ N) (hN : ρ ^ N < 2 * (1 - ρ))
    {H : PowerSeries ℝ} (hH0 : PowerSeries.coeff 0 H = 1)
    (hHlt : ∀ k : ℕ, 1 ≤ k → k < N → PowerSeries.coeff k H = 0)
    (hHsum : Summable (fun n : ℕ => |PowerSeries.coeff n H| * ρ ^ n)) :
    ∃ (f : PowerSeries ℤ) (e : PowerSeries ℝ),
      PowerSeries.coeff 0 f = 1 ∧
      f.map (Int.castRingHom ℝ) = H * e ∧
      Summable (fun n : ℕ => |PowerSeries.coeff n e| * ρ ^ n) ∧
      (∀ z : ℂ, ‖z‖ ≤ ρ → evalR e z ≠ 0) ∧
      DecaysAtPS f ρ := by
  set c : ℕ → ℝ := roundCoeffAux H N
  set e : PowerSeries ℝ := 1 + PowerSeries.mk c
  have he_coeff : ∀ n : ℕ, PowerSeries.coeff n e = (if n = 0 then 1 else 0) + c n := fun n => by
    simp [e, PowerSeries.coeff_one]
  have he_int : ∀ n : ℕ, ∃ m : ℤ, PowerSeries.coeff n (H * e) = (m : ℝ) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨1, ?_⟩
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, hH0, he_coeff 0]
      have hc0 : c 0 = 0 := roundCoeffAux_lt H N 0 (by omega)
      rw [hc0]; simp
    · by_cases hnN : n < N
      · refine ⟨0, ?_⟩
        rw [PowerSeries.coeff_mul]
        have hzero : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff p.1 H * PowerSeries.coeff p.2 e = 0 := by
          refine Finset.sum_eq_zero fun p hp => ?_
          have hp_eq : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          by_cases hp2 : p.2 = 0
          · rw [hp2, add_zero] at hp_eq; rw [hp_eq, hHlt n (by omega) hnN, zero_mul]
          · rw [he_coeff p.2, ite_eq_right hp2, zero_add]
            have hc0 : c p.2 = 0 := roundCoeffAux_lt H N p.2 (by omega)
            rw [hc0, mul_zero]
        simpa using hzero
      · have hn_ge : N ≤ n := by omega
        set s : ℝ := PowerSeries.coeff n H + ∑ j ∈ Finset.Ico N n, c j * PowerSeries.coeff (n - j) H
        refine ⟨round s, ?_⟩
        rw [mul_comm H e, PowerSeries.coeff_mul]
        have hsplit : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff p.1 e * PowerSeries.coeff p.2 H =
            PowerSeries.coeff n H + (∑ j ∈ Finset.Ico N n, c j * PowerSeries.coeff (n - j) H) + c n := by
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i e * PowerSeries.coeff j H)]
          have h1 : ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k e * PowerSeries.coeff (n - k) H =
              ∑ k ∈ Finset.range (n + 1),
                (if k = 0 then PowerSeries.coeff n H
                 else if k < N then 0
                 else if k < n then c k * PowerSeries.coeff (n - k) H
                 else c n) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [he_coeff k]
            by_cases hk0 : k = 0
            · subst hk0; simp [c, roundCoeffAux_lt H N 0 (by omega)]
            · rw [ite_eq_right hk0, zero_add]
              by_cases hkN : k < N
              · simp [hk0, hkN, c, roundCoeffAux_lt H N k hkN]
              · by_cases hkl : k < n
                · simp [hk0, hkN, hkl]
                · have hke : k = n := by omega
                  subst hke; simp [hk0, hkN, hH0]
          rw [h1, Finset.sum_range_succ, ite_eq_right hn0, ite_eq_right (by omega : ¬ n < N), ite_eq_right (lt_irrefl n)]
          have hrange : ∑ k ∈ Finset.range n,
              (if k = 0 then PowerSeries.coeff n H
               else if k < N then 0
               else if k < n then c k * PowerSeries.coeff (n - k) H
               else c n) =
              PowerSeries.coeff n H + ∑ j ∈ Finset.Ico N n, c j * PowerSeries.coeff (n - j) H := by
            have h0_mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
            rw [← Finset.add_sum_erase _ _ h0_mem, ite_eq_left rfl]
            congr 1
            have hsub : Finset.Ico N n ⊆ (Finset.range n).erase 0 := fun k hk => by
              simp only [Finset.mem_Ico, Finset.mem_erase, Finset.mem_range] at hk ⊢; omega
            rw [← Finset.sum_subset hsub]
            · refine Finset.sum_congr rfl fun k hk => ?_
              have h1' := Finset.mem_Ico.mp hk
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h1'.2]
            · intro k hk hnot
              simp only [Finset.mem_erase, Finset.mem_range] at hk
              simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnot
              rw [ite_eq_right hk.1, ite_eq_left (by omega)]
          rw [hrange]
        rw [hsplit]
        have hcn : c n = (round s : ℝ) - s := roundCoeffAux_ge H N n hn_ge
        dsimp [s] at hcn ⊢
        linarith
  choose m hm using he_int
  set f : PowerSeries ℤ := PowerSeries.mk m
  have hf_map : f.map (Int.castRingHom ℝ) = H * e := by
    ext n; simp [f, PowerSeries.coeff_map, hm n]
  have hf0 : PowerSeries.coeff 0 f = 1 := by
    have h1 := congrArg (PowerSeries.coeff 0) hf_map
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, map_mul] at h1
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff] at h1
    have hc0 : c 0 = 0 := roundCoeffAux_lt H N 0 (by omega)
    rw [hH0, he_coeff 0, hc0] at h1
    simp only [Int.coe_castRingHom, ↓reduceIte, add_zero, mul_one] at h1
    exact_mod_cast h1
  have he_sum : Summable (fun n : ℕ => |PowerSeries.coeff n e| * ρ ^ n) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left (3 / 2))
    rw [he_coeff n]
    have hc : |c n| ≤ 1 / 2 := abs_roundCoeffAux_le_half H N n
    have h1 : |(if n = 0 then (1 : ℝ) else 0) + c n| ≤ 3 / 2 := by
      split_ifs
      · linarith [abs_add_le (1 : ℝ) (c n), abs_one (α := ℝ)]
      · rw [zero_add]; linarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hf_sum : Summable (fun n : ℕ => |PowerSeries.coeff n (H * e)| * ρ ^ n) :=
    summable_norm_mul_R hρ0.le hHsum he_sum
  have hf_dec : DecaysAtPS f ρ := by
    have h1 := hf_sum.tendsto_atTop_zero
    refine h1.congr fun n => ?_
    rw [← hf_map, PowerSeries.coeff_map]; simp
  have he_nz : ∀ z : ℂ, ‖z‖ ≤ ρ → evalR e z ≠ 0 := by
    intro z hz
    have hsum_e := summable_evalR_of_summable he_sum hz
    have he_eq : evalR e z = 1 + ∑' k : ℕ, ((c (N + k) : ℝ) : ℂ) * z ^ (N + k) := by
      unfold evalR
      rw [← hsum_e.sum_add_tsum_nat_add N]
      have hhead : ∑ n ∈ Finset.range N, ((PowerSeries.coeff n e : ℝ) : ℂ) * z ^ n = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp [he_coeff 0, c, roundCoeffAux_lt H N 0 (by omega)]
        · intro n hn hn0
          rw [he_coeff n, if_neg hn0, zero_add]
          have hc0 : c n = 0 := roundCoeffAux_lt H N n (Finset.mem_range.mp hn)
          rw [hc0]; simp
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [hhead]
      congr 1
      refine tsum_congr fun k => ?_
      rw [add_comm k N, he_coeff (N + k), if_neg (by omega), zero_add]
    have htail_lt : ‖∑' k : ℕ, ((c (N + k) : ℝ) : ℂ) * z ^ (N + k)‖ < 1 := by
      have hgeom := (summable_geometric_of_lt_one hρ0.le hρ1).mul_left ((1 / 2) * ρ ^ N)
      have hle : ∀ k : ℕ, ‖((c (N + k) : ℝ) : ℂ) * z ^ (N + k)‖ ≤ (1 / 2) * ρ ^ N * ρ ^ k := fun k => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, pow_add]
        have h1 : |c (N + k)| ≤ 1 / 2 := abs_roundCoeffAux_le_half H N (N + k)
        have h2 : ‖z‖ ^ N * ‖z‖ ^ k ≤ ρ ^ N * ρ ^ k :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz N) (pow_le_pow_left₀ (norm_nonneg z) hz k)
            (by positivity) (by positivity)
        calc |c (N + k)| * (‖z‖ ^ N * ‖z‖ ^ k) ≤ (1 / 2) * (ρ ^ N * ρ ^ k) :=
              mul_le_mul h1 h2 (by positivity) (by norm_num)
          _ = _ := by ring
      have htsum_norm : Summable (fun k : ℕ => ‖((c (N + k) : ℝ) : ℂ) * z ^ (N + k)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hgeom
      calc ‖∑' k : ℕ, ((c (N + k) : ℝ) : ℂ) * z ^ (N + k)‖
          ≤ ∑' k : ℕ, ‖((c (N + k) : ℝ) : ℂ) * z ^ (N + k)‖ := norm_tsum_le_tsum_norm htsum_norm
        _ ≤ ∑' k : ℕ, ((1 / 2) * ρ ^ N * ρ ^ k) := htsum_norm.tsum_le_tsum hle hgeom
        _ = (1 / 2) * ρ ^ N * (1 - ρ)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0.le hρ1]
        _ < 1 := by
            rw [← div_eq_mul_inv, div_lt_one (by linarith)]
            linarith
    rw [he_eq]
    intro h0
    have h1 : ∑' k : ℕ, ((c (N + k) : ℝ) : ℂ) * z ^ (N + k) = -1 := eq_neg_of_add_eq_zero_right h0
    rw [h1, norm_neg, norm_one] at htail_lt
    exact lt_irrefl 1 htail_lt
  exact ⟨f, e, hf0, hf_map, he_sum, he_nz, hf_dec⟩

private lemma exists_complex_prime {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {x : ℂ} (hx0 : 0 < ‖x‖) (hxr : ‖x‖ ≤ r) :
    ∃ f : PowerSeries ℤ,
      PowerSeries.coeff 0 f = 1 ∧
      DecaysAtPS f ((r + 1) / 2) ∧
      (∀ z : ℂ, ‖z‖ ≤ (r + 1) / 2 → (evalZ f z = 0 ↔ z = x ∨ z = conj x)) ∧
      deriv (evalZ f) x ≠ 0 ∧
      (∀ g : PowerSeries ℤ, (∃ r₂ : ℝ, r < r₂ ∧ DecaysAtPS g r₂) →
        (evalZ g x = 0 ↔ ∃ q : PowerSeries ℤ, (∃ r₃ : ℝ, r < r₃ ∧ DecaysAtPS q r₃) ∧ g = f * q)) := by
  set ρ : ℝ := (r + 1) / 2
  have hrρ : r < ρ := by dsimp [ρ]; linarith
  have hρ0 : 0 < ρ := hr0.trans hrρ
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp hx0.ne'
  have hst_ne : conj x ≠ 0 := by simpa using hx_ne
  let gMin : PowerSeries ℝ :=
    if x.im = 0 then
      1 - PowerSeries.C (1 / x.re) * PowerSeries.X
    else
      1 - PowerSeries.C (2 * x.re / ‖x‖ ^ 2) * PowerSeries.X + PowerSeries.C (1 / ‖x‖ ^ 2) * PowerSeries.X ^ 2
  have hg0 : PowerSeries.coeff 0 gMin = 1 := by
    dsimp [gMin]; split_ifs <;> simp
  have hg_sum : ∀ R : ℝ, 0 ≤ R → Summable (fun n : ℕ => |PowerSeries.coeff n gMin| * R ^ n) := by
    intro R _
    refine summable_of_ne_finset_zero (s := Finset.range 3) fun n hn => ?_
    have hn3 : 3 ≤ n := by simpa [Finset.mem_range] using hn
    have hcz : PowerSeries.coeff n gMin = 0 := by
      dsimp [gMin]
      split_ifs
      · simp [PowerSeries.coeff_one, PowerSeries.coeff_X, show n ≠ 0 by omega, show n ≠ 1 by omega]
      · have hX2 : PowerSeries.coeff n (PowerSeries.X ^ 2 : PowerSeries ℝ) = 0 := by
          rw [PowerSeries.coeff_X_pow, if_neg (by omega)]
        simp [PowerSeries.coeff_one, PowerSeries.coeff_X, hX2, show n ≠ 0 by omega, show n ≠ 1 by omega]
    rw [hcz, abs_zero, zero_mul]
  have hg_eval : ∀ z : ℂ,
      evalR gMin z = if x.im = 0 then 1 - z / x else (1 - z / x) * (1 - z / conj x) := by
    intro z
    unfold evalR
    rw [tsum_eq_sum (s := Finset.range 3)]
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      dsimp [gMin]
      split_ifs with him
      · have hxr_eq : x = (x.re : ℂ) := Complex.ext rfl (by simp [him])
        have hxr_ne : x.re ≠ 0 := fun h0 => hx_ne (by rw [hxr_eq, h0]; simp)
        have hc0 : PowerSeries.coeff 0 (1 - PowerSeries.C (1 / x.re) * PowerSeries.X) = 1 := by simp
        have hc1 : PowerSeries.coeff 1 (1 - PowerSeries.C (1 / x.re) * PowerSeries.X) = -(1 / x.re) := by simp
        have hc2 : PowerSeries.coeff 2 (1 - PowerSeries.C (1 / x.re) * PowerSeries.X) = 0 := by
          simp [PowerSeries.coeff_one, PowerSeries.coeff_X]
        rw [hc0, hc1, hc2]
        conv_rhs => rw [hxr_eq]
        simp only [Complex.ofReal_one, pow_zero, mul_one, Complex.ofReal_neg, Complex.ofReal_div,
          pow_one, Complex.ofReal_zero, zero_mul, add_zero]
        field_simp [show (x.re : ℂ) ≠ 0 by exact_mod_cast hxr_ne]; ring
      · have hmul_star : x * conj x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hadd_star : x + conj x = ((2 * x.re : ℝ) : ℂ) := by
          simpa [two_mul] using Complex.add_conj x
        have hc0 : PowerSeries.coeff 0 (1 - PowerSeries.C (2 * x.re / ‖x‖ ^ 2) * PowerSeries.X +
            PowerSeries.C (1 / ‖x‖ ^ 2) * PowerSeries.X ^ 2) = 1 := by simp
        have hc1 : PowerSeries.coeff 1 (1 - PowerSeries.C (2 * x.re / ‖x‖ ^ 2) * PowerSeries.X +
            PowerSeries.C (1 / ‖x‖ ^ 2) * PowerSeries.X ^ 2) = -(2 * x.re / ‖x‖ ^ 2) := by
          simp [PowerSeries.coeff_X_pow]
        have hc2 : PowerSeries.coeff 2 (1 - PowerSeries.C (2 * x.re / ‖x‖ ^ 2) * PowerSeries.X +
            PowerSeries.C (1 / ‖x‖ ^ 2) * PowerSeries.X ^ 2) = 1 / ‖x‖ ^ 2 := by
          simp [PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
        rw [hc0, hc1, hc2]
        have hcalc : (1 - z / x) * (1 - z / conj x) =
            1 - (x + conj x) / (x * conj x) * z + 1 / (x * conj x) * z ^ 2 := by
          field_simp [hx_ne, hst_ne]; ring
        rw [hcalc, hadd_star, hmul_star]
        push_cast; ring
    · intro n hn
      have hn3 : 3 ≤ n := by simpa [Finset.mem_range] using hn
      have hcz : PowerSeries.coeff n gMin = 0 := by
        dsimp [gMin]; split_ifs
        · simp [PowerSeries.coeff_one, PowerSeries.coeff_X, show n ≠ 0 by omega, show n ≠ 1 by omega]
        · have hX2 : PowerSeries.coeff n (PowerSeries.X ^ 2 : PowerSeries ℝ) = 0 := by
            rw [PowerSeries.coeff_X_pow, if_neg (by omega)]
          simp [PowerSeries.coeff_one, PowerSeries.coeff_X, hX2, show n ≠ 0 by omega, show n ≠ 1 by omega]
      simp [hcz]
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one (show 0 < 2 * (1 - ρ) by linarith) hρ1
  set N : ℕ := max 1 N0
  have hN1 : 1 ≤ N := le_max_left 1 N0
  have hNρ : ρ ^ N < 2 * (1 - ρ) :=
    (pow_le_pow_of_le_one hρ0.le hρ1.le (le_max_right 1 N0)).trans_lt hN0
  obtain ⟨H, E, hH0, hHlt, hHsum, hEcont, hHE⟩ := zero_leading_by_exp N hg0 hg_sum
  obtain ⟨f, e, hf0, hf_map, he_sum, he_nz, hf_dec⟩ :=
    harbater_round hρ0 hρ1 hN1 hNρ hH0 hHlt (hHsum ρ hρ0.le)
  have hf_eval : ∀ z : ℂ, ‖z‖ ≤ ρ → evalZ f z = evalR gMin z * (E z * evalR e z) := by
    intro z hz
    rw [evalZ_eq_evalR, hf_map, evalR_mul_of_summable hρ0.le (hHsum ρ hρ0.le) he_sum hz, (hHE z).1]
    ring
  have hU_nz : ∀ z : ℂ, ‖z‖ ≤ ρ → E z * evalR e z ≠ 0 := fun z hz =>
    mul_ne_zero (hHE z).2 (he_nz z hz)
  have hf_zero_iff : ∀ z : ℂ, ‖z‖ ≤ ρ → (evalZ f z = 0 ↔ z = x ∨ z = conj x) := by
    intro z hz
    rw [hf_eval z hz, mul_eq_zero, or_iff_left (hU_nz z hz), hg_eval z]
    split_ifs with him
    · have hst : conj x = x := Complex.ext rfl (by simp [him])
      rw [hst, or_self, sub_eq_zero, eq_comm, div_eq_one_iff_eq hx_ne]
    · rw [mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm, div_eq_one_iff_eq hx_ne,
        eq_comm (a := (1 : ℂ)), div_eq_one_iff_eq hst_ne]
  have he_cont : ContinuousOn (evalR e) (Metric.ball 0 ρ) := by
    have he_decC : Tendsto (fun n : ℕ => ‖PowerSeries.coeff n (e.map Complex.ofRealHom)‖ * ρ ^ n) atTop (nhds 0) := by
      simpa [PowerSeries.coeff_map] using he_sum.tendsto_atTop_zero
    have hball := (hasFPowerSeriesOnBall_evalC hρ0 he_decC).analyticOnNhd.continuousOn
    have hset : Metric.ball (0 : ℂ) ρ = Metric.eball (0 : ℂ) (ENNReal.ofReal ρ) := by
      ext z
      simp only [Metric.mem_ball, Metric.mem_eball, dist_zero_right, edist_zero_right, eNorm_eq_nnNorm,
        ENNReal.ofReal_eq_coe_nnreal hρ0.le]
      exact_mod_cast Iff.rfl
    have hfn : (fun z : ℂ => ∑' n : ℕ, PowerSeries.coeff n (e.map Complex.ofRealHom) * z ^ n) = evalR e := by
      funext z; unfold evalR; refine tsum_congr fun n => ?_; simp [PowerSeries.coeff_map]
    rwa [← hset, hfn] at hball
  have hU_cont : ∀ w ∈ Metric.ball (0 : ℂ) ρ, ContinuousAt (fun z => E z * evalR e z) w := fun w hw =>
    hEcont.continuousAt.mul (he_cont.continuousAt (Metric.isOpen_ball.mem_nhds hw))
  have hderiv_at_root : ∀ w : ℂ, (w = x ∨ w = conj x) → deriv (evalZ f) w ≠ 0 := by
    intro w hw
    have hw_norm : ‖w‖ ≤ r := by
      rcases hw with rfl | rfl
      · exact hxr
      · simpa using hxr
    have hw_ball : w ∈ Metric.ball (0 : ℂ) ρ := by
      rw [Metric.mem_ball, dist_zero_right]; exact hw_norm.trans_lt hrρ
    have hw_ne : w ≠ 0 := by
      rcases hw with rfl | rfl
      · exact hx_ne
      · exact hst_ne
    let V : ℂ → ℂ := fun z =>
      (if x.im = 0 then (1 : ℂ) else if w = x then 1 - z / conj x else 1 - z / x) * (E z * evalR e z)
    have hV_cont : ContinuousAt V w := by
      dsimp [V]
      refine ContinuousAt.mul ?_ (hU_cont w hw_ball)
      split_ifs <;> fun_prop
    have hV_nz : V w ≠ 0 := by
      dsimp [V]
      refine mul_ne_zero ?_ (hU_nz w (hw_norm.trans hrρ.le))
      split_ifs with him hwx
      · exact one_ne_zero
      · subst hwx
        rw [sub_ne_zero, ne_comm, ne_eq, div_eq_one_iff_eq hst_ne]
        intro heq
        have := congrArg Complex.im heq
        simp only [Complex.conj_im] at this
        exact him (by linarith)
      · have hws : w = conj x := hw.resolve_left hwx
        subst hws
        rw [sub_ne_zero, ne_comm, ne_eq, div_eq_one_iff_eq hx_ne]
        intro heq
        have := congrArg Complex.im heq
        simp only [Complex.conj_im] at this
        exact him (by linarith)
    have hslope : Tendsto (slope (evalZ f) w) (𝓝[≠] w) (𝓝 (-(1 / w) * V w)) := by
      have hfw0 : evalZ f w = 0 := (hf_zero_iff w (hw_norm.trans hrρ.le)).mpr hw
      have htend : Tendsto (fun z => -(1 / w) * V z) (𝓝[≠] w) (𝓝 (-(1 / w) * V w)) :=
        (continuousAt_const.mul hV_cont).tendsto.mono_left nhdsWithin_le_nhds
      refine htend.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hw_ball), self_mem_nhdsWithin] with z hz hzw
      have hz_le : ‖z‖ ≤ ρ := by rw [Metric.mem_ball, dist_zero_right] at hz; exact hz.le
      have hne_sub : z - w ≠ 0 := sub_ne_zero.mpr hzw
      rw [slope_def_field, hfw0, sub_zero, hf_eval z hz_le, hg_eval z]
      dsimp [V]
      split_ifs with him hwx
      · have hwx' : w = x := by
          rcases hw with rfl | rfl
          · rfl
          · exact Complex.ext rfl (by simp [him])
        subst hwx'
        field_simp [hne_sub, hx_ne]; ring
      · subst hwx
        field_simp [hne_sub, hx_ne, hst_ne]; ring
      · have hws : w = conj x := hw.resolve_left hwx
        subst hws
        field_simp [hne_sub, hx_ne, hst_ne]; ring
    have hhd : HasDerivAt (evalZ f) (-(1 / w) * V w) w :=
      hasDerivAt_iff_tendsto_slope.mpr hslope
    rw [hhd.deriv]
    exact mul_ne_zero (neg_ne_zero.mpr (one_div_ne_zero hw_ne)) hV_nz
  refine ⟨f, hf0, hf_dec, hf_zero_iff, hderiv_at_root x (Or.inl rfl), ?_⟩
  intro g ⟨r₂, hr₂, hg_dec⟩
  constructor
  · intro hgx
    have hf_unit : IsUnit f := (PowerSeries.isUnit_iff_constantCoeff).mpr (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, hf0]; exact isUnit_one)
    obtain ⟨u_f, hu_f⟩ := hf_unit
    set q : PowerSeries ℤ := g * ((u_f⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
    have hgfq : g = f * q := by
      dsimp [q]; rw [← hu_f, mul_comm (u_f : PowerSeries ℤ), mul_assoc, Units.inv_mul, mul_one]
    have hf_ne : f ≠ 0 := fun h0 => by
      have := congrArg (PowerSeries.coeff 0) h0; simp [hf0] at this
    set ρ' : ℝ := min ρ r₂
    have hrρ' : r < ρ' := lt_min hrρ hr₂
    have hρ'0 : 0 < ρ' := hr0.trans hrρ'
    set R : ℝ := (r + ρ') / 2
    have hrR : r < R := by dsimp [R]; linarith
    have hRρ' : R < ρ' := by dsimp [R]; linarith
    have hR0 : 0 < R := hr0.trans hrR
    have hf_dec' : DecaysAtPS f ρ' := decaysAtPS_mono hρ'0 (min_le_left ρ r₂) hf_dec
    have hg_dec' : DecaysAtPS g ρ' := decaysAtPS_mono hρ'0 (min_le_right ρ r₂) hg_dec
    have hf_an := analyticOnNhd_evalZ hρ'0 hf_dec'
    have hg_an := analyticOnNhd_evalZ hρ'0 hg_dec'
    have hg_st : evalZ g (conj x) = 0 := by
      rw [evalZ_star hρ'0 hg_dec' (hxr.trans_lt hrρ'), hgx, map_zero]
    let Q : ℂ → ℂ := fun z =>
      if z = x then deriv (evalZ g) x / deriv (evalZ f) x
      else if z = conj x then deriv (evalZ g) (conj x) / deriv (evalZ f) (conj x)
      else evalZ g z / evalZ f z
    have hQ_lim : ∀ w : ℂ, (w = x ∨ w = conj x) →
        Tendsto (fun z => evalZ g z / evalZ f z) (𝓝[≠] w) (𝓝 (deriv (evalZ g) w / deriv (evalZ f) w)) := by
      intro w hw
      have hw_norm : ‖w‖ ≤ r := by rcases hw with rfl | rfl <;> simpa using hxr
      have hw_ball : w ∈ Metric.ball (0 : ℂ) ρ' := by
        rw [Metric.mem_ball, dist_zero_right]; exact hw_norm.trans_lt hrρ'
      have hgw0 : evalZ g w = 0 := by rcases hw with rfl | rfl; exact hgx; exact hg_st
      have hfw0 : evalZ f w = 0 := (hf_zero_iff w (hw_norm.trans hrρ.le)).mpr hw
      have hdg := (hg_an w hw_ball).differentiableAt.hasDerivAt
      have hdf := (hf_an w hw_ball).differentiableAt.hasDerivAt
      have hsg : Tendsto (slope (evalZ g) w) (𝓝[≠] w) (𝓝 (deriv (evalZ g) w)) :=
        hasDerivAt_iff_tendsto_slope.mp hdg
      have hsf : Tendsto (slope (evalZ f) w) (𝓝[≠] w) (𝓝 (deriv (evalZ f) w)) :=
        hasDerivAt_iff_tendsto_slope.mp hdf
      have hdiv := hsg.div hsf (hderiv_at_root w hw)
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hzw
      have hne : z - w ≠ 0 := sub_ne_zero.mpr hzw
      change slope (evalZ g) w z / slope (evalZ f) w z = evalZ g z / evalZ f z
      rw [slope_def_field, slope_def_field, hgw0, hfw0, sub_zero, sub_zero]
      exact div_div_div_cancel_right₀ hne _ _
    have hQ_cont : ContinuousOn Q (Metric.closedBall 0 R) := by
      intro w hw
      have hw_norm : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      have hw_ball : w ∈ Metric.ball (0 : ℂ) ρ' := by
        rw [Metric.mem_ball, dist_zero_right]; exact hw_norm.trans_lt hRρ'
      by_cases hwx : w = x ∨ w = conj x
      · have hQw : Q w = deriv (evalZ g) w / deriv (evalZ f) w := by
          dsimp [Q]
          rcases hwx with hwx' | hwx'
          · rw [ite_eq_left hwx', hwx']
          · by_cases hst : conj x = x
            · rw [hwx', ite_eq_left hst, hst]
            · rw [hwx', ite_eq_right hst, ite_eq_left rfl]
        have ht : Tendsto Q (𝓝[≠] w) (𝓝 (Q w)) := by
          rw [hQw]
          refine (hQ_lim w hwx).congr' ?_
          have hsep : ∀ᶠ z in 𝓝[≠] w, z ≠ x ∧ z ≠ conj x := by
            rcases hwx with hwx' | hwx'
            · rw [hwx']
              by_cases hst : conj x = x
              · filter_upwards [self_mem_nhdsWithin] with z hz; exact ⟨hz, by rw [hst]; exact hz⟩
              · filter_upwards [self_mem_nhdsWithin,
                  nhdsWithin_le_nhds (isOpen_ne.mem_nhds (Ne.symm hst))] with z hz1 hz2
                exact ⟨hz1, hz2⟩
            · rw [hwx']
              by_cases hst : conj x = x
              · filter_upwards [self_mem_nhdsWithin] with z hz; exact ⟨by rw [← hst]; exact hz, hz⟩
              · filter_upwards [self_mem_nhdsWithin,
                  nhdsWithin_le_nhds (isOpen_ne.mem_nhds hst)] with z hz1 hz2
                exact ⟨hz2, hz1⟩
          filter_upwards [hsep] with z hz
          dsimp [Q]; rw [ite_eq_right hz.1, ite_eq_right hz.2]
        have hcont_at : ContinuousAt Q w := by
          rw [Metric.continuousAt_iff]
          intro ε hε
          rw [Metric.tendsto_nhdsWithin_nhds] at ht
          obtain ⟨δ, hδ0, hδ⟩ := ht ε hε
          refine ⟨δ, hδ0, fun z hz => ?_⟩
          by_cases hzw : z = w
          · subst hzw; simpa using hε
          · exact hδ hzw hz
        exact hcont_at.continuousWithinAt
      · push Not at hwx
        have hfw_nz : evalZ f w ≠ 0 := by
          intro h0
          have := (hf_zero_iff w (hw_norm.trans (hRρ'.trans_le (min_le_left ρ r₂)).le)).mp h0
          rcases this with rfl | rfl
          · exact hwx.1 rfl
          · exact hwx.2 rfl
        have hdiv_cont : ContinuousAt (fun z => evalZ g z / evalZ f z) w :=
          (hg_an w hw_ball).continuousAt.div (hf_an w hw_ball).continuousAt hfw_nz
        have hQ_eq : Q =ᶠ[𝓝 w] fun z => evalZ g z / evalZ f z := by
          filter_upwards [isOpen_ne.mem_nhds hwx.1, isOpen_ne.mem_nhds hwx.2] with z hz1 hz2
          dsimp [Q]; rw [if_neg hz1, if_neg hz2]
        exact (hdiv_cont.congr hQ_eq.symm).continuousWithinAt
    have hQ_diff : ∀ z ∈ Metric.ball (0 : ℂ) R \ ({x, conj x} : Set ℂ), DifferentiableAt ℂ Q z := by
      intro z ⟨hz_ball, hz_not⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz_not
      have hz_norm : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
      have hz_ball' : z ∈ Metric.ball (0 : ℂ) ρ' := by
        rw [Metric.mem_ball, dist_zero_right]; exact hz_norm.trans hRρ'
      have hfz_nz : evalZ f z ≠ 0 := by
        intro h0
        have := (hf_zero_iff z (hz_norm.le.trans (hRρ'.trans_le (min_le_left ρ r₂)).le)).mp h0
        rcases this with rfl | rfl
        · exact hz_not.1 rfl
        · exact hz_not.2 rfl
      have hdiv_diff : DifferentiableAt ℂ (fun w => evalZ g w / evalZ f w) z :=
        (hg_an z hz_ball').differentiableAt.div (hf_an z hz_ball').differentiableAt hfz_nz
      have hQ_eq : Q =ᶠ[𝓝 z] fun w => evalZ g w / evalZ f w := by
        filter_upwards [isOpen_ne.mem_nhds hz_not.1, isOpen_ne.mem_nhds hz_not.2] with w hw1 hw2
        dsimp [Q]; rw [if_neg hw1, if_neg hw2]
      exact hdiv_diff.congr_of_eventuallyEq hQ_eq
    have hs_count : ({x, conj x} : Set ℂ).Countable :=
      ((Set.finite_singleton (conj x)).insert x).countable
    let RNN : NNReal := ⟨R, hR0.le⟩
    have hpQ := Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable
      (R := RNN) hs_count hQ_cont hQ_diff (by exact_mod_cast hR0)
    have hRNN_eq : (RNN : ENNReal) = ENNReal.ofReal R := (ENNReal.ofReal_eq_coe_nnreal hR0.le).symm
    rw [hRNN_eq] at hpQ
    have hmul_Q : ∀ z ∈ Metric.ball (0 : ℂ) R, evalZ f z * Q z = evalZ g z := by
      intro z hz
      have hz_norm : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
      by_cases hzx : z = x
      · rw [hzx, (hf_zero_iff x (hxr.trans hrρ.le)).mpr (Or.inl rfl), zero_mul, hgx]
      · by_cases hzs : z = conj x
        · rw [hzs, (hf_zero_iff (conj x) (by simpa using hxr.trans hrρ.le)).mpr (Or.inr rfl), zero_mul, hg_st]
        · dsimp [Q]; rw [ite_eq_right hzx, ite_eq_right hzs]
          have hfz_nz : evalZ f z ≠ 0 := by
            intro h0
            have := (hf_zero_iff z (hz_norm.le.trans (hRρ'.trans_le (min_le_left ρ r₂)).le)).mp h0
            rcases this with rfl | rfl
            · exact hzx rfl
            · exact hzs rfl
          exact mul_div_cancel₀ _ hfz_nz
    obtain ⟨r₃, hr₃, hq_dec⟩ := quotient_decays_of_analytic_quotient hr0 hrR hRρ' hf_ne hf_dec' hg_dec' hgfq hpQ hmul_Q
    exact ⟨q, ⟨r₃, hr₃, hq_dec⟩, hgfq⟩
  · rintro ⟨q, ⟨r₃, hr₃, hq_dec⟩, rfl⟩
    set ρ' : ℝ := min ρ r₃
    have hrρ' : r < ρ' := lt_min hrρ hr₃
    have hρ'0 : 0 < ρ' := hr0.trans hrρ'
    rw [evalZ_mul_of_decays hρ'0 (decaysAtPS_mono hρ'0 (min_le_left ..) hf_dec)
      (decaysAtPS_mono hρ'0 (min_le_right ..) hq_dec) (hxr.trans_lt hrρ'),
      (hf_zero_iff x (hxr.trans hrρ.le)).mpr (Or.inl rfl), zero_mul]

/-! ## Section 3: Stripping all complex zeros in the closed disk of radius r -/

private lemma finite_zeros_in_closedBall {r ρ : ℝ} (hr0 : 0 < r) (hrρ : r < ρ)
    {f : PowerSeries ℤ} (hf0 : PowerSeries.coeff 0 f ≠ 0) (hf : DecaysAtPS f ρ) :
    ({z : ℂ | ‖z‖ ≤ r ∧ evalZ f z = 0}).Finite ∧
    (∀ z ∈ Metric.ball (0 : ℂ) ρ, analyticOrderAt (evalZ f) z ≠ ⊤) := by
  have hρ0 : 0 < ρ := hr0.trans hrρ
  have hf_an := analyticOnNhd_evalZ hρ0 hf
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by simp [Metric.mem_ball, hρ0]
  have hf0_ne : evalZ f 0 ≠ 0 := by rw [evalZ_zero]; exact_mod_cast hf0
  have hord_ne_top : ∀ z ∈ Metric.ball (0 : ℂ) ρ, analyticOrderAt (evalZ f) z ≠ ⊤ := by
    intro z hz htop
    have hfreq : ∀ᶠ w in 𝓝 z, evalZ f w = 0 := analyticOrderAt_eq_top.mp htop
    have hzero_on := hf_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) ρ).isPreconnected hz (hfreq.filter_mono nhdsWithin_le_nhds).frequently
    exact hf0_ne (hzero_on h0_mem)
  refine ⟨?_, hord_ne_top⟩
  have hS_closed : IsClosed {z : ℂ | ‖z‖ ≤ r ∧ evalZ f z = 0} := by
    have h1 : {z : ℂ | ‖z‖ ≤ r ∧ evalZ f z = 0} =
        Metric.closedBall (0 : ℂ) r ∩ (evalZ f) ⁻¹' {0} := by
      ext z; simp [Metric.mem_closedBall, dist_zero_right]
    rw [h1]
    have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) ρ := Metric.closedBall_subset_ball hrρ
    exact (hf_an.continuousOn.mono hsub).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
  have hS_comp : IsCompact {z : ℂ | ‖z‖ ≤ r ∧ evalZ f z = 0} :=
    (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset hS_closed (fun z hz => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz.1)
  have hS_disc : ∀ z ∈ {z : ℂ | ‖z‖ ≤ r ∧ evalZ f z = 0},
      ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ U ∩ {w : ℂ | ‖w‖ ≤ r ∧ evalZ f w = 0} = {z} := by
    intro z hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) ρ := by
      rw [Metric.mem_ball, dist_zero_right]; exact hz.1.trans_lt hrρ
    have hloc : ∀ᶠ w in 𝓝[≠] z, evalZ f w ≠ 0 := by
      rcases (hf_an z hz_ball).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
      · exact absurd (analyticOrderAt_eq_top.mpr h0) (hord_ne_top z hz_ball)
      · exact hne
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hloc
    obtain ⟨ε, hε0, hε⟩ := hloc
    refine ⟨Metric.ball z ε, Metric.isOpen_ball, Metric.mem_ball_self hε0, ?_⟩
    ext w
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hw_ball, hw_S⟩
      by_contra hne
      exact hε (Metric.mem_ball.mp hw_ball) hne hw_S.2
    · rintro rfl; exact ⟨Metric.mem_ball_self hε0, hz⟩
  choose U hU_open hU_mem hU_eq using fun (z : {z : ℂ | ‖z‖ ≤ r ∧ evalZ f z = 0}) => hS_disc z.1 z.2
  obtain ⟨t, ht⟩ := hS_comp.elim_finite_subcover (fun z : {z : ℂ | ‖z‖ ≤ r ∧ evalZ f z = 0} => U z)
    (fun z => hU_open z) (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hU_mem ⟨z, hz⟩⟩)
  refine (t.image Subtype.val).finite_toSet.subset fun z hz => ?_
  have hmem := ht hz
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨y, hy_t, hz_Uy⟩ := hmem
  have hzy : z = y.1 := by
    have : z ∈ U y ∩ {w : ℂ | ‖w‖ ≤ r ∧ evalZ f w = 0} := ⟨hz_Uy, hz⟩
    rw [hU_eq y] at this
    exact Set.mem_singleton_iff.mp this
  rw [hzy]
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy_t)

private lemma strip_complex_zeros {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ (M : ℕ) (f₀ : PowerSeries ℤ) (ρ : ℝ),
      r < ρ → PowerSeries.coeff 0 f₀ ≠ 0 → DecaysAtPS f₀ ρ →
      (∀ (S : Finset ℂ), (∀ z : ℂ, z ∈ S ↔ ‖z‖ ≤ r ∧ evalZ f₀ z = 0) →
        (∑ z ∈ S, analyticOrderNatAt (evalZ f₀) z) ≤ M) →
      ∃ (f u : PowerSeries ℤ),
        PowerSeries.coeff 0 u = 1 ∧
        f₀ = u * f ∧
        (∃ r₁ : ℝ, r < r₁ ∧ DecaysAtPS f r₁) ∧
        (∀ z : ℂ, ‖z‖ ≤ r → evalZ f z ≠ 0) := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro f₀ ρ hrρ hf0 hf_dec hM
    have hρ0 : 0 < ρ := hr0.trans hrρ
    obtain ⟨hfin, hne_top⟩ := finite_zeros_in_closedBall hr0 hrρ hf0 hf_dec
    let S : Finset ℂ := hfin.toFinset
    have hS_iff : ∀ z : ℂ, z ∈ S ↔ ‖z‖ ≤ r ∧ evalZ f₀ z = 0 := fun z => by
      simp [S]
    by_cases hS_empty : S = ∅
    · refine ⟨f₀, 1, by simp, by simp, ⟨ρ, hrρ, hf_dec⟩, ?_⟩
      intro z hz hfz0
      have : z ∈ S := (hS_iff z).mpr ⟨hz, hfz0⟩
      rw [hS_empty] at this
      exact Finset.notMem_empty z this
    · obtain ⟨α, hα_S⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty
      obtain ⟨hα_r, hα_zero⟩ := (hS_iff α).mp hα_S
      have hα_ne0 : α ≠ 0 := by
        intro h0; subst h0
        rw [evalZ_zero] at hα_zero
        exact hf0 (by exact_mod_cast hα_zero)
      have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα_ne0
      obtain ⟨h, hh0, hh_dec, hh_zeros, hh_deriv, hh_div⟩ :=
        exists_complex_prime hr0 hr1 hα_pos hα_r
      obtain ⟨f₁, ⟨r₁, hr₁, hf1_dec⟩, hf0_eq⟩ := (hh_div f₀ ⟨ρ, hrρ, hf_dec⟩).mp hα_zero
      have hf1_0 : PowerSeries.coeff 0 f₁ ≠ 0 := by
        intro h0; apply hf0
        rw [hf0_eq]
        simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, h0, mul_zero]
      set ρ' : ℝ := min ρ (min ((r + 1) / 2) r₁)
      have hrρ' : r < ρ' := lt_min hrρ (lt_min (by linarith) hr₁)
      have hρ'0 : 0 < ρ' := hr0.trans hrρ'
      have hh_dec' : DecaysAtPS h ρ' := decaysAtPS_mono hρ'0 ((min_le_right ..).trans (min_le_left ..)) hh_dec
      have hf1_dec' : DecaysAtPS f₁ ρ' := decaysAtPS_mono hρ'0 ((min_le_right ..).trans (min_le_right ..)) hf1_dec
      have hh_an := analyticOnNhd_evalZ hρ'0 hh_dec'
      have hf1_an := analyticOnNhd_evalZ hρ'0 hf1_dec'
      have hord_add : ∀ z : ℂ, ‖z‖ ≤ r →
          analyticOrderAt (evalZ f₀) z = analyticOrderAt (evalZ h) z + analyticOrderAt (evalZ f₁) z := by
        intro z hz
        have hz_ball : z ∈ Metric.ball (0 : ℂ) ρ' := by
          rw [Metric.mem_ball, dist_zero_right]; exact hz.trans_lt hrρ'
        have hloc : evalZ f₀ =ᶠ[𝓝 z] fun w => evalZ h w * evalZ f₁ w := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball] with w hw
          rw [Metric.mem_ball, dist_zero_right] at hw
          rw [hf0_eq, evalZ_mul_of_decays hρ'0 hh_dec' hf1_dec' hw]
        rw [analyticOrderAt_congr hloc]
        exact analyticOrderAt_smul (hh_an z hz_ball) (hf1_an z hz_ball)
      have hα_ball' : α ∈ Metric.ball (0 : ℂ) ρ' := by
        rw [Metric.mem_ball, dist_zero_right]; exact hα_r.trans_lt hrρ'
      have hα_h_ord : analyticOrderAt (evalZ h) α = 1 := by
        have h1 : evalZ h α = 0 := (hh_zeros α (hα_r.trans (by linarith))).mpr (Or.inl rfl)
        exact (hh_an α hα_ball').analyticOrderAt_eq_one_of_zero_deriv_ne_zero h1 hh_deriv
      obtain ⟨hfin1, hne_top1⟩ := finite_zeros_in_closedBall hr0 hrρ' hf1_0 hf1_dec'
      let S₁ : Finset ℂ := hfin1.toFinset
      have hS1_sub : S₁ ⊆ S := by
        intro z hz
        have hz' : ‖z‖ ≤ r ∧ evalZ f₁ z = 0 := by simpa [S₁] using hz
        refine (hS_iff z).mpr ⟨hz'.1, ?_⟩
        rw [hf0_eq, evalZ_mul_of_decays hρ'0 hh_dec' hf1_dec' (hz'.1.trans_lt hrρ'), hz'.2, mul_zero]
      have hord_nat_le : ∀ z ∈ S, analyticOrderNatAt (evalZ f₁) z ≤ analyticOrderNatAt (evalZ f₀) z := by
        intro z hz
        have hz_r := ((hS_iff z).mp hz).1
        have hz_ball : z ∈ Metric.ball (0 : ℂ) ρ := by
          rw [Metric.mem_ball, dist_zero_right]; exact hz_r.trans_lt hrρ
        have hz_ball' : z ∈ Metric.ball (0 : ℂ) ρ' := by
          rw [Metric.mem_ball, dist_zero_right]; exact hz_r.trans_lt hrρ'
        have heq := hord_add z hz_r
        have hnt0 := hne_top z hz_ball
        have hnt1 := hne_top1 z hz_ball'
        have hnth : analyticOrderAt (evalZ h) z ≠ ⊤ := fun htop => by
          rw [htop, top_add] at heq; exact hnt0 heq
        rw [← Nat.cast_analyticOrderNatAt hnt0, ← Nat.cast_analyticOrderNatAt hnth,
          ← Nat.cast_analyticOrderNatAt hnt1, ← Nat.cast_add] at heq
        have hnat := Nat.cast_injective (R := ℕ∞) heq
        omega
      have hord_nat_lt : analyticOrderNatAt (evalZ f₁) α < analyticOrderNatAt (evalZ f₀) α := by
        have hα_ball : α ∈ Metric.ball (0 : ℂ) ρ := by
          rw [Metric.mem_ball, dist_zero_right]; exact hα_r.trans_lt hrρ
        have heq := hord_add α hα_r
        have hnt0 := hne_top α hα_ball
        have hnt1 := hne_top1 α hα_ball'
        rw [hα_h_ord, ← Nat.cast_analyticOrderNatAt hnt0, ← Nat.cast_analyticOrderNatAt hnt1] at heq
        have h1 : (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) := rfl
        rw [h1, ← Nat.cast_add] at heq
        have hnat := Nat.cast_injective (R := ℕ∞) heq
        omega
      have hsum_lt : (∑ z ∈ S₁, analyticOrderNatAt (evalZ f₁) z) < M := by
        have h1 : ∑ z ∈ S₁, analyticOrderNatAt (evalZ f₁) z ≤ ∑ z ∈ S, analyticOrderNatAt (evalZ f₁) z :=
          Finset.sum_le_sum_of_subset hS1_sub
        have h2 : ∑ z ∈ S, analyticOrderNatAt (evalZ f₁) z < ∑ z ∈ S, analyticOrderNatAt (evalZ f₀) z :=
          Finset.sum_lt_sum hord_nat_le ⟨α, hα_S, hord_nat_lt⟩
        exact (h1.trans_lt h2).trans_le (hM S hS_iff)
      obtain ⟨f, u₁, hu1_0, hf1_eq, hf_dec_out, hf_nz⟩ :=
        ih (∑ z ∈ S₁, analyticOrderNatAt (evalZ f₁) z) hsum_lt f₁ ρ' hrρ' hf1_0 hf1_dec' (fun S' hS' => by
          have hSe : S' = S₁ := by ext z; simp [hS', S₁]
          rw [hSe])
      refine ⟨f, h * u₁, ?_, ?_, hf_dec_out, hf_nz⟩
      · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, hh0, hu1_0, mul_one]
      · rw [hf0_eq, hf1_eq, mul_assoc]

/-! ## Section R: ring closure, inlined from the verified module GasFixedRadiusRing -/

namespace RingClosure

open Finset

private theorem shrink {f : LaurentSeries ℤ} {ρ s : ℝ} (hρ : 0 < ρ) (hle : ρ ≤ s)
    (h : DecaysAt f s) : DecaysAt f ρ :=
  squeeze_zero (fun _ => by positivity)
    (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hle n) (abs_nonneg _)) h

private theorem coeff_bound (f : LaurentSeries ℤ) {ρ : ℝ} (h : DecaysAt f ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℤ, i ∈ f.support → |(f.coeff i : ℝ)| * ρ ^ i ≤ C := by
  obtain ⟨A, hA⟩ := h.bddAbove_range
  let w := fun i : ℤ => |(f.coeff i : ℝ)| * ρ ^ i
  obtain ⟨B, hB⟩ := ((Set.finite_Icc f.order 0).image w).bddAbove
  refine ⟨max 0 (max A B), le_max_left .., fun i hi => (le_max_right ..).trans' ?_⟩
  by_cases hn : 0 ≤ i
  · lift i to ℕ using hn
    exact (le_max_left ..).trans' (by simpa only [zpow_natCast] using hA (Set.mem_range_self i))
  · exact (le_max_right ..).trans' (hB ⟨i, ⟨HahnSeries.order_le_of_coeff_ne_zero hi,
      le_of_not_ge hn⟩, rfl⟩)

private theorem convolution_bound (f g : LaurentSeries ℤ) {ρ A B : ℝ} (hρ : 0 < ρ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ i ∈ f.support, |(f.coeff i : ℝ)| * ρ ^ i ≤ A)
    (hg : ∀ i ∈ g.support, |(g.coeff i : ℝ)| * ρ ^ i ≤ B) (n : ℕ) :
    |((f * g).coeff (n : ℤ) : ℝ)| * ρ ^ n ≤
      ((n : ℝ) + ((1 - f.order - g.order).toNat : ℝ)) * (A * B) := by
  classical
  let s := Finset.antidiagonal f.isPWO_support g.isPWO_support (n : ℤ)
  have hc : s.card ≤ (Finset.Icc f.order ((n : ℤ) - g.order)).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨h₁, h₂, he⟩ := Finset.mem_antidiagonal.mp hp
      exact mem_Icc.mpr ⟨HahnSeries.order_le_of_coeff_ne_zero h₁,
        by have := HahnSeries.order_le_of_coeff_ne_zero (x := g) h₂; omega⟩
    · intro p hp q hq he
      have h₁ := (Finset.mem_antidiagonal.mp hp).2.2
      have h₂ := (Finset.mem_antidiagonal.mp hq).2.2
      exact Prod.ext he (by change p.1 = q.1 at he; omega)
  rw [Int.card_Icc] at hc
  have hcard : s.card ≤ n + (1 - f.order - g.order).toNat := by omega
  have hterm (p : ℤ × ℤ) (hp : p ∈ s) :
      |(f.coeff p.1 : ℝ) * (g.coeff p.2 : ℝ)| * ρ ^ n ≤ A * B := by
    obtain ⟨hi, hj, he⟩ := Finset.mem_antidiagonal.mp hp
    rw [abs_mul, ← zpow_natCast ρ n, ← he, zpow_add₀ hρ.ne']
    calc
      _ = (|(f.coeff p.1 : ℝ)| * ρ ^ p.1) * (|(g.coeff p.2 : ℝ)| * ρ ^ p.2) := by ring
      _ ≤ _ := mul_le_mul (hf _ hi) (hg _ hj) (by positivity) hA
  rw [HahnSeries.coeff_mul, Int.cast_sum]
  simp only [Int.cast_mul]
  calc
    _ ≤ (∑ p ∈ s, |(f.coeff p.1 : ℝ) * (g.coeff p.2 : ℝ)|) * ρ ^ n :=
      mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (s.card : ℝ) * (A * B) := by
      rw [sum_mul]
      simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hterm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hA hB)

private theorem product_decays (f g : LaurentSeries ℤ) {ρ t : ℝ} (ht : 0 < t) (hlt : t < ρ)
    (hf : DecaysAt f ρ) (hg : DecaysAt g ρ) : DecaysAt (f * g) t := by
  have hρ := ht.trans hlt
  obtain ⟨A, hA, hAf⟩ := coeff_bound f hf
  obtain ⟨B, hB, hBg⟩ := coeff_bound g hg
  let D : ℝ := (1 - f.order - g.order).toNat
  let q := t / ρ
  have hq : 0 ≤ q := (div_pos ht hρ).le
  have hq' : q < 1 := (div_lt_one hρ).mpr hlt
  have hlim := ((tendsto_self_mul_const_pow_of_lt_one hq hq').add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul D)).mul_const (A * B)
  apply squeeze_zero (fun _ => by positivity) _ (by simpa only [mul_zero, add_zero, zero_mul] using hlim)
  intro n
  calc
    _ = (|((f * g).coeff (n : ℤ) : ℝ)| * ρ ^ n) * q ^ n := by
      dsimp [q]
      rw [mul_assoc, ← mul_pow, mul_comm ρ, div_mul_cancel₀ t hρ.ne']
    _ ≤ (((n : ℝ) + D) * (A * B)) * q ^ n :=
      mul_le_mul_of_nonneg_right (convolution_bound f g hρ hA hB hAf hBg n) (pow_nonneg hq n)
    _ = _ := by ring


end RingClosure

/-! ## Section L: transfer between Laurent series and power series
(the first two lemmas are copied from the verified p-adic kernel module) -/

private lemma decaysAtPS_powerSeriesPart_of_decaysAt {g : LaurentSeries ℤ} {ρ : ℝ}
    (hρ : 0 < ρ) (hg : DecaysAt g ρ) : DecaysAtPS g.powerSeriesPart ρ := by
  have hshift : Tendsto (fun m : ℕ => |(g.coeff (g.order + m) : ℝ)| * ρ ^ m) atTop (nhds 0) := by
    set K : ℕ := g.order.natAbs
    have h2 : Tendsto (fun m : ℕ => |(g.coeff (g.order + ((m + K : ℕ) : ℤ)) : ℝ)| * ρ ^ (m + K)) atTop (nhds 0) := by
      have ht := (hg.comp (tendsto_add_atTop_nat ((g.order + K).toNat))).mul_const (ρ ^ (-g.order))
      have ht0 : Tendsto (fun m : ℕ => |(g.coeff ((m + (g.order + K).toNat : ℕ) : ℤ) : ℝ)| * ρ ^ (m + (g.order + K).toNat) * ρ ^ (-g.order))
          atTop (nhds 0) := by simpa using ht
      refine ht0.congr fun m => ?_
      have hge0 : 0 ≤ g.order + (K : ℤ) := by dsimp [K]; omega
      have hidx : ((m + (g.order + K).toNat : ℕ) : ℤ) = g.order + ((m + K : ℕ) : ℤ) := by omega
      rw [hidx, mul_assoc, ← zpow_natCast ρ (m + (g.order + K).toNat), ← zpow_add₀ hρ.ne',
        ← zpow_natCast ρ (m + K)]
      congr 2; omega
    exact (tendsto_add_atTop_iff_nat K).mp h2
  simpa [DecaysAtPS, LaurentSeries.powerSeriesPart_coeff] using hshift

private lemma decaysAt_single_mul_of_decaysAtPS {k : ℤ} {q : PowerSeries ℤ} {ρ : ℝ}
    (hρ : 0 < ρ) (hq : DecaysAtPS q ρ) :
    DecaysAt (HahnSeries.single k (1 : ℤ) * HahnSeries.ofPowerSeries ℤ ℤ q) ρ := by
  unfold DecaysAt
  set K : ℕ := k.natAbs
  rw [← tendsto_add_atTop_iff_nat K]
  have h1 : Tendsto (fun m : ℕ => (|((PowerSeries.coeff (m + (K - k).toNat) q : ℤ) : ℝ)| * ρ ^ (m + (K - k).toNat)) * ρ ^ k)
      atTop (nhds 0) := by
    have ht := (hq.comp (tendsto_add_atTop_nat (K - k).toNat)).mul_const (ρ ^ k)
    simpa using ht
  refine h1.congr fun m => ?_
  have hge0 : 0 ≤ (K : ℤ) - k := by dsimp [K]; omega
  have hidx : ((m + K : ℕ) : ℤ) = ((m + (K - k).toNat : ℕ) : ℤ) + k := by omega
  rw [hidx, HahnSeries.coeff_single_mul_add, one_mul, HahnSeries.ofPowerSeries_apply_coeff,
    mul_assoc, ← zpow_natCast ρ (m + (K - k).toNat), ← zpow_add₀ hρ.ne', ← zpow_natCast ρ (m + K)]
  congr 2; omega

private lemma decaysAt_ofPowerSeries_iff (q : PowerSeries ℤ) (ρ : ℝ) :
    DecaysAt (HahnSeries.ofPowerSeries ℤ ℤ q) ρ ↔ DecaysAtPS q ρ := by
  simp only [DecaysAt, DecaysAtPS, HahnSeries.ofPowerSeries_apply_coeff]

private lemma decaysAt_one (ρ : ℝ) : DecaysAt (1 : LaurentSeries ℤ) ρ := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : ((n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [HahnSeries.coeff_one, ite_eq_right hn0]
  simp

/-! ## Section S: the subring of overconvergent Laurent series -/

private lemma mem_add_mul {r : ℝ} (hr : 0 < r) {f g : LaurentSeries ℤ}
    (hf : ∃ r₁ : ℝ, r < r₁ ∧ DecaysAt f r₁) (hg : ∃ r₂ : ℝ, r < r₂ ∧ DecaysAt g r₂) :
    (∃ r₃ : ℝ, r < r₃ ∧ DecaysAt (f + g) r₃) ∧ (∃ r₄ : ℝ, r < r₄ ∧ DecaysAt (f * g) r₄) := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hg⟩ := hg
  let ρ := min a b
  have hlt : r < ρ := lt_min ha hb
  have hρ := hr.trans hlt
  have h₁ := RingClosure.shrink hρ (min_le_left a b) hf
  have h₂ := RingClosure.shrink hρ (min_le_right a b) hg
  constructor
  · refine ⟨ρ, hlt, squeeze_zero (fun _ => by positivity) ?_ (by simpa only [add_zero] using h₁.add h₂)⟩
    · intro n
      rw [HahnSeries.coeff_add, Int.cast_add]
      exact (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hρ.le n)).trans_eq
        (add_mul ..)
  · refine ⟨(r + ρ) / 2, by linarith, RingClosure.product_decays f g (by linarith) (by linarith) h₁ h₂⟩

private noncomputable def convSubring (r : ℝ) (hr : 0 < r) : Subring (LaurentSeries ℤ) :=
  { carrier := {f | ∃ r' : ℝ, r < r' ∧ DecaysAt f r'}
    mul_mem' := fun hf hg => (mem_add_mul hr hf hg).2
    one_mem' := ⟨r + 1, by linarith, decaysAt_one _⟩, add_mem' := fun hf hg => (mem_add_mul hr hf hg).1
    zero_mem' := ⟨r + 1, by linarith, by simp [DecaysAt]⟩
    neg_mem' := by
      rintro f ⟨r', hr', hf⟩
      exact ⟨r', hr', by simpa [DecaysAt] using hf⟩ }

private lemma mem_convSubring {r : ℝ} (hr : 0 < r) (f : LaurentSeries ℤ) :
    f ∈ convSubring r hr ↔ ∃ r' : ℝ, r < r' ∧ DecaysAt f r' := Iff.rfl

/-- Overconvergent integral power series: decay at some radius strictly larger than `r`. -/
private abbrev Conv (r : ℝ) (q : PowerSeries ℤ) : Prop := ∃ ρ : ℝ, r < ρ ∧ DecaysAtPS q ρ

private lemma conv_iff_mem {r : ℝ} (hr : 0 < r) (q : PowerSeries ℤ) :
    Conv r q ↔ HahnSeries.ofPowerSeries ℤ ℤ q ∈ convSubring r hr := by
  constructor
  · rintro ⟨ρ, hρ, h⟩
    exact ⟨ρ, hρ, (decaysAt_ofPowerSeries_iff q ρ).mpr h⟩
  · rintro ⟨ρ, hρ, h⟩
    exact ⟨ρ, hρ, (decaysAt_ofPowerSeries_iff q ρ).mp h⟩

private lemma conv_add {r : ℝ} (hr : 0 < r) {a b : PowerSeries ℤ} (ha : Conv r a) (hb : Conv r b) :
    Conv r (a + b) := by
  rw [conv_iff_mem hr] at ha hb ⊢
  rw [map_add]
  exact Subring.add_mem _ ha hb

private lemma conv_mul {r : ℝ} (hr : 0 < r) {a b : PowerSeries ℤ} (ha : Conv r a) (hb : Conv r b) :
    Conv r (a * b) := by
  rw [conv_iff_mem hr] at ha hb ⊢
  rw [map_mul]
  exact Subring.mul_mem _ ha hb

private lemma conv_neg {r : ℝ} (hr : 0 < r) {a : PowerSeries ℤ} (ha : Conv r a) : Conv r (-a) := by
  rw [conv_iff_mem hr] at ha ⊢
  rw [map_neg]
  exact Subring.neg_mem _ ha

private lemma conv_sub {r : ℝ} (hr : 0 < r) {a b : PowerSeries ℤ} (ha : Conv r a) (hb : Conv r b) :
    Conv r (a - b) := by
  rw [conv_iff_mem hr] at ha hb ⊢
  rw [map_sub]
  exact Subring.sub_mem _ ha hb

private lemma conv_one {r : ℝ} (hr : 0 < r) : Conv r (1 : PowerSeries ℤ) := by
  rw [conv_iff_mem hr, map_one]
  exact Subring.one_mem _

private lemma conv_C {r : ℝ} (hr : 0 < r) (m : ℤ) : Conv r (PowerSeries.C m) := by
  rw [conv_iff_mem hr, eq_intCast (PowerSeries.C) m, map_intCast]
  exact intCast_mem _ m

private lemma conv_common {r : ℝ} (hr : 0 < r) {a b : PowerSeries ℤ} (ha : Conv r a) (hb : Conv r b) :
    ∃ ρ : ℝ, r < ρ ∧ DecaysAtPS a ρ ∧ DecaysAtPS b ρ := by
  obtain ⟨ρa, hρa, ha⟩ := ha
  obtain ⟨ρb, hρb, hb⟩ := hb
  have hlt : r < min ρa ρb := lt_min hρa hρb
  exact ⟨min ρa ρb, hlt, decaysAtPS_mono (hr.trans hlt) (min_le_left ..) ha,
    decaysAtPS_mono (hr.trans hlt) (min_le_right ..) hb⟩

/-! ## Section P: the principal ideal argument at the level of integral power series (NEW) -/

/-- Additive coefficient rounding: adding a multiple `H * c` with bounded real coefficients makes
`E` integral, provided `H` has constant coefficient `1`. -/
private noncomputable def roundAddAux (E H : PowerSeries ℝ) (n : ℕ) : ℝ :=
  let s : ℝ := PowerSeries.coeff n E +
    ∑ j ∈ (Finset.range n).attach, roundAddAux E H j.1 * PowerSeries.coeff (n - j.1) H
  (round s : ℝ) - s
termination_by n
decreasing_by exact Finset.mem_range.mp j.2

private lemma roundAddAux_eq (E H : PowerSeries ℝ) (n : ℕ) :
    roundAddAux E H n =
      (round (PowerSeries.coeff n E +
        ∑ j ∈ Finset.range n, roundAddAux E H j * PowerSeries.coeff (n - j) H) : ℝ) -
      (PowerSeries.coeff n E +
        ∑ j ∈ Finset.range n, roundAddAux E H j * PowerSeries.coeff (n - j) H) := by
  conv_lhs => rw [roundAddAux]
  have hsum : ∑ j ∈ (Finset.range n).attach, roundAddAux E H j.1 * PowerSeries.coeff (n - j.1) H =
      ∑ j ∈ Finset.range n, roundAddAux E H j * PowerSeries.coeff (n - j) H :=
    Finset.sum_attach (Finset.range n) fun j => roundAddAux E H j * PowerSeries.coeff (n - j) H
  rw [hsum]

private lemma round_add (E H : PowerSeries ℝ) (hH0 : PowerSeries.coeff 0 H = 1) :
    ∃ (B : PowerSeries ℤ) (c : PowerSeries ℝ),
      B.map (Int.castRingHom ℝ) = E + H * c ∧ ∀ n : ℕ, |PowerSeries.coeff n c| ≤ 1 / 2 := by
  refine ⟨PowerSeries.mk fun n => round (PowerSeries.coeff n E +
      ∑ j ∈ Finset.range n, roundAddAux E H j * PowerSeries.coeff (n - j) H),
    PowerSeries.mk (roundAddAux E H), ?_, ?_⟩
  · ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, map_add, mul_comm H, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i (PowerSeries.mk (roundAddAux E H)) * PowerSeries.coeff j H),
      Finset.sum_range_succ, Nat.sub_self, hH0, mul_one]
    simp only [PowerSeries.coeff_mk]
    rw [roundAddAux_eq E H n]
    simp only [Int.coe_castRingHom]
    ring
  · intro n
    rw [PowerSeries.coeff_mk, roundAddAux_eq E H n, abs_sub_comm]
    exact abs_sub_round _

/-- If an integral series `B` equals `E + H * c` over the reals and the three real series are
absolutely summable at radius `R`, then `B` decays at `R` and its value at a point of the closed
disc of radius `R` is `E(x) + H(x) * c(x)`. -/
private lemma evalZ_of_map_eq {E H c : PowerSeries ℝ} {B : PowerSeries ℤ} {R : ℝ} (hR : 0 ≤ R)
    (hB : B.map (Int.castRingHom ℝ) = E + H * c)
    (hE : Summable (fun n : ℕ => |PowerSeries.coeff n E| * R ^ n))
    (hH : Summable (fun n : ℕ => |PowerSeries.coeff n H| * R ^ n))
    (hc : Summable (fun n : ℕ => |PowerSeries.coeff n c| * R ^ n))
    {x : ℂ} (hx : ‖x‖ ≤ R) :
    DecaysAtPS B R ∧ evalZ B x = evalR E x + evalR H x * evalR c x := by
  have hHc := summable_norm_mul_R hR hH hc
  have hsum : Summable (fun n : ℕ => |PowerSeries.coeff n (E + H * c)| * R ^ n) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hE.add hHc)
    rw [map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hR n)
  refine ⟨?_, ?_⟩
  · have h0 := hsum.tendsto_atTop_zero
    refine h0.congr fun n => ?_
    rw [← hB, PowerSeries.coeff_map]
    simp
  · rw [evalZ_eq_evalR, hB, ← evalR_mul_of_summable hR hH hc hx]
    unfold evalR
    rw [← (summable_evalR_of_summable hE hx).tsum_add (summable_evalR_of_summable hHc hx)]
    refine tsum_congr fun n => ?_
    rw [map_add, Complex.ofReal_add, add_mul]

/-- Evaluation at a zero `x` of a normalised convergent series `h` maps onto `ℝ + ℝ x`. -/
private lemma exists_eval_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {x : ℂ} (hxr : ‖x‖ ≤ r)
    {h : PowerSeries ℤ} (hh0 : PowerSeries.coeff 0 h = 1) {ρ : ℝ} (hrρ : r < ρ)
    (hh : DecaysAtPS h ρ) (hhx : evalZ h x = 0) (a b : ℝ) :
    ∃ B : PowerSeries ℤ, Conv r B ∧ evalZ B x = (a : ℂ) + (b : ℂ) * x := by
  set R : ℝ := (r + min ρ 1) / 2 with hRdef
  have hmin : r < min ρ 1 := lt_min hrρ hr1
  have hrR : r < R := by rw [hRdef]; linarith
  have hR0 : 0 < R := hr0.trans hrR
  have hRρ : R < ρ := by rw [hRdef]; linarith [min_le_left ρ 1]
  have hR1 : R < 1 := by rw [hRdef]; linarith [min_le_right ρ 1]
  set E : PowerSeries ℝ := PowerSeries.C a + PowerSeries.C b * PowerSeries.X with hEdef
  set H : PowerSeries ℝ := h.map (Int.castRingHom ℝ) with hHdef
  have hH0 : PowerSeries.coeff 0 H = 1 := by
    rw [hHdef, PowerSeries.coeff_map, hh0]; simp
  obtain ⟨B, c, hBmap, hc⟩ := round_add E H hH0
  have hEcoeff : ∀ n : ℕ, 2 ≤ n → PowerSeries.coeff n E = 0 := by
    intro n hn
    rw [hEdef, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      if_neg (by omega), if_neg (by omega)]
    simp
  have hE : Summable (fun n : ℕ => |PowerSeries.coeff n E| * R ^ n) := by
    refine summable_of_ne_finset_zero (s := Finset.range 2) fun n hn => ?_
    rw [hEcoeff n (by rw [Finset.mem_range, not_lt] at hn; exact hn)]; simp
  have hfR : DecaysAtR H ρ := by
    simpa [DecaysAtR, DecaysAtPS, PowerSeries.coeff_map, hHdef] using hh
  have hH : Summable (fun n : ℕ => |PowerSeries.coeff n H| * R ^ n) :=
    summable_norm_of_decaysAtR (hr0.trans hrρ) hR0.le hRρ hfR
  have hcS : Summable (fun n : ℕ => |PowerSeries.coeff n c| * R ^ n) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun n => mul_le_mul_of_nonneg_right (hc n) (pow_nonneg hR0.le n))
      ((summable_geometric_of_lt_one hR0.le hR1).mul_left (1 / 2))
  obtain ⟨hBdec, hBev⟩ := evalZ_of_map_eq hR0.le hBmap hE hH hcS (hxr.trans hrR.le)
  have hHx : evalR H x = 0 := by rw [hHdef, ← evalZ_eq_evalR, hhx]
  have hEx : evalR E x = (a : ℂ) + (b : ℂ) * x := by
    unfold evalR
    rw [tsum_eq_sum (s := Finset.range 2) (fun n hn => by
      rw [hEcoeff n (by rw [Finset.mem_range, not_lt] at hn; exact hn)]; simp)]
    simp [Finset.sum_range_succ, hEdef, PowerSeries.coeff_C, PowerSeries.coeff_X]
  exact ⟨B, ⟨R, hrR, hBdec⟩, by rw [hBev, hHx, hEx]; simp⟩

/-- Inverses of nonzero values at `x` are attained by convergent integral series. -/
private lemma exists_eval_inv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {x : ℂ} (hxr : ‖x‖ ≤ r)
    {h : PowerSeries ℤ} (hh0 : PowerSeries.coeff 0 h = 1) {ρ : ℝ} (hrρ : r < ρ)
    (hh : DecaysAtPS h ρ) (hhx : evalZ h x = 0)
    {q : PowerSeries ℤ} (hq : Conv r q) (hqx : evalZ q x ≠ 0) :
    ∃ B : PowerSeries ℤ, Conv r B ∧ evalZ B x * evalZ q x = 1 := by
  have key : ∃ a b : ℝ, (evalZ q x)⁻¹ = (a : ℂ) + (b : ℂ) * x := by
    by_cases hxim : x.im = 0
    · obtain ⟨ρq, hρq, hqd⟩ := hq
      have hconj : conj x = x := Complex.conj_eq_iff_im.mpr hxim
      have hstar := evalZ_star (hr0.trans hρq) hqd (hxr.trans_lt hρq)
      rw [hconj] at hstar
      have him : (evalZ q x).im = 0 := Complex.conj_eq_iff_im.mp hstar.symm
      have hwim : ((evalZ q x)⁻¹).im = 0 := by
        rw [Complex.inv_im, him]
        simp
      refine ⟨((evalZ q x)⁻¹).re, 0, ?_⟩
      apply Complex.ext
      · simp
      · simp [hwim]
    · refine ⟨((evalZ q x)⁻¹).re - ((evalZ q x)⁻¹).im / x.im * x.re,
        ((evalZ q x)⁻¹).im / x.im, ?_⟩
      apply Complex.ext
      · simp
      · simp
        field_simp
  obtain ⟨a, b, hab⟩ := key
  obtain ⟨B, hBc, hB⟩ := exists_eval_eq hr0 hr1 hxr hh0 hrρ hh hhx a b
  refine ⟨B, hBc, ?_⟩
  rw [hB, ← hab]
  exact inv_mul_cancel₀ hqx

/-- Strip complex zeros in the closed disc one complex prime at a time, using primality of `Q`. -/
private lemma strip_prime {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (Q : PowerSeries ℤ → Prop)
    (hQprime : ∀ a b : PowerSeries ℤ, Conv r a → Conv r b → Q (a * b) → Q a ∨ Q b) :
    ∀ (M : ℕ) (f₀ : PowerSeries ℤ) (ρ : ℝ),
      r < ρ → PowerSeries.coeff 0 f₀ ≠ 0 → DecaysAtPS f₀ ρ → Q f₀ →
      (∀ (S : Finset ℂ), (∀ z : ℂ, z ∈ S ↔ ‖z‖ ≤ r ∧ evalZ f₀ z = 0) →
        (∑ z ∈ S, analyticOrderNatAt (evalZ f₀) z) ≤ M) →
      (∃ f : PowerSeries ℤ, Q f ∧ PowerSeries.coeff 0 f = PowerSeries.coeff 0 f₀ ∧ Conv r f ∧
          ∀ z : ℂ, ‖z‖ ≤ r → evalZ f z ≠ 0) ∨
      (∃ (x : ℂ) (h : PowerSeries ℤ), 0 < ‖x‖ ∧ ‖x‖ ≤ r ∧ Q h ∧ PowerSeries.coeff 0 h = 1 ∧
          DecaysAtPS h ((r + 1) / 2) ∧ evalZ h x = 0 ∧
          (∀ g : PowerSeries ℤ, Conv r g →
            (evalZ g x = 0 ↔ ∃ q : PowerSeries ℤ, Conv r q ∧ g = h * q))) := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro f₀ ρ hrρ hf0 hf_dec hQ0 hM
    have hρ0 : 0 < ρ := hr0.trans hrρ
    obtain ⟨hfin, hne_top⟩ := finite_zeros_in_closedBall hr0 hrρ hf0 hf_dec
    let S : Finset ℂ := hfin.toFinset
    have hS_iff : ∀ z : ℂ, z ∈ S ↔ ‖z‖ ≤ r ∧ evalZ f₀ z = 0 := fun z => by
      simp [S]
    by_cases hS_empty : S = ∅
    · refine Or.inl ⟨f₀, hQ0, rfl, ⟨ρ, hrρ, hf_dec⟩, ?_⟩
      intro z hz hfz0
      have : z ∈ S := (hS_iff z).mpr ⟨hz, hfz0⟩
      rw [hS_empty] at this
      exact Finset.notMem_empty z this
    · obtain ⟨α, hα_S⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty
      obtain ⟨hα_r, hα_zero⟩ := (hS_iff α).mp hα_S
      have hα_ne0 : α ≠ 0 := by
        intro h0; subst h0
        rw [evalZ_zero] at hα_zero
        exact hf0 (by exact_mod_cast hα_zero)
      have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα_ne0
      obtain ⟨h, hh0, hh_dec, hh_zeros, hh_deriv, hh_div⟩ :=
        exists_complex_prime hr0 hr1 hα_pos hα_r
      obtain ⟨f₁, ⟨r₁, hr₁, hf1_dec⟩, hf0_eq⟩ := (hh_div f₀ ⟨ρ, hrρ, hf_dec⟩).mp hα_zero
      have hcoef : PowerSeries.coeff 0 f₁ = PowerSeries.coeff 0 f₀ := by
        rw [hf0_eq]
        simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, hh0, one_mul]
      have hf1_0 : PowerSeries.coeff 0 f₁ ≠ 0 := by
        rw [hcoef]; exact hf0
      have hQhf : Q (h * f₁) := by
        rw [← hf0_eq]; exact hQ0
      rcases hQprime h f₁ ⟨(r + 1) / 2, by linarith, hh_dec⟩ ⟨r₁, hr₁, hf1_dec⟩ hQhf with hQh | hQf1
      · exact Or.inr ⟨α, h, hα_pos, hα_r, hQh, hh0, hh_dec,
          (hh_zeros α (hα_r.trans (by linarith))).mpr (Or.inl rfl), fun g hg => hh_div g hg⟩
      · set ρ' : ℝ := min ρ (min ((r + 1) / 2) r₁)
        have hrρ' : r < ρ' := lt_min hrρ (lt_min (by linarith) hr₁)
        have hρ'0 : 0 < ρ' := hr0.trans hrρ'
        have hh_dec' : DecaysAtPS h ρ' := decaysAtPS_mono hρ'0 ((min_le_right ..).trans (min_le_left ..)) hh_dec
        have hf1_dec' : DecaysAtPS f₁ ρ' := decaysAtPS_mono hρ'0 ((min_le_right ..).trans (min_le_right ..)) hf1_dec
        have hh_an := analyticOnNhd_evalZ hρ'0 hh_dec'
        have hf1_an := analyticOnNhd_evalZ hρ'0 hf1_dec'
        have hord_add : ∀ z : ℂ, ‖z‖ ≤ r →
            analyticOrderAt (evalZ f₀) z = analyticOrderAt (evalZ h) z + analyticOrderAt (evalZ f₁) z := by
          intro z hz
          have hz_ball : z ∈ Metric.ball (0 : ℂ) ρ' := by
            rw [Metric.mem_ball, dist_zero_right]; exact hz.trans_lt hrρ'
          have hloc : evalZ f₀ =ᶠ[𝓝 z] fun w => evalZ h w * evalZ f₁ w := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball] with w hw
            rw [Metric.mem_ball, dist_zero_right] at hw
            rw [hf0_eq, evalZ_mul_of_decays hρ'0 hh_dec' hf1_dec' hw]
          rw [analyticOrderAt_congr hloc]
          exact analyticOrderAt_smul (hh_an z hz_ball) (hf1_an z hz_ball)
        have hα_ball' : α ∈ Metric.ball (0 : ℂ) ρ' := by
          rw [Metric.mem_ball, dist_zero_right]; exact hα_r.trans_lt hrρ'
        have hα_h_ord : analyticOrderAt (evalZ h) α = 1 := by
          have h1 : evalZ h α = 0 := (hh_zeros α (hα_r.trans (by linarith))).mpr (Or.inl rfl)
          exact (hh_an α hα_ball').analyticOrderAt_eq_one_of_zero_deriv_ne_zero h1 hh_deriv
        obtain ⟨hfin1, hne_top1⟩ := finite_zeros_in_closedBall hr0 hrρ' hf1_0 hf1_dec'
        let S₁ : Finset ℂ := hfin1.toFinset
        have hS1_sub : S₁ ⊆ S := by
          intro z hz
          have hz' : ‖z‖ ≤ r ∧ evalZ f₁ z = 0 := by simpa [S₁] using hz
          refine (hS_iff z).mpr ⟨hz'.1, ?_⟩
          rw [hf0_eq, evalZ_mul_of_decays hρ'0 hh_dec' hf1_dec' (hz'.1.trans_lt hrρ'), hz'.2, mul_zero]
        have hord_nat_le : ∀ z ∈ S, analyticOrderNatAt (evalZ f₁) z ≤ analyticOrderNatAt (evalZ f₀) z := by
          intro z hz
          have hz_r := ((hS_iff z).mp hz).1
          have hz_ball : z ∈ Metric.ball (0 : ℂ) ρ := by
            rw [Metric.mem_ball, dist_zero_right]; exact hz_r.trans_lt hrρ
          have hz_ball' : z ∈ Metric.ball (0 : ℂ) ρ' := by
            rw [Metric.mem_ball, dist_zero_right]; exact hz_r.trans_lt hrρ'
          have heq := hord_add z hz_r
          have hnt0 := hne_top z hz_ball
          have hnt1 := hne_top1 z hz_ball'
          have hnth : analyticOrderAt (evalZ h) z ≠ ⊤ := fun htop => by
            rw [htop, top_add] at heq; exact hnt0 heq
          rw [← Nat.cast_analyticOrderNatAt hnt0, ← Nat.cast_analyticOrderNatAt hnth,
            ← Nat.cast_analyticOrderNatAt hnt1, ← Nat.cast_add] at heq
          have hnat := Nat.cast_injective (R := ℕ∞) heq
          omega
        have hord_nat_lt : analyticOrderNatAt (evalZ f₁) α < analyticOrderNatAt (evalZ f₀) α := by
          have hα_ball : α ∈ Metric.ball (0 : ℂ) ρ := by
            rw [Metric.mem_ball, dist_zero_right]; exact hα_r.trans_lt hrρ
          have heq := hord_add α hα_r
          have hnt0 := hne_top α hα_ball
          have hnt1 := hne_top1 α hα_ball'
          rw [hα_h_ord, ← Nat.cast_analyticOrderNatAt hnt0, ← Nat.cast_analyticOrderNatAt hnt1] at heq
          have h1 : (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) := rfl
          rw [h1, ← Nat.cast_add] at heq
          have hnat := Nat.cast_injective (R := ℕ∞) heq
          omega
        have hsum_lt : (∑ z ∈ S₁, analyticOrderNatAt (evalZ f₁) z) < M := by
          have h1 : ∑ z ∈ S₁, analyticOrderNatAt (evalZ f₁) z ≤ ∑ z ∈ S, analyticOrderNatAt (evalZ f₁) z :=
            Finset.sum_le_sum_of_subset hS1_sub
          have h2 : ∑ z ∈ S, analyticOrderNatAt (evalZ f₁) z < ∑ z ∈ S, analyticOrderNatAt (evalZ f₀) z :=
            Finset.sum_lt_sum hord_nat_le ⟨α, hα_S, hord_nat_lt⟩
          exact (h1.trans_lt h2).trans_le (hM S hS_iff)
        rcases ih (∑ z ∈ S₁, analyticOrderNatAt (evalZ f₁) z) hsum_lt f₁ ρ' hrρ' hf1_0 hf1_dec' hQf1
            (fun S' hS' => by
              have hSe : S' = S₁ := by ext z; simp [hS', S₁]
              rw [hSe]) with ⟨f, hQf, hf0', hfc, hfnz⟩ | hright
        · exact Or.inl ⟨f, hQf, hf0'.trans hcoef, hfc, hfnz⟩
        · exact Or.inr hright

/-- Shift identity for a power series given by its coefficient sequence. -/
private lemma G5_mk_shift (g : ℕ → ℤ) :
    PowerSeries.mk g = PowerSeries.C (g 0) + PowerSeries.X * PowerSeries.mk (fun k => g (k + 1)) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_C, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero n), zero_add]

/-- Formal division: if every member of `Q` is congruent to an integer multiple of `f` modulo
`X` times another member of `Q`, then every member of `Q` is a formal multiple of `f`. -/
private lemma formal_div (Q : PowerSeries ℤ → Prop) {f : PowerSeries ℤ}
    (hstep : ∀ q : PowerSeries ℤ, Q q → ∃ (m : ℤ) (q' : PowerSeries ℤ),
      Q q' ∧ q = PowerSeries.C m * f + PowerSeries.X * q') :
    ∀ q : PowerSeries ℤ, Q q → ∃ c : PowerSeries ℤ, q = f * c := by
  choose! m nx hnx using hstep
  intro q hq
  obtain ⟨seq, h0, hsucc⟩ : ∃ seq : ℕ → PowerSeries ℤ,
      seq 0 = q ∧ ∀ k, seq (k + 1) = nx (seq k) :=
    ⟨fun k => nx^[k] q, rfl, fun k => Function.iterate_succ_apply' nx k q⟩
  have hQ : ∀ k, Q (seq k) := by
    intro k
    induction k with
    | zero => rw [h0]; exact hq
    | succ k ih => rw [hsucc k]; exact (hnx _ ih).1
  have hrec : ∀ k, seq k = PowerSeries.C (m (seq k)) * f + PowerSeries.X * seq (k + 1) := by
    intro k
    rw [hsucc k]
    exact (hnx _ (hQ k)).2
  have hkey : ∀ N : ℕ, q - f * PowerSeries.mk (fun k => m (seq k)) =
      PowerSeries.X ^ N * (seq N - f * PowerSeries.mk (fun k => m (seq (N + k)))) := by
    intro N
    induction N with
    | zero => simp [h0]
    | succ N ih =>
      rw [ih, G5_mk_shift (fun k => m (seq (N + k)))]
      have h1 : (fun k => m (seq (N + (k + 1)))) = (fun k => m (seq (N + 1 + k))) := by
        funext k
        rw [show N + (k + 1) = N + 1 + k by omega]
      rw [h1]
      have h2 := hrec N
      simp only [Nat.add_zero]
      rw [pow_succ]
      generalize PowerSeries.mk (fun k => m (seq (N + 1 + k))) = t
      generalize seq (N + 1) = s at h2 ⊢
      generalize m (seq N) = c at h2 ⊢
      rw [h2]
      ring
  refine ⟨PowerSeries.mk (fun k => m (seq k)), ?_⟩
  rw [← sub_eq_zero]
  ext n
  rw [hkey (n + 1), PowerSeries.coeff_X_pow_mul']
  simp

/-- The constant terms of the members of `Q` form a nonzero ideal of `ℤ`; pick a member whose
constant term generates it. -/
private lemma exists_min_const {r : ℝ} (hr0 : 0 < r) (Q : PowerSeries ℤ → Prop)
    (hadd : ∀ a b, Q a → Q b → Q (a + b))
    (hsmul : ∀ c a, Conv r c → Q a → Q (c * a))
    (hne : ∃ q, Q q ∧ PowerSeries.coeff 0 q ≠ 0) :
    ∃ g₁ : PowerSeries ℤ, Q g₁ ∧ PowerSeries.coeff 0 g₁ ≠ 0 ∧
      ∀ q : PowerSeries ℤ, Q q → ∃ m : ℤ, PowerSeries.coeff 0 q = m * PowerSeries.coeff 0 g₁ := by
  obtain ⟨q₀, hq₀, hq₀ne⟩ := hne
  let J : Ideal ℤ :=
    { carrier := {m | ∃ q, Q q ∧ PowerSeries.coeff 0 q = m}
      zero_mem' := ⟨PowerSeries.C 0 * q₀, hsmul _ _ (conv_C hr0 0) hq₀, by simp⟩, add_mem' := by
        rintro a b ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
        exact ⟨p + q, hadd _ _ hp hq, map_add _ _ _⟩
      smul_mem' := by
        rintro n a ⟨p, hp, rfl⟩
        exact ⟨PowerSeries.C n * p, hsmul _ _ (conv_C hr0 n) hp, by
          rw [PowerSeries.coeff_C_mul, smul_eq_mul]⟩ }
  have hmem : ∀ m : ℤ, m ∈ J ↔ ∃ q, Q q ∧ PowerSeries.coeff 0 q = m := fun m => Iff.rfl
  obtain ⟨g₁, hg₁, hg₁a⟩ := (hmem _).mp (Submodule.IsPrincipal.generator_mem J)
  have hmul : ∀ q, Q q → ∃ m : ℤ, PowerSeries.coeff 0 q = m * PowerSeries.coeff 0 g₁ := by
    intro q hq
    obtain ⟨s, hs⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator J).mp
      ((hmem _).mpr ⟨q, hq, rfl⟩)
    exact ⟨s, by rw [hg₁a, hs, smul_eq_mul]⟩
  refine ⟨g₁, hg₁, ?_, hmul⟩
  intro h0
  obtain ⟨m, hm⟩ := hmul q₀ hq₀
  rw [h0, mul_zero] at hm
  exact hq₀ne hm

/-- Case A: a member `f` of `Q` without zeros in the closed disc whose constant term divides all
constant terms generates `Q`. -/
private lemma principal_of_zero_free {r : ℝ} (hr0 : 0 < r) (Q : PowerSeries ℤ → Prop)
    (hconv : ∀ q, Q q → Conv r q)
    (hadd : ∀ a b, Q a → Q b → Q (a + b))
    (hsmul : ∀ c a, Conv r c → Q a → Q (c * a))
    (hX : ∀ a, Q (PowerSeries.X * a) → Q a)
    {f : PowerSeries ℤ} (hQf : Q f) (hf0 : PowerSeries.coeff 0 f ≠ 0)
    (hfnz : ∀ z : ℂ, ‖z‖ ≤ r → evalZ f z ≠ 0)
    (hdiv : ∀ q : PowerSeries ℤ, Q q → ∃ m : ℤ, PowerSeries.coeff 0 q = m * PowerSeries.coeff 0 f) :
    ∀ q : PowerSeries ℤ, Q q → ∃ c : PowerSeries ℤ, Conv r c ∧ q = f * c := by
  have hstep : ∀ q : PowerSeries ℤ, Q q → ∃ (m : ℤ) (q' : PowerSeries ℤ),
      Q q' ∧ q = PowerSeries.C m * f + PowerSeries.X * q' := by
    intro q hq
    obtain ⟨m, hm⟩ := hdiv q hq
    have hQd : Q (q + PowerSeries.C (-m) * f) :=
      hadd _ _ hq (hsmul _ _ (conv_C hr0 (-m)) hQf)
    have hc0 : PowerSeries.coeff 0 (q + PowerSeries.C (-m) * f) = 0 := by
      rw [map_add, PowerSeries.coeff_C_mul, hm]; ring
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc0
    obtain ⟨q', hq'⟩ := PowerSeries.X_dvd_iff.mpr hc0
    rw [hq'] at hQd
    refine ⟨m, q', hX q' hQd, ?_⟩
    calc q = PowerSeries.C m * f + (q + PowerSeries.C (-m) * f) := by rw [map_neg]; ring
      _ = PowerSeries.C m * f + PowerSeries.X * q' := by rw [hq']
  intro q hq
  obtain ⟨c, hc⟩ := formal_div Q hstep q hq
  obtain ⟨ρ, hrρ, hfd, hqd⟩ := conv_common hr0 (hconv f hQf) (hconv q hq)
  have hf_ne : f ≠ 0 := fun h0 => hf0 (by rw [h0, map_zero])
  exact ⟨c, quotient_decays_of_nonvanishing hr0 hrρ hf_ne hfd hqd hc hfnz, hc⟩

/-- Evaluation is compatible with `1 - g` for a convergent series at points of the closed disc. -/
private lemma G7_evalZ_one_sub {r : ℝ} (hr0 : 0 < r) {g : PowerSeries ℤ}
    (hg : Conv r g) {x : ℂ} (hxr : ‖x‖ ≤ r) :
    evalZ (1 - g) x = 1 - evalZ g x := by
  obtain ⟨ρ', hrρ', hgd⟩ := hg
  have hgR : DecaysAtR (g.map (Int.castRingHom ℝ)) ρ' := by
    simpa [DecaysAtR, DecaysAtPS, PowerSeries.coeff_map] using hgd
  have hsum : Summable (fun n : ℕ => ((PowerSeries.coeff n g : ℤ) : ℂ) * x ^ n) := by
    have h1 := summable_evalR_of_summable
      (summable_norm_of_decaysAtR (hr0.trans hrρ') (norm_nonneg x) (hxr.trans_lt hrρ') hgR) le_rfl
    simpa [PowerSeries.coeff_map] using h1
  have hone : Summable (fun n : ℕ => ((PowerSeries.coeff n (1 : PowerSeries ℤ) : ℤ) : ℂ) * x ^ n) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [PowerSeries.coeff_one, hn0]
  have hone1 : (∑' n : ℕ, ((PowerSeries.coeff n (1 : PowerSeries ℤ) : ℤ) : ℂ) * x ^ n) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [PowerSeries.coeff_one, hn]
  unfold evalZ
  simp only [map_sub, Int.cast_sub, sub_mul]
  rw [Summable.tsum_sub hone hsum, hone1]

/-- Evaluation is compatible with `1 - B * q` for convergent series at points of the closed disc. -/
private lemma evalZ_one_sub_mul {r : ℝ} (hr0 : 0 < r) {B q : PowerSeries ℤ}
    (hB : Conv r B) (hq : Conv r q) {x : ℂ} (hxr : ‖x‖ ≤ r) :
    evalZ (1 - B * q) x = 1 - evalZ B x * evalZ q x := by
  obtain ⟨ρ, hrρ, hBd, hqd⟩ := conv_common hr0 hB hq
  rw [← evalZ_mul_of_decays (hr0.trans hrρ) hBd hqd (hxr.trans_lt hrρ)]
  exact G7_evalZ_one_sub hr0 (conv_mul hr0 hB hq) hxr

/-- Case B: a complex prime `h` in `Q` generates `Q` (its evaluation kernel is maximal). -/
private lemma principal_of_complex_prime {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (Q : PowerSeries ℤ → Prop)
    (hconv : ∀ q, Q q → Conv r q)
    (hadd : ∀ a b, Q a → Q b → Q (a + b))
    (hsmul : ∀ c a, Conv r c → Q a → Q (c * a))
    (hproper : ¬ Q 1)
    {x : ℂ} (hxr : ‖x‖ ≤ r) {h : PowerSeries ℤ} (hQh : Q h)
    (hh0 : PowerSeries.coeff 0 h = 1) (hhd : DecaysAtPS h ((r + 1) / 2)) (hhx : evalZ h x = 0)
    (hker : ∀ g : PowerSeries ℤ, Conv r g →
      (evalZ g x = 0 ↔ ∃ q : PowerSeries ℤ, Conv r q ∧ g = h * q)) :
    ∀ q : PowerSeries ℤ, Q q → ∃ c : PowerSeries ℤ, Conv r c ∧ q = h * c := by
  intro q hq
  have hqc := hconv q hq
  have hqx : evalZ q x = 0 := by
    by_contra hne
    obtain ⟨B, hB, hBq⟩ := exists_eval_inv hr0 hr1 hxr hh0
      (show r < (r + 1) / 2 by linarith) hhd hhx hqc hne
    have hev : evalZ (1 - B * q) x = 0 := by
      rw [evalZ_one_sub_mul hr0 hB hqc hxr, hBq, sub_self]
    have hcv : Conv r (1 - B * q) := conv_sub hr0 (conv_one hr0) (conv_mul hr0 hB hqc)
    obtain ⟨c, hc, hceq⟩ := (hker _ hcv).mp hev
    apply hproper
    have h1 : (1 : PowerSeries ℤ) = c * h + B * q := by
      calc (1 : PowerSeries ℤ) = (1 - B * q) + B * q := by ring
        _ = c * h + B * q := by rw [hceq]; ring
    rw [h1]
    exact hadd _ _ (hsmul c h hc hQh) (hsmul B q hB hq)
  exact (hker q hqc).mp hqx

private lemma core {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (Q : PowerSeries ℤ → Prop)
    (hconv : ∀ q, Q q → Conv r q)
    (hadd : ∀ a b, Q a → Q b → Q (a + b))
    (hsmul : ∀ c a, Conv r c → Q a → Q (c * a))
    (hprime : ∀ a b, Conv r a → Conv r b → Q (a * b) → Q a ∨ Q b)
    (hX : ∀ a, Q (PowerSeries.X * a) → Q a)
    (hne : ∃ q, Q q ∧ PowerSeries.coeff 0 q ≠ 0)
    (hproper : ¬ Q 1) :
    ∃ g, Q g ∧ ∀ q, Q q → ∃ c, Conv r c ∧ q = g * c := by
  obtain ⟨g₁, hQg₁, hg₁0, hdiv⟩ := exists_min_const hr0 Q hadd hsmul hne
  obtain ⟨ρ, hrρ, hg₁d⟩ := hconv g₁ hQg₁
  obtain ⟨hfin, -⟩ := finite_zeros_in_closedBall hr0 hrρ hg₁0 hg₁d
  have hstrip := strip_prime hr0 hr1 Q hprime
    (∑ z ∈ hfin.toFinset, analyticOrderNatAt (evalZ g₁) z) g₁ ρ hrρ hg₁0 hg₁d hQg₁ (fun S hS => by
      have hSe : S = hfin.toFinset := by ext z; simp [hS]
      rw [hSe])
  rcases hstrip with ⟨f, hQf, hf0, -, hfnz⟩ | ⟨x, h, -, hxr, hQh, hh0, hhd, hhx, hker⟩
  · refine ⟨f, hQf, principal_of_zero_free hr0 Q hconv hadd hsmul hX hQf ?_ hfnz ?_⟩
    · rw [hf0]; exact hg₁0
    · intro q hq
      rw [hf0]; exact hdiv q hq
  · exact ⟨h, hQh, principal_of_complex_prime hr0 hr1 Q hconv hadd hsmul hproper hxr hQh hh0 hhd
      hhx hker⟩

/-! ## Section I: ideals of the subring (Laurent plumbing, NEW) -/

/-- The power series whose image lies in the ideal `P`. -/
private def QP {r : ℝ} (hr : 0 < r) (P : Ideal (convSubring r hr)) (q : PowerSeries ℤ) : Prop :=
  ∃ h : HahnSeries.ofPowerSeries ℤ ℤ q ∈ convSubring r hr,
    (⟨HahnSeries.ofPowerSeries ℤ ℤ q, h⟩ : convSubring r hr) ∈ P

private lemma QP_conv {r : ℝ} (hr : 0 < r) (P : Ideal (convSubring r hr)) {q : PowerSeries ℤ}
    (h : QP hr P q) : Conv r q :=
  (conv_iff_mem hr q).mpr h.1

private lemma single_mem {r : ℝ} (hr : 0 < r) (k : ℤ) :
    HahnSeries.single k (1 : ℤ) ∈ convSubring r hr := by
  obtain ⟨ρ, hρ, h1⟩ := conv_one hr
  refine ⟨ρ, hρ, ?_⟩
  have h2 := decaysAt_single_mul_of_decaysAtPS (k := k) (hr.trans hρ) h1
  simpa using h2

private lemma QP_add {r : ℝ} (hr : 0 < r) (P : Ideal (convSubring r hr)) {a b : PowerSeries ℤ}
    (ha : QP hr P a) (hb : QP hr P b) : QP hr P (a + b) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have hmem : HahnSeries.ofPowerSeries ℤ ℤ (a + b) ∈ convSubring r hr := by
    rw [map_add]; exact Subring.add_mem _ ha1 hb1
  refine ⟨hmem, ?_⟩
  have heq : (⟨HahnSeries.ofPowerSeries ℤ ℤ (a + b), hmem⟩ : convSubring r hr) =
      ⟨HahnSeries.ofPowerSeries ℤ ℤ a, ha1⟩ + ⟨HahnSeries.ofPowerSeries ℤ ℤ b, hb1⟩ :=
    Subtype.ext (map_add _ a b)
  rw [heq]
  exact P.add_mem ha2 hb2

private lemma QP_smul {r : ℝ} (hr : 0 < r) (P : Ideal (convSubring r hr)) {c a : PowerSeries ℤ}
    (hc : Conv r c) (ha : QP hr P a) : QP hr P (c * a) := by
  obtain ⟨ha1, ha2⟩ := ha
  have hc1 := (conv_iff_mem hr c).mp hc
  have hmem : HahnSeries.ofPowerSeries ℤ ℤ (c * a) ∈ convSubring r hr := by
    rw [map_mul]; exact Subring.mul_mem _ hc1 ha1
  refine ⟨hmem, ?_⟩
  have heq : (⟨HahnSeries.ofPowerSeries ℤ ℤ (c * a), hmem⟩ : convSubring r hr) =
      ⟨HahnSeries.ofPowerSeries ℤ ℤ c, hc1⟩ * ⟨HahnSeries.ofPowerSeries ℤ ℤ a, ha1⟩ :=
    Subtype.ext (map_mul _ c a)
  rw [heq]
  exact P.mul_mem_left _ ha2

private lemma QP_prime {r : ℝ} (hr : 0 < r) (P : Ideal (convSubring r hr)) (hP : P.IsPrime)
    {a b : PowerSeries ℤ} (ha : Conv r a) (hb : Conv r b) (hab : QP hr P (a * b)) :
    QP hr P a ∨ QP hr P b := by
  obtain ⟨hab1, hab2⟩ := hab
  have ha1 := (conv_iff_mem hr a).mp ha
  have hb1 := (conv_iff_mem hr b).mp hb
  have heq : (⟨HahnSeries.ofPowerSeries ℤ ℤ (a * b), hab1⟩ : convSubring r hr) =
      ⟨HahnSeries.ofPowerSeries ℤ ℤ a, ha1⟩ * ⟨HahnSeries.ofPowerSeries ℤ ℤ b, hb1⟩ :=
    Subtype.ext (map_mul _ a b)
  rw [heq] at hab2
  rcases hP.mem_or_mem hab2 with h | h
  · exact Or.inl ⟨ha1, h⟩
  · exact Or.inr ⟨hb1, h⟩

private lemma QP_one {r : ℝ} (hr : 0 < r) (P : Ideal (convSubring r hr)) (hP : P.IsPrime) :
    ¬ QP hr P 1 := by
  rintro ⟨h1, h2⟩
  apply hP.ne_top
  rw [Ideal.eq_top_iff_one]
  have heq : (⟨HahnSeries.ofPowerSeries ℤ ℤ 1, h1⟩ : convSubring r hr) = 1 :=
    Subtype.ext (map_one _)
  rwa [heq] at h2

private lemma QP_X {r : ℝ} (hr : 0 < r) (P : Ideal (convSubring r hr)) {a : PowerSeries ℤ}
    (h : QP hr P (PowerSeries.X * a)) : QP hr P a := by
  obtain ⟨h1, h2⟩ := h
  have hkey : HahnSeries.ofPowerSeries ℤ ℤ a =
      HahnSeries.single (-1 : ℤ) (1 : ℤ) * HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.X * a) := by
    rw [map_mul, HahnSeries.ofPowerSeries_X, ← mul_assoc, HahnSeries.single_mul_single]
    simp
  have hmem : HahnSeries.ofPowerSeries ℤ ℤ a ∈ convSubring r hr := by
    rw [hkey]; exact Subring.mul_mem _ (single_mem hr (-1)) h1
  refine ⟨hmem, ?_⟩
  have heq : (⟨HahnSeries.ofPowerSeries ℤ ℤ a, hmem⟩ : convSubring r hr) =
      ⟨HahnSeries.single (-1 : ℤ) (1 : ℤ), single_mem hr (-1)⟩ *
        ⟨HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.X * a), h1⟩ :=
    Subtype.ext hkey
  rw [heq]
  exact P.mul_mem_left _ h2

private lemma QP_powerSeriesPart {r : ℝ} (hr : 0 < r) (P : Ideal (convSubring r hr))
    {f : convSubring r hr} (hf : f ∈ P) : QP hr P (f.1.powerSeriesPart) := by
  have hkey := LaurentSeries.ofPowerSeries_powerSeriesPart f.1
  have hmem : HahnSeries.ofPowerSeries ℤ ℤ f.1.powerSeriesPart ∈ convSubring r hr := by
    rw [hkey]; exact Subring.mul_mem _ (single_mem hr _) f.2
  refine ⟨hmem, ?_⟩
  have heq : (⟨HahnSeries.ofPowerSeries ℤ ℤ f.1.powerSeriesPart, hmem⟩ : convSubring r hr) =
      ⟨HahnSeries.single (-f.1.order) (1 : ℤ), single_mem hr _⟩ * f :=
    Subtype.ext hkey
  rw [heq]
  exact P.mul_mem_left _ hf

private lemma QP_ne {r : ℝ} (hr : 0 < r) (P : Ideal (convSubring r hr)) (hP : P ≠ ⊥) :
    ∃ q, QP hr P q ∧ PowerSeries.coeff 0 q ≠ 0 := by
  obtain ⟨f, hfP, hf0⟩ := (Submodule.ne_bot_iff P).mp hP
  refine ⟨f.1.powerSeriesPart, QP_powerSeriesPart hr P hfP, ?_⟩
  rw [LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero]
  intro h0
  exact hf0 (Subtype.ext (HahnSeries.coeff_order_eq_zero.mp h0))

private lemma principal_of_gen {r : ℝ} (hr : 0 < r) (P : Ideal (convSubring r hr))
    {g : PowerSeries ℤ} (hg : QP hr P g)
    (hgen : ∀ q, QP hr P q → ∃ c, Conv r c ∧ q = g * c) : Submodule.IsPrincipal P := by
  obtain ⟨hg1, hg2⟩ := hg
  refine ⟨⟨⟨HahnSeries.ofPowerSeries ℤ ℤ g, hg1⟩, ?_⟩⟩
  apply le_antisymm
  · intro f hf
    obtain ⟨c, ⟨ρ, hρ, hc⟩, hfc⟩ := hgen _ (QP_powerSeriesPart hr P hf)
    have hmem : HahnSeries.single f.1.order (1 : ℤ) * HahnSeries.ofPowerSeries ℤ ℤ c ∈
        convSubring r hr := ⟨ρ, hρ, decaysAt_single_mul_of_decaysAtPS (hr.trans hρ) hc⟩
    change f ∈ Ideal.span {(⟨HahnSeries.ofPowerSeries ℤ ℤ g, hg1⟩ : convSubring r hr)}
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    change HahnSeries.single f.1.order (1 : ℤ) * HahnSeries.ofPowerSeries ℤ ℤ c *
      HahnSeries.ofPowerSeries ℤ ℤ g = f.1
    rw [mul_assoc, ← map_mul, mul_comm c g, ← hfc]
    exact LaurentSeries.single_order_mul_powerSeriesPart f.1
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hg2

private lemma prime_principal {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (P : Ideal (convSubring r hr0)) (hP : P.IsPrime) : Submodule.IsPrincipal P := by
  by_cases hbot : P = ⊥
  · rw [hbot]; exact bot_isPrincipal
  · obtain ⟨g, hQg, hgen⟩ := core hr0 hr1 (QP hr0 P)
      (fun q hq => QP_conv hr0 P hq)
      (fun a b ha hb => QP_add hr0 P ha hb)
      (fun c a hc ha => QP_smul hr0 P hc ha)
      (fun a b ha hb hab => QP_prime hr0 P hP ha hb hab)
      (fun a ha => QP_X hr0 P ha)
      (QP_ne hr0 P hbot)
      (QP_one hr0 P hP)
    exact principal_of_gen hr0 P hQg hgen

private lemma main_proof : ∀ r : ℝ, 0 < r → r < 1 → ∃ S : Subring (LaurentSeries ℤ),
    (∀ f : LaurentSeries ℤ, f ∈ S ↔ ∃ r' : ℝ, r < r' ∧ DecaysAt f r') ∧ IsPrincipalIdealRing S := by
  intro r hr0 hr1
  refine ⟨convSubring r hr0, fun f => Iff.rfl, ?_⟩
  exact IsPrincipalIdealRing.of_prime fun P hP => prime_principal hr0 hr1 P hP

end Conjectures.Goldbach.GasHarbaterPidAux

theorem Conjectures.Goldbach.GasHarbaterPid : (∀ r : ℝ, 0 < r → r < 1 → ∃ S : Subring (LaurentSeries ℤ), (∀ f : LaurentSeries ℤ, f ∈ S ↔ ∃ r' : ℝ, r < r' ∧ Filter.Tendsto (fun n : ℕ => |(f.coeff (n : ℤ) : ℝ)| * r' ^ n) Filter.atTop (nhds 0)) ∧ IsPrincipalIdealRing S) := by
  exact Conjectures.Goldbach.GasHarbaterPidAux.main_proof
