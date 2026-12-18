import Mathlib

namespace Conjectures.Goldbach

open PowerSeries Filter

private abbrev Tempered (f : PowerSeries ℤ) :=
  ∃ N k : ℕ, ∀ n : ℕ, |coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k

private noncomputable abbrev term (m : ℕ) (f : PowerSeries ℤ) (n : ℕ) : ℝ :=
  ((coeff n f : ℤ) : ℝ) * ((m : ℝ) ^ n)⁻¹

set_option maxHeartbeats 800000 in
private theorem majorant {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ k * ((m : ℝ) ^ n)⁻¹) := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hr : ‖(m : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hm'
  have h₀ := summable_pow_mul_geometric_of_norm_lt_one k hr
  have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ)^k * ((m : ℝ)⁻¹)^n) 1).2 h₀
  apply (h.mul_right (m : ℝ)).congr
  intro n
  simp only [Nat.cast_add, Nat.cast_one, inv_pow, pow_succ]
  field_simp [ne_of_gt (lt_trans zero_lt_one hm')]

private theorem evalSummable {m : ℕ} (hm : 2 ≤ m) {f : PowerSeries ℤ}
    (hf : Tempered f) : Summable (term m f) := by
  obtain ⟨N, k, h⟩ := hf
  apply ((majorant hm k).mul_left (N : ℝ)).of_norm_bounded
  intro n
  have hn : |((coeff n f : ℤ) : ℝ)| ≤ (N : ℝ) * ((n : ℝ) + 1) ^ k := by exact_mod_cast h n
  simpa [term, Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ ((m : ℝ)^n)⁻¹ by positivity),
    mul_assoc] using mul_le_mul_of_nonneg_right hn (show 0 ≤ ((m : ℝ)^n)⁻¹ by positivity)

private theorem represent {m : ℕ} (hm : 2 ≤ m) (x : ℝ) :
    ∃ f : PowerSeries ℤ, Tempered f ∧ (∑' n, term m f n) = x := by
  have : NeZero m := ⟨by omega⟩
  let d := Real.digits (Int.fract x) m
  let a : ℕ → ℤ := fun n => Nat.casesOn n ⌊x⌋ (fun j => (d j).val)
  let f := PowerSeries.mk a
  have hf : Tempered f := by
    refine ⟨⌊x⌋.natAbs + m, 0, ?_⟩
    intro n
    cases n with
    | zero => simp [f, a]
    | succ n =>
      have h := (d n).isLt
      have := abs_nonneg ⌊x⌋
      simp [f, a]
      omega
  refine ⟨f, hf, ?_⟩
  rw [(evalSummable hm hf).tsum_eq_zero_add]
  have hd := Real.hasSum_ofDigitsTerm_digits (Int.fract x) (b := m) hm
    ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  simpa [term, f, a, d, Real.ofDigitsTerm] using
    (congrArg (fun y : ℝ => (⌊x⌋ : ℝ) + y) hd.tsum_eq).trans (Int.floor_add_fract x)

private theorem factorCoeffs (m : ℕ) (f g : PowerSeries ℤ) :
    f = (1 - (m : PowerSeries ℤ) * X) * g ↔
    coeff 0 f = coeff 0 g ∧ ∀ n, coeff (n+1) f = coeff (n+1) g - m * coeff n g := by
  rw [PowerSeries.ext_iff]
  simp only [sub_mul, one_mul, mul_assoc, map_sub, coeff_natCast_mul]
  constructor
  · intro h
    exact ⟨by simpa [coeff_zero_eq_constantCoeff] using h 0,
      fun n => by simpa [coeff_succ_X_mul] using h (n+1)⟩
  · rintro ⟨h, hs⟩ (_ | n)
    · simpa [coeff_zero_eq_constantCoeff] using h
    · simpa [coeff_succ_X_mul] using hs n

private theorem telescope {m : ℕ} (hm : 2 ≤ m) {f g : PowerSeries ℤ}
    (h : f = (1 - (m : PowerSeries ℤ) * X) * g) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), term m f i = term m g n := by
  obtain ⟨hz, hs⟩ := (factorCoeffs m f g).mp h
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  induction n with
  | zero => simp [term, hz]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [term, hs n, Int.cast_sub, Int.cast_mul, Int.cast_natCast, pow_succ]
    field_simp
    ring

private theorem factorZero {m : ℕ} (hm : 2 ≤ m) {f g : PowerSeries ℤ}
    (hf : Tempered f) (hg : Tempered g) (h : f = (1 - (m : PowerSeries ℤ) * X) * g) :
    (∑' n, term m f n) = 0 := by
  have lim := (evalSummable hm hf).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique (show Tendsto (term m g) atTop (nhds (∑' n, term m f n)) by
    simpa only [Function.comp_def, telescope hm h] using lim)
    (evalSummable hm hg).tendsto_atTop_zero

private theorem kernelBound {m : ℕ} (hm : 2 ≤ m) {f g : PowerSeries ℤ}
    (hf : Tempered f) (hz : (∑' n, term m f n) = 0)
    (hfg : f = (1 - (m : PowerSeries ℤ) * X) * g) : Tempered g := by
  obtain ⟨N, k, hb⟩ := hf
  have hsum := evalSummable hm (f := f) ⟨N, k, hb⟩
  let w (j : ℕ) := ((j : ℝ) + 2) ^ k * ((m : ℝ) ^ (j+1))⁻¹
  have hw : Summable w := by
    have h := (summable_nat_add_iff (f := fun j : ℕ =>
      ((j : ℝ) + 1) ^ k * ((m : ℝ) ^ j)⁻¹) 1).2 (majorant hm k)
    convert h using 1; norm_num [w, Nat.cast_add, add_assoc]
  obtain ⟨B, hB⟩ := exists_nat_ge ((N : ℝ) * ∑' j, w j)
  refine ⟨B, k, ?_⟩
  intro n
  let t (j : ℕ) := ((coeff (j+(n+1)) f : ℤ) : ℝ) * ((m : ℝ) ^ (j+1))⁻¹
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have shift (j : ℕ) : term m f (j+(n+1)) * (m : ℝ)^n = t j := by
    simp only [term, t]
    rw [show j + (n+1) = j+1+n by omega, pow_add]
    field_simp
  have cancel : (∑' j, t j) = -((coeff n g : ℤ) : ℝ) := by
    have eqn := hsum.sum_add_tsum_nat_add (n+1)
    rw [hz, telescope hm hfg] at eqn
    calc
      _ = (∑' j, term m f (j+(n+1))) * (m : ℝ)^n := by
        simp only [← shift, tsum_mul_right]
      _ = -term m g n * (m : ℝ)^n := by rw [show (∑' j, term m f (j+(n+1))) = -term m g n by linarith]
      _ = _ := by simp [term, hm']
  let C := (N : ℝ) * ((n : ℝ) + 1)^k
  have bound (j : ℕ) : ‖t j‖ ≤ C * w j := by
    have hcoeff : |((coeff (j+(n+1)) f : ℤ) : ℝ)| ≤
        (N : ℝ) * ((j : ℝ) + ((n : ℝ)+1) + 1)^k := by exact_mod_cast hb (j+(n+1))
    have hindex : (j : ℝ) + ((n : ℝ)+1) + 1 ≤ ((n : ℝ)+1) * ((j : ℝ)+2) := by
      nlinarith [show 0 ≤ (j : ℝ) * n by positivity]
    have hpow := pow_le_pow_left₀ (by positivity) hindex k
    rw [mul_pow] at hpow
    calc
      ‖t j‖ = |((coeff (j+(n+1)) f : ℤ) : ℝ)| * ((m : ℝ) ^ (j+1))⁻¹ := by
        simp [t, Real.norm_eq_abs]
      _ ≤ ((N : ℝ) * (((n : ℝ)+1)^k * ((j : ℝ)+2)^k)) * ((m : ℝ) ^ (j+1))⁻¹ := by
        gcongr
        exact hcoeff.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
      _ = _ := by dsimp [C, w]; ring
  have ht : Summable (fun j => ‖t j‖) := (hw.mul_left C).of_norm_bounded (fun j => by
    simpa only [norm_norm] using bound j)
  have result : |((coeff n g : ℤ) : ℝ)| ≤ (B : ℝ) * ((n : ℝ)+1)^k := calc
    _ = ‖∑' j, t j‖ := by rw [cancel, norm_neg, Real.norm_eq_abs]
    _ ≤ ∑' j, ‖t j‖ := norm_tsum_le_tsum_norm ht
    _ ≤ ∑' j, C * w j := ht.tsum_le_tsum bound (hw.mul_left C)
    _ = ((N : ℝ) * ∑' j, w j) * ((n : ℝ)+1)^k := by rw [tsum_mul_left]; dsimp [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (by positivity)
  exact_mod_cast result

private theorem findFactor {m : ℕ} (hm : 2 ≤ m) {f : PowerSeries ℤ}
    (hf : Tempered f) (hz : (∑' n, term m f n) = 0) :
    ∃ g : PowerSeries ℤ, Tempered g ∧ f = (1 - (m : PowerSeries ℤ) * X) * g := by
  let b := Nat.rec (motive := fun _ => ℤ) (coeff 0 f) (fun n prev => coeff (n+1) f + m * prev)
  let g := PowerSeries.mk b
  have h : f = (1 - (m : PowerSeries ℤ) * X) * g := by
    apply (factorCoeffs m f g).mpr
    constructor
    · simp [g, b]
    · intro n
      simp [g, b]
  exact ⟨g, kernelBound hm hf hz h, h⟩

theorem GasArchimedeanKernel : ∀ m : ℕ, 2 ≤ m → (∀ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) → Summable (fun n : ℕ => ((PowerSeries.coeff n f : ℤ) : ℝ) * ((m : ℝ) ^ n)⁻¹)) ∧ (∀ x : ℝ, ∃ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * ((m : ℝ) ^ n)⁻¹) = x) ∧ (∀ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) → ((∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * ((m : ℝ) ^ n)⁻¹) = 0 ↔ ∃ g : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n g| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ f = (1 - (m : PowerSeries ℤ) * PowerSeries.X) * g)) := by
  intro m hm
  refine ⟨fun _ => evalSummable hm, represent hm, ?_⟩
  intro f hf
  exact ⟨findFactor hm hf, fun ⟨g, hg, h⟩ => factorZero hm hf hg h⟩

end Conjectures.Goldbach
