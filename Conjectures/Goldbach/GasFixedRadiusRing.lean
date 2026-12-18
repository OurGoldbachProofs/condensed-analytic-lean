import Mathlib

namespace Conjectures.Goldbach

open Filter Finset

private abbrev DecaysAt (f : LaurentSeries ℤ) (ρ : ℝ) :=
  Tendsto (fun n : ℕ => |(f.coeff (n : ℤ) : ℝ)| * ρ ^ n) atTop (nhds 0)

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
  have hc : s.card ≤ (Icc f.order ((n : ℤ) - g.order)).card := by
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

theorem GasFixedRadiusRing : (∀ r : ℝ, 0 < r → r < 1 → ∀ f g : LaurentSeries ℤ, (∃ r₁ : ℝ, r < r₁ ∧ Filter.Tendsto (fun n : ℕ => |(f.coeff (n : ℤ) : ℝ)| * r₁ ^ n) Filter.atTop (nhds 0)) → (∃ r₂ : ℝ, r < r₂ ∧ Filter.Tendsto (fun n : ℕ => |(g.coeff (n : ℤ) : ℝ)| * r₂ ^ n) Filter.atTop (nhds 0)) → (∃ r₃ : ℝ, r < r₃ ∧ Filter.Tendsto (fun n : ℕ => |((f + g).coeff (n : ℤ) : ℝ)| * r₃ ^ n) Filter.atTop (nhds 0)) ∧ (∃ r₄ : ℝ, r < r₄ ∧ Filter.Tendsto (fun n : ℕ => |((f * g).coeff (n : ℤ) : ℝ)| * r₄ ^ n) Filter.atTop (nhds 0))) ∧ (∀ (r : ℝ) (n : ℕ) (c : ℕ → ℝ), 0 < r → r < 1 → r ^ n < 2 * (1 - r) → (∀ i : ℕ, |c i| ≤ (1 : ℝ) / 2) → (∑' k : ℕ, |c (n + k)| * r ^ (n + k)) < 1) := by
  constructor
  · rintro r hr _ f g ⟨a, ha, hf⟩ ⟨b, hb, hg⟩
    let ρ := min a b
    have hlt : r < ρ := lt_min ha hb
    have hρ := hr.trans hlt
    have h₁ := shrink hρ (min_le_left a b) hf
    have h₂ := shrink hρ (min_le_right a b) hg
    constructor
    · refine ⟨ρ, hlt, squeeze_zero (fun _ => by positivity) ?_ (by simpa only [add_zero] using h₁.add h₂)⟩
      · intro n
        rw [HahnSeries.coeff_add, Int.cast_add]
        exact (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hρ.le n)).trans_eq
          (add_mul ..)
    · refine ⟨(r + ρ) / 2, by linarith, product_decays f g (by linarith) (by linarith) h₁ h₂⟩
  · intro r n c hr hr' hn hc
    have hs := (summable_geometric_of_lt_one hr.le hr').mul_left (1 / 2 * r ^ n)
    have hle (k : ℕ) : |c (n + k)| * r ^ (n + k) ≤ 1 / 2 * r ^ n * r ^ k := by
      rw [pow_add, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hc _) (by positivity)
    have H := (hs.of_nonneg_of_le (fun k => by positivity) hle).tsum_le_tsum hle hs
    refine H.trans_lt ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr.le hr', ← div_eq_mul_inv]
    exact (div_lt_one (by linarith)).mpr (by linarith)

end Conjectures.Goldbach
