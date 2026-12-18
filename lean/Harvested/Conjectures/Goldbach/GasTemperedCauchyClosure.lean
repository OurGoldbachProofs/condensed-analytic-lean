import Mathlib

theorem Conjectures.Goldbach.GasTemperedCauchyClosure : (∀ f g : PowerSeries ℤ, (∃ N₁ k₁ : ℕ, ∀ m : ℕ, |PowerSeries.coeff m f| ≤ (N₁ : ℤ) * ((m : ℤ) + 1) ^ k₁) → (∃ N₂ k₂ : ℕ, ∀ m : ℕ, |PowerSeries.coeff m g| ≤ (N₂ : ℤ) * ((m : ℤ) + 1) ^ k₂) → ∃ N k : ℕ, ∀ m : ℕ, |PowerSeries.coeff m (f * g)| ≤ (N : ℤ) * ((m : ℤ) + 1) ^ k) := by
  intro f g hf hg
  obtain ⟨N₁, k₁, hf⟩ := hf
  obtain ⟨N₂, k₂, hg⟩ := hg
  refine ⟨N₁ * N₂, k₁ + k₂ + 1, fun m => ?_⟩
  rw [PowerSeries.coeff_mul]
  have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      |PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g|
        ≤ ((N₁ : ℤ) * (N₂ : ℤ)) * (((m : ℤ) + 1) ^ k₁ * ((m : ℤ) + 1) ^ k₂) := by
    intro p hp
    have h1le : p.1 ≤ m := Finset.HasAntidiagonal.antidiagonal.fst_le hp
    have h2le : p.2 ≤ m := Finset.HasAntidiagonal.antidiagonal.snd_le hp
    have hle1 : ((p.1 : ℤ) + 1) ≤ ((m : ℤ) + 1) := by omega
    have hle2 : ((p.2 : ℤ) + 1) ≤ ((m : ℤ) + 1) := by omega
    have hp1nn : (0 : ℤ) ≤ (p.1 : ℤ) + 1 := by positivity
    have hp2nn : (0 : ℤ) ≤ (p.2 : ℤ) + 1 := by positivity
    have hpow1 : ((p.1 : ℤ) + 1) ^ k₁ ≤ ((m : ℤ) + 1) ^ k₁ :=
      pow_le_pow_left₀ hp1nn hle1 k₁
    have hpow2 : ((p.2 : ℤ) + 1) ^ k₂ ≤ ((m : ℤ) + 1) ^ k₂ :=
      pow_le_pow_left₀ hp2nn hle2 k₂
    have hprod1 : (N₁ : ℤ) * ((p.1 : ℤ) + 1) ^ k₁ ≤ (N₁ : ℤ) * ((m : ℤ) + 1) ^ k₁ :=
      mul_le_mul_of_nonneg_left hpow1 (by positivity)
    have hprod2 : (N₂ : ℤ) * ((p.2 : ℤ) + 1) ^ k₂ ≤ (N₂ : ℤ) * ((m : ℤ) + 1) ^ k₂ :=
      mul_le_mul_of_nonneg_left hpow2 (by positivity)
    have hmul : ((N₁ : ℤ) * ((p.1 : ℤ) + 1) ^ k₁) * ((N₂ : ℤ) * ((p.2 : ℤ) + 1) ^ k₂)
        ≤ ((N₁ : ℤ) * ((m : ℤ) + 1) ^ k₁) * ((N₂ : ℤ) * ((m : ℤ) + 1) ^ k₂) :=
      mul_le_mul hprod1 hprod2 (by positivity) (by positivity)
    calc |PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g|
        = |PowerSeries.coeff p.1 f| * |PowerSeries.coeff p.2 g| := abs_mul _ _
      _ ≤ ((N₁ : ℤ) * ((p.1 : ℤ) + 1) ^ k₁) * ((N₂ : ℤ) * ((p.2 : ℤ) + 1) ^ k₂) :=
          mul_le_mul (hf p.1) (hg p.2) (abs_nonneg _) (by positivity)
      _ ≤ ((N₁ : ℤ) * ((m : ℤ) + 1) ^ k₁) * ((N₂ : ℤ) * ((m : ℤ) + 1) ^ k₂) := hmul
      _ = ((N₁ : ℤ) * (N₂ : ℤ)) * (((m : ℤ) + 1) ^ k₁ * ((m : ℤ) + 1) ^ k₂) := by ring
  have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, |PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g|
      ≤ ∑ _p ∈ Finset.HasAntidiagonal.antidiagonal m, ((N₁ : ℤ) * (N₂ : ℤ)) * (((m : ℤ) + 1) ^ k₁ * ((m : ℤ) + 1) ^ k₂) :=
    Finset.sum_le_sum hterm
  calc |∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g|
      ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, |PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ Finset.HasAntidiagonal.antidiagonal m, ((N₁ : ℤ) * (N₂ : ℤ)) * (((m : ℤ) + 1) ^ k₁ * ((m : ℤ) + 1) ^ k₂) := hsum
    _ = ((N₁ * N₂ : ℕ) : ℤ) * ((m : ℤ) + 1) ^ (k₁ + k₂ + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.Nat.card_antidiagonal]
        push_cast
        rw [pow_add, pow_one]
        ring

