import Mathlib

namespace GasCrossPlaceComaximalProof

private def step1 (p₁ p₂ : ℕ) (s t r : ℤ) : ℤ × ℤ :=
  (r * s + (p₂ : ℤ) * Int.ediv (r * t) (p₁ : ℤ), Int.emod (r * t) (p₁ : ℤ))

private lemma step1_eq (p₁ p₂ : ℕ) (s t r : ℤ)
    (hst : (p₁ : ℤ) * s + (p₂ : ℤ) * t = 1) :
    (p₁ : ℤ) * (step1 p₁ p₂ s t r).1 + (p₂ : ℤ) * (step1 p₁ p₂ s t r).2 = r := by
  unfold step1
  have hmod : (p₁ : ℤ) * Int.ediv (r * t) (p₁ : ℤ) + Int.emod (r * t) (p₁ : ℤ) = r * t :=
    Int.mul_ediv_add_emod (r * t) (p₁ : ℤ)
  linear_combination r * hst + (p₂ : ℤ) * hmod

private lemma step1_snd_bounds (p₁ p₂ : ℕ) (hp₁ : 0 < p₁) (s t r : ℤ) :
    0 ≤ (step1 p₁ p₂ s t r).2 ∧ (step1 p₁ p₂ s t r).2 < (p₁ : ℤ) := by
  unfold step1
  have hp₁z : (0 : ℤ) < (p₁ : ℤ) := Int.natCast_pos.mpr hp₁
  exact ⟨Int.emod_nonneg (r * t) (ne_of_gt hp₁z), Int.emod_lt_of_pos (r * t) hp₁z⟩

private def seq1 (p₁ p₂ : ℕ) (s t : ℤ) : ℕ → ℤ × ℤ
  | 0 => step1 p₁ p₂ s t (-1)
  | n + 1 => step1 p₁ p₂ s t ((seq1 p₁ p₂ s t n).1 + (seq1 p₁ p₂ s t n).2)

private lemma seq1_snd_bounds (p₁ p₂ : ℕ) (hp₁ : 0 < p₁) (s t : ℤ) (n : ℕ) :
    0 ≤ (seq1 p₁ p₂ s t n).2 ∧ (seq1 p₁ p₂ s t n).2 < (p₁ : ℤ) := by
  cases n with
  | zero => exact step1_snd_bounds p₁ p₂ hp₁ s t (-1)
  | succ n => exact step1_snd_bounds p₁ p₂ hp₁ s t ((seq1 p₁ p₂ s t n).1 + (seq1 p₁ p₂ s t n).2)

private lemma seq1_fst_abs_le (p₁ p₂ : ℕ) (hp₁ : 2 ≤ p₁) (s t : ℤ)
    (hst : (p₁ : ℤ) * s + (p₂ : ℤ) * t = 1) (n : ℕ) :
    |(seq1 p₁ p₂ s t n).1| ≤ 2 * ((p₂ : ℤ) + 1) := by
  have hp₁pos : 0 < p₁ := by omega
  have hp₁z : (2 : ℤ) ≤ (p₁ : ℤ) := by exact_mod_cast hp₁
  have hp₂z : (0 : ℤ) ≤ (p₂ : ℤ) := Int.natCast_nonneg p₂
  have hprod : 0 ≤ ((p₁ : ℤ) - 2) * (p₂ : ℤ) := mul_nonneg (by linarith) hp₂z
  induction n with
  | zero =>
    have heq : (p₁ : ℤ) * (seq1 p₁ p₂ s t 0).1 + (p₂ : ℤ) * (seq1 p₁ p₂ s t 0).2 = -1 :=
      step1_eq p₁ p₂ s t (-1) hst
    have hc := seq1_snd_bounds p₁ p₂ hp₁pos s t 0
    have hmul_hi : (p₂ : ℤ) * (seq1 p₁ p₂ s t 0).2 ≤ (p₂ : ℤ) * (p₁ : ℤ) :=
      mul_le_mul_of_nonneg_left (le_of_lt hc.2) hp₂z
    have hmul_lo : 0 ≤ (p₂ : ℤ) * (seq1 p₁ p₂ s t 0).2 := mul_nonneg hp₂z hc.1
    rw [abs_le]
    constructor <;> nlinarith
  | succ n ih =>
    have heq :
        (p₁ : ℤ) * (seq1 p₁ p₂ s t (n + 1)).1 + (p₂ : ℤ) * (seq1 p₁ p₂ s t (n + 1)).2 =
          (seq1 p₁ p₂ s t n).1 + (seq1 p₁ p₂ s t n).2 :=
      step1_eq p₁ p₂ s t ((seq1 p₁ p₂ s t n).1 + (seq1 p₁ p₂ s t n).2) hst
    have hcn := seq1_snd_bounds p₁ p₂ hp₁pos s t n
    have hcn1 := seq1_snd_bounds p₁ p₂ hp₁pos s t (n + 1)
    have hbn := abs_le.mp ih
    have hmul_hi : (p₂ : ℤ) * (seq1 p₁ p₂ s t (n + 1)).2 ≤ (p₂ : ℤ) * (p₁ : ℤ) :=
      mul_le_mul_of_nonneg_left (le_of_lt hcn1.2) hp₂z
    have hmul_lo : 0 ≤ (p₂ : ℤ) * (seq1 p₁ p₂ s t (n + 1)).2 := mul_nonneg hp₂z hcn1.1
    rw [abs_le]
    constructor <;> nlinarith

private def seq2 (p m : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 =>
    let r := (m : ℤ) * (seq2 p m n).2 - (seq2 p m n).1
    (-Int.ediv r (p : ℤ), Int.emod r (p : ℤ))

private lemma seq2_step_eq (p m : ℕ) (n : ℕ) :
    (seq2 p m n).1 - (p : ℤ) * (seq2 p m (n + 1)).1 +
      (seq2 p m (n + 1)).2 - (m : ℤ) * (seq2 p m n).2 = 0 := by
  dsimp [seq2]
  have hmod :
      (p : ℤ) * Int.ediv ((m : ℤ) * (seq2 p m n).2 - (seq2 p m n).1) (p : ℤ) +
        Int.emod ((m : ℤ) * (seq2 p m n).2 - (seq2 p m n).1) (p : ℤ) =
      (m : ℤ) * (seq2 p m n).2 - (seq2 p m n).1 :=
    Int.mul_ediv_add_emod ((m : ℤ) * (seq2 p m n).2 - (seq2 p m n).1) (p : ℤ)
  linarith

private lemma seq2_snd_bounds (p m : ℕ) (hp : 2 ≤ p) (n : ℕ) :
    0 ≤ (seq2 p m n).2 ∧ (seq2 p m n).2 < (p : ℤ) := by
  have hpz : (0 : ℤ) < (p : ℤ) := by omega
  cases n with
  | zero =>
    dsimp [seq2]
    omega
  | succ n =>
    dsimp [seq2]
    exact ⟨Int.emod_nonneg _ (ne_of_gt hpz), Int.emod_lt_of_pos _ hpz⟩

private lemma seq2_fst_abs_le (p m : ℕ) (hp : 2 ≤ p) (n : ℕ) :
    |(seq2 p m n).1| ≤ 2 * ((m : ℤ) + 1) := by
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hmz : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
  have hprod : 0 ≤ ((p : ℤ) - 2) * (m : ℤ) := mul_nonneg (by linarith) hmz
  induction n with
  | zero =>
    dsimp [seq2]
    rw [abs_zero]
    linarith
  | succ n ih =>
    have heq := seq2_step_eq p m n
    have hcn := seq2_snd_bounds p m hp n
    have hcn1 := seq2_snd_bounds p m hp (n + 1)
    have hbn := abs_le.mp ih
    have hmul_hi : (m : ℤ) * (seq2 p m n).2 ≤ (m : ℤ) * (p : ℤ) :=
      mul_le_mul_of_nonneg_left (le_of_lt hcn.2) hmz
    have hmul_lo : 0 ≤ (m : ℤ) * (seq2 p m n).2 := mul_nonneg hmz hcn.1
    rw [abs_le]
    constructor <;> nlinarith

private lemma coeff_zero_mul_X_sub_nat (u : PowerSeries ℤ) (p : ℕ) :
    PowerSeries.coeff 0 (u * (PowerSeries.X - (p : PowerSeries ℤ))) =
      -(p : ℤ) * PowerSeries.coeff 0 u := by
  rw [mul_sub, map_sub, PowerSeries.coeff_zero_mul_X, ← map_natCast (PowerSeries.C (R := ℤ)) p,
    PowerSeries.coeff_mul_C]
  ring

private lemma coeff_succ_mul_X_sub_nat (u : PowerSeries ℤ) (p n : ℕ) :
    PowerSeries.coeff (n + 1) (u * (PowerSeries.X - (p : PowerSeries ℤ))) =
      PowerSeries.coeff n u - (p : ℤ) * PowerSeries.coeff (n + 1) u := by
  rw [mul_sub, map_sub, PowerSeries.coeff_succ_mul_X, ← map_natCast (PowerSeries.C (R := ℤ)) p,
    PowerSeries.coeff_mul_C]
  ring

private lemma coeff_zero_mul_one_sub_nat_mul_X (v : PowerSeries ℤ) (m : ℕ) :
    PowerSeries.coeff 0 (v * (1 - (m : PowerSeries ℤ) * PowerSeries.X)) =
      PowerSeries.coeff 0 v := by
  rw [mul_sub, mul_one, ← mul_assoc, map_sub, PowerSeries.coeff_zero_mul_X, sub_zero]

private lemma coeff_succ_mul_one_sub_nat_mul_X (v : PowerSeries ℤ) (m n : ℕ) :
    PowerSeries.coeff (n + 1) (v * (1 - (m : PowerSeries ℤ) * PowerSeries.X)) =
      PowerSeries.coeff (n + 1) v - (m : ℤ) * PowerSeries.coeff n v := by
  rw [mul_sub, mul_one, ← mul_assoc, map_sub, PowerSeries.coeff_succ_mul_X,
    ← map_natCast (PowerSeries.C (R := ℤ)) m, PowerSeries.coeff_mul_C]
  ring

private lemma part1 (p₁ p₂ : ℕ) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) :
    ∃ u v : PowerSeries ℤ,
      (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n u| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧
      (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n v| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧
      u * (PowerSeries.X - (p₁ : PowerSeries ℤ)) + v * (PowerSeries.X - (p₂ : PowerSeries ℤ)) = 1 := by
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  let s : ℤ := Nat.gcdA p₁ p₂
  let t : ℤ := Nat.gcdB p₁ p₂
  have hst : (p₁ : ℤ) * s + (p₂ : ℤ) * t = 1 := by
    have hgcd := Nat.gcd_eq_gcd_ab p₁ p₂
    rw [hcop.gcd_eq_one] at hgcd
    exact hgcd.symm
  let u : PowerSeries ℤ := PowerSeries.mk (fun n => (seq1 p₁ p₂ s t n).1)
  let v : PowerSeries ℤ := PowerSeries.mk (fun n => (seq1 p₁ p₂ s t n).2)
  refine ⟨u, v, ?_, ?_, ?_⟩
  · refine ⟨2 * (p₂ + 1), 0, fun n => ?_⟩
    rw [pow_zero, mul_one, PowerSeries.coeff_mk]
    push_cast
    exact seq1_fst_abs_le p₁ p₂ hp₁.two_le s t hst n
  · refine ⟨p₁, 0, fun n => ?_⟩
    rw [pow_zero, mul_one, PowerSeries.coeff_mk]
    have hc := seq1_snd_bounds p₁ p₂ hp₁.pos s t n
    rw [abs_of_nonneg hc.1]
    exact le_of_lt hc.2
  · ext n
    cases n with
    | zero =>
      rw [map_add, coeff_zero_mul_X_sub_nat, coeff_zero_mul_X_sub_nat, PowerSeries.coeff_zero_one,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      have heq : (p₁ : ℤ) * (seq1 p₁ p₂ s t 0).1 + (p₂ : ℤ) * (seq1 p₁ p₂ s t 0).2 = -1 :=
        step1_eq p₁ p₂ s t (-1) hst
      linarith
    | succ n =>
      rw [map_add, coeff_succ_mul_X_sub_nat, coeff_succ_mul_X_sub_nat, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero n), PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      have heq :
          (p₁ : ℤ) * (seq1 p₁ p₂ s t (n + 1)).1 + (p₂ : ℤ) * (seq1 p₁ p₂ s t (n + 1)).2 =
            (seq1 p₁ p₂ s t n).1 + (seq1 p₁ p₂ s t n).2 :=
        step1_eq p₁ p₂ s t ((seq1 p₁ p₂ s t n).1 + (seq1 p₁ p₂ s t n).2) hst
      linarith

private lemma part2 (p m : ℕ) (hp : p.Prime) (_hm : 2 ≤ m) :
    ∃ u v : PowerSeries ℤ,
      (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n u| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧
      (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n v| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧
      u * (PowerSeries.X - (p : PowerSeries ℤ)) + v * (1 - (m : PowerSeries ℤ) * PowerSeries.X) = 1 := by
  let u : PowerSeries ℤ := PowerSeries.mk (fun n => (seq2 p m n).1)
  let v : PowerSeries ℤ := PowerSeries.mk (fun n => (seq2 p m n).2)
  refine ⟨u, v, ?_, ?_, ?_⟩
  · refine ⟨2 * (m + 1), 0, fun n => ?_⟩
    rw [pow_zero, mul_one, PowerSeries.coeff_mk]
    push_cast
    exact seq2_fst_abs_le p m hp.two_le n
  · refine ⟨p, 0, fun n => ?_⟩
    rw [pow_zero, mul_one, PowerSeries.coeff_mk]
    have hc := seq2_snd_bounds p m hp.two_le n
    rw [abs_of_nonneg hc.1]
    exact le_of_lt hc.2
  · ext n
    cases n with
    | zero =>
      rw [map_add, coeff_zero_mul_X_sub_nat, coeff_zero_mul_one_sub_nat_mul_X,
        PowerSeries.coeff_zero_one, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      dsimp [seq2]
      ring
    | succ n =>
      rw [map_add, coeff_succ_mul_X_sub_nat, coeff_succ_mul_one_sub_nat_mul_X,
        PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      linarith [seq2_step_eq p m n]

end GasCrossPlaceComaximalProof

theorem Conjectures.Goldbach.GasCrossPlaceComaximal : (∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime → p₁ ≠ p₂ → ∃ u v : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n u| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n v| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ u * (PowerSeries.X - (p₁ : PowerSeries ℤ)) + v * (PowerSeries.X - (p₂ : PowerSeries ℤ)) = 1) ∧ (∀ p m : ℕ, p.Prime → 2 ≤ m → ∃ u v : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n u| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n v| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ u * (PowerSeries.X - (p : PowerSeries ℤ)) + v * (1 - (m : PowerSeries ℤ) * PowerSeries.X) = 1) :=
  ⟨GasCrossPlaceComaximalProof.part1, GasCrossPlaceComaximalProof.part2⟩
