import Mathlib

open scoped BigOperators

private lemma gas_geom_sum_mem_span_p {R : Type*} [CommRing R] (p : ℕ)
    (x y : R) (hxy : x - y ∈ Ideal.span {(p : R)}) :
    (∑ i ∈ Finset.range p, x ^ i * y ^ (p - 1 - i)) ∈ Ideal.span {(p : R)} := by
  set I : Ideal R := Ideal.span {(p : R)}
  have hxq : Ideal.Quotient.mk I x = Ideal.Quotient.mk I y :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem x y).mpr hxy
  have hzero : Ideal.Quotient.mk I (∑ i ∈ Finset.range p, x ^ i * y ^ (p - 1 - i)) = 0 := by
    rw [map_sum]
    have hterm : ∀ i ∈ Finset.range p,
        Ideal.Quotient.mk I (x ^ i * y ^ (p - 1 - i)) = Ideal.Quotient.mk I y ^ (p - 1) := by
      intro i hi
      have hip : i < p := Finset.mem_range.mp hi
      rw [map_mul, map_pow, map_pow, hxq, ← pow_add]
      congr 1
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpzero : (p : R ⧸ I) = 0 := by
      have hmem : (p : R) ∈ I := Ideal.mem_span_singleton_self (p : R)
      have := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      simpa using this
    rw [hpzero, zero_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hzero

private lemma gas_core {R : Type*} [CommRing R] (p k : ℕ) (hk : 1 ≤ k)
    (x y : R) (h : x - y ∈ Ideal.span {(p : R) ^ k}) :
    x ^ p - y ^ p ∈ Ideal.span {(p : R) ^ (k + 1)} := by
  have hle : Ideal.span {(p : R) ^ k} ≤ Ideal.span {(p : R)} := by
    rw [Ideal.span_le]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    change (p : R) ^ k ∈ Ideal.span {(p : R)}
    exact Ideal.mem_span_singleton.mpr ⟨(p : R) ^ (k - 1), by
      rw [← pow_succ', Nat.sub_add_cancel hk]⟩
  have h1 : x - y ∈ Ideal.span {(p : R)} := hle h
  have hS : (∑ i ∈ Finset.range p, x ^ i * y ^ (p - 1 - i)) ∈ Ideal.span {(p : R)} :=
    gas_geom_sum_mem_span_p p x y h1
  have hgeom : (∑ i ∈ Finset.range p, x ^ i * y ^ (p - 1 - i)) * (x - y) = x ^ p - y ^ p :=
    Commute.geom_sum₂_mul (Commute.all x y) p
  have hprod : (∑ i ∈ Finset.range p, x ^ i * y ^ (p - 1 - i)) * (x - y) ∈
      Ideal.span {(p : R)} * Ideal.span {(p : R) ^ k} :=
    Ideal.mul_mem_mul hS h
  rw [Ideal.span_singleton_mul_span_singleton, ← pow_succ'] at hprod
  simpa [hgeom] using hprod

theorem Conjectures.Goldbach.GasPadicFrobeniusLiftStep :
    (∀ (p k : ℕ), p.Prime → 1 ≤ k → ∀ a b : ℤ, ((p : ℤ) ^ k ∣ a - b) → ((p : ℤ) ^ (k + 1) ∣ a ^ p - b ^ p)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 1 ≤ k → ∀ x y : ℤ_[p], ‖x - y‖ ≤ (p : ℝ)⁻¹ ^ k → ‖x ^ p - y ^ p‖ ≤ (p : ℝ)⁻¹ ^ (k + 1)) := by
  constructor
  · intro p k hp hk a b h
    have hmem : a - b ∈ Ideal.span {((p : ℤ) ^ k)} := Ideal.mem_span_singleton.mpr h
    have hres := gas_core p k hk a b hmem
    exact Ideal.mem_span_singleton.mp hres
  · intro p hpinst k hk x y h
    have hmem : x - y ∈ Ideal.span {((p : ℤ_[p]) ^ k)} := by
      rw [← PadicInt.norm_le_pow_iff_mem_span_pow]
      simpa [zpow_neg, zpow_natCast, inv_pow] using h
    have hres := gas_core p k hk x y hmem
    have hz : (p : ℝ) ^ (-((k : ℤ) + 1)) = (p : ℝ)⁻¹ ^ (k + 1) := by
      rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring]
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [← hz]
    rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring]
    rw [PadicInt.norm_le_pow_iff_mem_span_pow]
    exact hres
