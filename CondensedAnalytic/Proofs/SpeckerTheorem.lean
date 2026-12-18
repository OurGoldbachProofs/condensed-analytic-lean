import CondensedAnalytic.FullMasterGlue
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Self-Conquered Boss 3: Ernst Specker's 1950 Theorem (`CondensedAnalytic.Proofs.SpeckerTheorem`)

Direct, zero-`sorry`, pure-Mathlib Lean 4.36.0 proof of Specker's Theorem (1950), the exact
algebraic engine behind Scholze's *Lectures on Condensed Mathematics* (Lecture V, Prop. 5.7) and
*Analytic Stacks* (Lecture 5, `P^■ ≅ ∏_ℕ ℤ`):
> Every additive group homomorphism `f : (ℕ → ℤ) →+ ℤ` vanishes on `Pi.single n 1` for all
> sufficiently large `n`, and equals `a ↦ ∑' n : ℕ, f (Pi.single n 1) * a n`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace CondensedAnalytic.Proofs

/-- Head-tail decomposition lemma: for any `f : (ℕ → ℤ) →+ ℤ`, `q ≥ 2`, and sequence `a : ℕ → ℤ`
with `q^n ∣ a n` for all `n`, if `f` vanishes on all basis vectors `Pi.single n 1`, then `f a = 0`. -/
private lemma specker_zero_of_pow_dvd
    (f : (ℕ → ℤ) →+ ℤ) (hf : ∀ n : ℕ, f (Pi.single n 1) = 0)
    (q : ℕ) (hq : 2 ≤ q) (a : ℕ → ℤ) (ha : ∀ n : ℕ, ((q : ℤ) ^ n) ∣ a n) :
    f a = 0 := by
  have hdvd : ∀ k : ℕ, ((q : ℤ) ^ k) ∣ f a := by
    intro k
    let head : ℕ → ℤ := fun n => if n < k then a n else 0
    let tail : ℕ → ℤ := fun n => if n < k then 0 else a n
    have hsplit : a = head + tail := by
      ext n
      by_cases hn : n < k <;> simp [head, tail, hn]
    have hhead_eq : head = ∑ n ∈ Finset.range k, a n • (Pi.single n (1 : ℤ) : ℕ → ℤ) := by
      ext m
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero, head]
      by_cases hm : m < k
      · simp [hm]
      · simp only [hm, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun n hn => ?_
        have hlt : n < k := Finset.mem_range.mp hn
        simp [show m ≠ n by omega]
    have hhead_zero : f head = 0 := by
      rw [hhead_eq, map_sum]
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [map_zsmul, hf n, smul_zero]
    have htail_dvd : ∀ n : ℕ, ((q : ℤ) ^ k) ∣ tail n := by
      intro n
      by_cases hn : n < k
      · simp [tail, hn]
      · simp only [tail, hn, ↓reduceIte]
        have hle : k ≤ n := Nat.le_of_not_lt hn
        exact dvd_trans (pow_dvd_pow (q : ℤ) hle) (ha n)
    choose b hb using htail_dvd
    have htail_eq : tail = ((q : ℤ) ^ k) • b := by
      ext n
      simpa [Pi.smul_apply, smul_eq_mul] using hb n
    have hfa : f a = ((q : ℤ) ^ k) * f b := by
      rw [hsplit, map_add, hhead_zero, zero_add, htail_eq, map_zsmul, smul_eq_mul]
    exact ⟨f b, hfa⟩
  by_contra hne
  have hpos : 0 < (f a).natAbs := Int.natAbs_pos.mpr hne
  let k := (f a).natAbs + 1
  have hk_dvd : q ^ k ∣ (f a).natAbs := by
    have h1 := hdvd k
    rw [← Int.natCast_pow, Int.natCast_dvd] at h1
    exact h1
  have hle : q ^ k ≤ (f a).natAbs := Nat.le_of_dvd hpos hk_dvd
  have hlt : (f a).natAbs < q ^ k := by
    have h2 : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq k
    have h3 : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  omega

/-- Part 1 of Specker's Theorem (Bézout `2^n, 3^n` splitting): if `f : (ℕ → ℤ) →+ ℤ` vanishes on
all standard basis vectors `Pi.single n 1`, then `f = 0`. -/
theorem specker_eq_zero_of_single_eq_zero
    (f : (ℕ → ℤ) →+ ℤ) (hf : ∀ n : ℕ, f (Pi.single n 1) = 0) :
    ∀ a : ℕ → ℤ, f a = 0 := by
  intro a
  have hbez : ∀ n : ℕ, ∃ u v : ℤ, u * (2 : ℤ) ^ n + v * (3 : ℤ) ^ n = 1 := by
    intro n
    have hcop : Nat.Coprime (2 ^ n) (3 ^ n) :=
      (by decide : Nat.Coprime 2 3).pow n n
    refine ⟨Nat.gcdA (2 ^ n) (3 ^ n), Nat.gcdB (2 ^ n) (3 ^ n), ?_⟩
    have hg := Nat.gcd_eq_gcd_ab (2 ^ n) (3 ^ n)
    rw [hcop.gcd_eq_one] at hg
    push_cast at hg
    linarith
  choose u v huv using hbez
  let x : ℕ → ℤ := fun n => a n * u n * (2 : ℤ) ^ n
  let y : ℕ → ℤ := fun n => a n * v n * (3 : ℤ) ^ n
  have hxy : a = x + y := by
    ext n
    change a n = a n * u n * (2 : ℤ) ^ n + a n * v n * (3 : ℤ) ^ n
    calc a n = a n * 1 := (mul_one _).symm
      _ = a n * (u n * (2 : ℤ) ^ n + v n * (3 : ℤ) ^ n) := by rw [huv n]
      _ = a n * u n * (2 : ℤ) ^ n + a n * v n * (3 : ℤ) ^ n := by ring
  have hx : f x = 0 := specker_zero_of_pow_dvd f hf 2 (by omega) x (fun n => ⟨a n * u n, by ring⟩)
  have hy : f y = 0 := specker_zero_of_pow_dvd f hf 3 (by omega) y (fun n => ⟨a n * v n, by ring⟩)
  rw [hxy, map_add, hx, hy, add_zero]

/-- Structural-recursion pair `(a m, S m)` where `S m = ∑ i ∈ range m, a i * |c i|` and
`a (m + 1) = (2 * (S m + a m * |c m|) + m + 2) * a m`. -/
private def speckerPair (c : ℕ → ℤ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | m + 1 =>
    let p := speckerPair c m
    let S' := p.2 + p.1 * (c m).natAbs
    ((2 * S' + m + 2) * p.1, S')

private def speckerSeq (c : ℕ → ℤ) (m : ℕ) : ℕ := (speckerPair c m).1

private lemma speckerPair_snd_eq_sum (c : ℕ → ℤ) :
    ∀ m : ℕ, (speckerPair c m).2 = ∑ i ∈ Finset.range m, speckerSeq c i * (c i).natAbs
  | 0 => rfl
  | m + 1 => by
    simp only [speckerPair, Finset.sum_range_succ, speckerSeq, speckerPair_snd_eq_sum c m]

private lemma speckerSeq_pos (c : ℕ → ℤ) : ∀ m : ℕ, 1 ≤ speckerSeq c m
  | 0 => le_refl 1
  | m + 1 => by
    have ih := speckerSeq_pos c m
    change 1 ≤ (2 * ((speckerPair c m).2 + speckerSeq c m * (c m).natAbs) + m + 2) * speckerSeq c m
    exact Nat.mul_pos (by omega) ih

private lemma speckerSeq_ge_id (c : ℕ → ℤ) : ∀ m : ℕ, m ≤ speckerSeq c m
  | 0 => Nat.zero_le 1
  | m + 1 => by
    have hpos := speckerSeq_pos c m
    change m + 1 ≤
      (2 * ((speckerPair c m).2 + speckerSeq c m * (c m).natAbs) + m + 2) * speckerSeq c m
    have h1 : m + 2 ≤ 2 * ((speckerPair c m).2 + speckerSeq c m * (c m).natAbs) + m + 2 := by omega
    have h2 := Nat.mul_le_mul h1 hpos
    omega

private lemma speckerSeq_dvd (c : ℕ → ℤ) {m j : ℕ} (hmj : m ≤ j) :
    speckerSeq c m ∣ speckerSeq c j := by
  induction j, hmj using Nat.le_induction with
  | base => exact dvd_refl _
  | succ k _ ih =>
    change speckerSeq c m ∣
      (2 * ((speckerPair c k).2 + speckerSeq c k * (c k).natAbs) + k + 2) * speckerSeq c k
    exact dvd_mul_of_dvd_right ih _

private lemma speckerSeq_ge_double_sum (c : ℕ → ℤ) (r : ℕ) :
    2 * (∑ i ∈ Finset.range (r + 1), speckerSeq c i * (c i).natAbs) + 2 ≤ speckerSeq c (r + 1) := by
  have hpos := speckerSeq_pos c r
  have hsum : ∑ i ∈ Finset.range (r + 1), speckerSeq c i * (c i).natAbs =
      (speckerPair c r).2 + speckerSeq c r * (c r).natAbs := by
    rw [Finset.sum_range_succ, ← speckerPair_snd_eq_sum c r]
  rw [hsum]
  change 2 * ((speckerPair c r).2 + speckerSeq c r * (c r).natAbs) + 2 ≤
    (2 * ((speckerPair c r).2 + speckerSeq c r * (c r).natAbs) + r + 2) * speckerSeq c r
  have h1 : 2 * ((speckerPair c r).2 + speckerSeq c r * (c r).natAbs) + 2 ≤
      2 * ((speckerPair c r).2 + speckerSeq c r * (c r).natAbs) + r + 2 := by omega
  have h2 := Nat.mul_le_mul h1 hpos
  simpa using h2

/-- Part 2 of Specker's Theorem: if `g : (ℕ → ℤ) →+ ℤ` satisfies `g (Pi.single i 1) ≠ 0` for all
`i : ℕ`, we derive a contradiction via the fast-growing divisibility sequence `speckerSeq`. -/
private lemma specker_not_all_nonzero (g : (ℕ → ℤ) →+ ℤ)
    (hgc : ∀ i : ℕ, g (Pi.single i 1) ≠ 0) : False := by
  let c : ℕ → ℤ := fun i => g (Pi.single i 1)
  let a : ℕ → ℕ := speckerSeq c
  let seq : ℕ → ℤ := fun i => (a i : ℤ)
  let G : ℤ := g seq
  let s : ℕ → ℤ := fun r => ∑ i ∈ Finset.range r, (a i : ℤ) * c i
  have hdvd : ∀ r : ℕ, (a r : ℤ) ∣ G - s r := by
    intro r
    let head : ℕ → ℤ := fun i => if i < r then (a i : ℤ) else 0
    let tail : ℕ → ℤ := fun i => if i < r then 0 else (a i : ℤ)
    have hsplit : seq = head + tail := by
      ext i
      by_cases hi : i < r <;> simp [seq, head, tail, hi]
    have hhead_eq : head = ∑ i ∈ Finset.range r, (a i : ℤ) • (Pi.single i (1 : ℤ) : ℕ → ℤ) := by
      ext m
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero, head]
      by_cases hm : m < r
      · simp [hm]
      · simp only [hm, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun i hi => ?_
        have hlt : i < r := Finset.mem_range.mp hi
        simp [show m ≠ i by omega]
    have hghead : g head = s r := by
      rw [hhead_eq, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, smul_eq_mul]
    have htail_dvd : ∀ i : ℕ, (a r : ℤ) ∣ tail i := by
      intro i
      by_cases hi : i < r
      · simp [tail, hi]
      · simp only [tail, hi, ↓reduceIte]
        exact Int.ofNat_dvd.mpr (speckerSeq_dvd c (Nat.le_of_not_lt hi))
    choose q hq using htail_dvd
    have htail_eq : tail = (a r : ℤ) • q := by
      ext i
      simpa [Pi.smul_apply, smul_eq_mul] using hq i
    have hG : G - s r = (a r : ℤ) * g q := by
      have h1 : G = s r + (a r : ℤ) * g q := by
        calc G = g (head + tail) := congrArg g hsplit
          _ = g head + g tail := map_add g head tail
          _ = s r + (a r : ℤ) * g q := by rw [hghead, htail_eq, map_zsmul, smul_eq_mul]
      linarith
    exact ⟨g q, hG⟩
  have heq_s : ∀ r : ℕ, 2 * G.natAbs + 1 ≤ r + 1 → G = s (r + 1) := by
    intro r hr
    by_contra hne
    have hdiff_ne : G - s (r + 1) ≠ 0 := sub_ne_zero.mpr hne
    have hnat_dvd : a (r + 1) ∣ (G - s (r + 1)).natAbs := by
      have h1 := hdvd (r + 1)
      rwa [Int.natCast_dvd] at h1
    have hle_diff : a (r + 1) ≤ (G - s (r + 1)).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hdiff_ne) hnat_dvd
    have hs_abs : (s (r + 1)).natAbs ≤ ∑ i ∈ Finset.range (r + 1), a i * (c i).natAbs := by
      have h1 : |s (r + 1)| ≤ ∑ i ∈ Finset.range (r + 1), |(a i : ℤ) * c i| :=
        Finset.abs_sum_le_sum_abs _ _
      have h2 : (∑ i ∈ Finset.range (r + 1), |(a i : ℤ) * c i|) =
          ((∑ i ∈ Finset.range (r + 1), a i * (c i).natAbs : ℕ) : ℤ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, Int.abs_natCast]
      have h3 : ((s (r + 1)).natAbs : ℤ) ≤
          ((∑ i ∈ Finset.range (r + 1), a i * (c i).natAbs : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs, ← h2]
        exact h1
      exact Int.ofNat_le.mp h3
    have htri : (G - s (r + 1)).natAbs ≤ G.natAbs + (s (r + 1)).natAbs := by
      have h1 : |G - s (r + 1)| ≤ |G| + |s (r + 1)| := abs_sub G (s (r + 1))
      have h2 : ((G - s (r + 1)).natAbs : ℤ) ≤ (G.natAbs : ℤ) + ((s (r + 1)).natAbs : ℤ) := by
        simpa [Int.natCast_natAbs] using h1
      omega
    have hge1 : 2 * G.natAbs + 1 ≤ a (r + 1) := le_trans hr (speckerSeq_ge_id c (r + 1))
    have hge2 : 2 * (∑ i ∈ Finset.range (r + 1), a i * (c i).natAbs) + 2 ≤ a (r + 1) :=
      speckerSeq_ge_double_sum c r
    omega
  let r₀ := 2 * G.natAbs
  have h1 : G = s (r₀ + 1) := heq_s r₀ (le_refl _)
  have h2 : G = s (r₀ + 2) := heq_s (r₀ + 1) (by omega)
  have h3 : s (r₀ + 2) = s (r₀ + 1) + (a (r₀ + 1) : ℤ) * c (r₀ + 1) :=
    Finset.sum_range_succ _ (r₀ + 1)
  have hprod : (a (r₀ + 1) : ℤ) * c (r₀ + 1) = 0 := by linarith
  have hapos : (a (r₀ + 1) : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (Nat.ne_of_gt (speckerSeq_pos c (r₀ + 1)))
  exact hgc (r₀ + 1) ((mul_eq_zero.mp hprod).resolve_left hapos)

open scoped Classical in
/-- **BOSS 3 (Ernst Specker's 1950 Theorem)**:
`Hom_Ab(∏_ℕ ℤ, ℤ) ≅ ⊕_ℕ ℤ` — discharges `SpeckerTheoremIntInput` unconditionally! -/
theorem speckerTheoremInt_proved : SpeckerTheoremIntInput := by
  intro f
  have hfin : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f (Pi.single n 1) = 0 := by
    by_contra hnot
    push Not at hnot
    let step : ℕ → ℕ := fun m => (hnot m).choose
    have hstep_ge : ∀ m : ℕ, m ≤ step m := fun m => (hnot m).choose_spec.1
    have hstep_ne : ∀ m : ℕ, f (Pi.single (step m) 1) ≠ 0 := fun m => (hnot m).choose_spec.2
    let k : ℕ → ℕ := Nat.rec (step 0) (fun _ prev => step (prev + 1))
    have hk_strict : StrictMono k := by
      refine strictMono_nat_of_lt_succ fun i => ?_
      have hge := hstep_ge (k i + 1)
      change k i < step (k i + 1)
      omega
    have hk_ne : ∀ i : ℕ, f (Pi.single (k i) 1) ≠ 0 := by
      intro i
      cases i with
      | zero => exact hstep_ne 0
      | succ j => exact hstep_ne (k j + 1)
    let embedFun (b : ℕ → ℤ) (n : ℕ) : ℤ :=
      @dite ℤ (∃ i : ℕ, k i = n) (Classical.propDecidable _) (fun h => b h.choose) (fun _ => 0)
    let embed : (ℕ → ℤ) →+ (ℕ → ℤ) :=
      { toFun := embedFun
        map_zero' := by
          ext n
          dsimp only [embedFun]
          rcases Classical.em (∃ i : ℕ, k i = n) with h | h <;> simp [h]
        map_add' := fun b₁ b₂ => by
          ext n
          dsimp only [embedFun]
          rcases Classical.em (∃ i : ℕ, k i = n) with h | h <;> simp [h] }
    let g : (ℕ → ℤ) →+ ℤ := f.comp embed
    have hgc : ∀ i : ℕ, g (Pi.single i 1) ≠ 0 := by
      intro i
      have hembed : embed (Pi.single i 1) = Pi.single (k i) 1 := by
        ext n
        simp only [embed, embedFun, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.single_apply]
        rcases Classical.em (n = k i) with rfl | h2
        · have h1 : ∃ j : ℕ, k j = k i := ⟨i, rfl⟩
          simp only [h1, ↓reduceDIte, ↓reduceIte]
          have hch : h1.choose = i := hk_strict.injective h1.choose_spec
          rw [ite_eq_left_iff]
          intro hne
          exact absurd hch hne
        · simp only [h2, ↓reduceIte]
          rcases Classical.em (∃ j : ℕ, k j = n) with h1 | h1
          · simp only [h1, ↓reduceDIte]
            have hch : h1.choose ≠ i := fun h => h2 (h1.choose_spec.symm.trans (congrArg k h))
            rw [ite_eq_right_iff]
            intro heq
            exact absurd heq hch
          · simp only [h1, ↓reduceDIte]
      change f (embed (Pi.single i 1)) ≠ 0
      rw [hembed]
      exact hk_ne i
    exact specker_not_all_nonzero g hgc
  obtain ⟨N, hN⟩ := hfin
  refine ⟨⟨N, hN⟩, fun a => ?_⟩
  let g : (ℕ → ℤ) →+ ℤ :=
    { toFun := fun x => f x - ∑ n ∈ Finset.range N, f (Pi.single n 1) * x n
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring }
  have hg_single : ∀ m : ℕ, g (Pi.single m 1) = 0 := by
    intro m
    dsimp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    by_cases hm : m < N
    · have hsum : (∑ n ∈ Finset.range N, f (Pi.single n 1) * (Pi.single m (1 : ℤ) : ℕ → ℤ) n) =
          f (Pi.single m 1) := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro n _ hne
          simp [Pi.single_eq_of_ne hne]
        · intro hnotmem
          exact absurd (Finset.mem_range.mpr hm) hnotmem
      rw [hsum, sub_self]
    · have hge : N ≤ m := Nat.le_of_not_lt hm
      rw [hN m hge]
      have hsum : (∑ n ∈ Finset.range N, f (Pi.single n 1) * (Pi.single m (1 : ℤ) : ℕ → ℤ) n) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hlt : n < N := Finset.mem_range.mp hn
        simp [Pi.single_eq_of_ne (by omega : n ≠ m)]
      rw [hsum, sub_self]
  have hga : g a = 0 := specker_eq_zero_of_single_eq_zero g hg_single a
  have hfin_sum : f a = ∑ n ∈ Finset.range N, f (Pi.single n 1) * a n := by
    dsimp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hga
    linarith
  rw [hfin_sum, tsum_eq_sum (s := Finset.range N)]
  intro n hn
  have hge : N ≤ n := Nat.le_of_not_lt (by simpa using hn)
  rw [hN n hge, zero_mul]

end CondensedAnalytic.Proofs
