import Mathlib

namespace Conjectures.Goldbach.GasHabiroOhtsukiGluing_aux

open scoped BigOperators

private noncomputable def P (c : ℕ → Polynomial ℤ) (n : ℕ) : Polynomial ℤ :=
  c n * ∏ j ∈ Finset.Icc 1 n, (1 - Polynomial.X ^ j : Polynomial ℤ)

private noncomputable def Q (c : ℕ → Polynomial ℤ) (n : ℕ) : Polynomial ℤ :=
  (P c n).comp (Polynomial.X + 1)

private noncomputable def gamma (c : ℕ → Polynomial ℤ) (k : ℕ) : ℤ :=
  (∑ n ∈ Finset.range (k + 1),
    (c n * ∏ j ∈ Finset.Icc 1 n, (1 - Polynomial.X ^ j : Polynomial ℤ)).comp (Polynomial.X + 1)).coeff k

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma X_dvd_shifted_factor (j : ℕ) :
    Polynomial.X ∣ (1 - Polynomial.X ^ j : Polynomial ℤ).comp (Polynomial.X + 1) := by
  have hroot : Polynomial.IsRoot ((1 - Polynomial.X ^ j : Polynomial ℤ).comp (Polynomial.X + 1)) 0 := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_comp]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · simp
  simpa using Polynomial.dvd_iff_isRoot.mpr hroot

private lemma X_pow_dvd_shifted_prod (n : ℕ) :
    Polynomial.X ^ n ∣ (∏ j ∈ Finset.Icc 1 n, (1 - Polynomial.X ^ j : Polynomial ℤ)).comp (Polynomial.X + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), Polynomial.mul_comp, pow_succ]
    exact mul_dvd_mul ih (X_dvd_shifted_factor (m + 1))

private lemma coeff_X_pow_mul_eq_zero :
    ∀ (n k : ℕ) (r : Polynomial ℤ), k < n → (Polynomial.X ^ n * r).coeff k = 0
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, 0, r, _ => by
      rw [pow_succ', mul_assoc]
      exact Polynomial.coeff_X_mul_zero (Polynomial.X ^ n * r)
  | n + 1, k + 1, r, hk => by
      rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul]
      exact coeff_X_pow_mul_eq_zero n k r (by omega)

private lemma coeff_Q_eq_zero_of_lt (c : ℕ → Polynomial ℤ) {k n : ℕ} (hkn : k < n) :
    (Q c n).coeff k = 0 := by
  have hdvd : Polynomial.X ^ n ∣ Q c n := by
    unfold Q P
    rw [Polynomial.mul_comp]
    exact dvd_mul_of_dvd_right (X_pow_dvd_shifted_prod n) _
  rcases hdvd with ⟨r, hr⟩
  rw [hr]
  exact coeff_X_pow_mul_eq_zero n k r hkn

private lemma gamma_eq_sum_range (c : ℕ → Polynomial ℤ) {k N : ℕ} (hkN : k < N) :
    gamma c k = ∑ n ∈ Finset.range N, (Q c n).coeff k := by
  unfold gamma
  have heq : (∑ n ∈ Finset.range (k + 1),
      (c n * ∏ j ∈ Finset.Icc 1 n, (1 - Polynomial.X ^ j : Polynomial ℤ)).comp (Polynomial.X + 1)).coeff k =
      ∑ n ∈ Finset.range (k + 1), (Q c n).coeff k := by
    rw [coeff_finset_sum]
    rfl
  rw [heq]
  refine Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ N)) fun n hnN hnk => ?_
  simp only [Finset.mem_range] at hnN hnk
  exact coeff_Q_eq_zero_of_lt c (by omega : k < n)

private lemma eval_Q_neg_two (c : ℕ → Polynomial ℤ) (n : ℕ) :
    (Q c n).eval (-2) =
      if n = 0 then (c 0).eval (-1)
      else if n = 1 then 2 * (c 1).eval (-1)
      else 0 := by
  have hcomp : (Q c n).eval (-2) = (P c n).eval (-1) := by
    unfold Q
    rw [Polynomial.eval_comp]
    have hx : (Polynomial.X + 1 : Polynomial ℤ).eval (-2) = -1 := by simp
    rw [hx]
  rw [hcomp]
  rcases n with _ | _ | m
  · unfold P
    simp
  · unfold P
    have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := rfl
    rw [hIcc, Finset.prod_singleton]
    simp [Polynomial.eval_mul, Polynomial.eval_sub]
    ring
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_eq_right]
    unfold P
    rw [Polynomial.eval_mul]
    have hmem : (2 : ℕ) ∈ Finset.Icc 1 (m + 2) := by
      simp only [Finset.mem_Icc]
      omega
    have hdvd : (1 - Polynomial.X ^ 2 : Polynomial ℤ) ∣
        ∏ j ∈ Finset.Icc 1 (m + 2), (1 - Polynomial.X ^ j : Polynomial ℤ) :=
      Finset.dvd_prod_of_mem (fun j : ℕ => (1 - Polynomial.X ^ j : Polynomial ℤ)) hmem
    rcases hdvd with ⟨r, hr⟩
    rw [hr, Polynomial.eval_mul]
    have hz : (1 - Polynomial.X ^ 2 : Polynomial ℤ).eval (-1) = 0 := by simp
    rw [hz, zero_mul, mul_zero]

private lemma sum_coeff_pow_eq_eval_of_gt_deg (q : Polynomial ℤ) {K : ℕ} (hdeg : q.natDegree < K) (x : ℤ) :
    ∑ k ∈ Finset.range K, q.coeff k * x ^ k = q.eval x := by
  rw [Polynomial.eval_eq_sum_range]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega : q.natDegree + 1 ≤ K)) fun k hkK hkdeg => ?_
  simp only [Finset.mem_range] at hkK hkdeg
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < k), zero_mul]

private lemma norm_two_padic : ‖(2 : ℤ_[2])‖ = (1 / 2 : ℝ) := by
  have h2 : (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) := Nat.cast_two.symm
  rw [congrArg norm h2, PadicInt.norm_p]
  norm_num

private lemma norm_neg_two_padic : ‖(-2 : ℤ_[2])‖ = (1 / 2 : ℝ) := by
  rw [norm_neg, norm_two_padic]

private lemma exists_nat_bound (d : ℕ → ℕ) :
    ∃ K : ℕ → ℕ, (∀ m : ℕ, m + 2 ≤ K m) ∧ (∀ m n : ℕ, n < m + 2 → d n < K m) := by
  refine ⟨fun m => (m + 2) + ∑ n ∈ Finset.range (m + 2), (d n + 1),
    fun m => Nat.le_add_right (m + 2) _, fun m n hn => ?_⟩
  have hle : d n + 1 ≤ ∑ i ∈ Finset.range (m + 2), (d i + 1) :=
    Finset.single_le_sum (f := fun i => d i + 1) (fun i _ => Nat.zero_le (d i + 1)) (Finset.mem_range.mpr hn)
  dsimp only
  omega

private lemma part1_exists_K (c : ℕ → Polynomial ℤ) :
    ∃ K : ℕ → ℕ,
      (∀ m : ℕ, m + 2 ≤ K m) ∧
      (∀ m : ℕ, (2 : ℤ) ^ m ∣
        ((∑ k ∈ Finset.range (K m), gamma c k * (-2 : ℤ) ^ k) -
          ((c 0).eval (-1) + 2 * (c 1).eval (-1)))) := by
  obtain ⟨K, hK_ge, hK_deg⟩ := exists_nat_bound (fun n => (Q c n).natDegree)
  refine ⟨K, hK_ge, fun m => ?_⟩
  set target : ℤ := (c 0).eval (-1) + 2 * (c 1).eval (-1)
  set Km := K m
  have hSK : ∑ k ∈ Finset.range Km, gamma c k * (-2 : ℤ) ^ k =
      ∑ n ∈ Finset.range Km, ∑ k ∈ Finset.range Km, (Q c n).coeff k * (-2 : ℤ) ^ k := by
    calc
      ∑ k ∈ Finset.range Km, gamma c k * (-2 : ℤ) ^ k
        = ∑ k ∈ Finset.range Km, (∑ n ∈ Finset.range Km, (Q c n).coeff k) * (-2 : ℤ) ^ k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [gamma_eq_sum_range c (Finset.mem_range.mp hk)]
      _ = ∑ k ∈ Finset.range Km, ∑ n ∈ Finset.range Km, (Q c n).coeff k * (-2 : ℤ) ^ k := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
      _ = ∑ n ∈ Finset.range Km, ∑ k ∈ Finset.range Km, (Q c n).coeff k * (-2 : ℤ) ^ k :=
          Finset.sum_comm
  have hge : m + 2 ≤ Km := hK_ge m
  have hsplit : Finset.range Km = Finset.range (m + 2) ∪ Finset.Ico (m + 2) Km := by
    ext n
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (m + 2)) (Finset.Ico (m + 2) Km) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_range, Finset.mem_Ico] at hn1 hn2
    omega
  have hSK_split : ∑ k ∈ Finset.range Km, gamma c k * (-2 : ℤ) ^ k =
      (∑ n ∈ Finset.range (m + 2), ∑ k ∈ Finset.range Km, (Q c n).coeff k * (-2 : ℤ) ^ k) +
      (∑ n ∈ Finset.Ico (m + 2) Km, ∑ k ∈ Finset.range Km, (Q c n).coeff k * (-2 : ℤ) ^ k) := by
    rw [hSK, ← Finset.sum_union hdisj, ← hsplit]
  rw [hSK_split]
  have hlow : ∑ n ∈ Finset.range (m + 2), ∑ k ∈ Finset.range Km, (Q c n).coeff k * (-2 : ℤ) ^ k = target := by
    have hev : ∑ n ∈ Finset.range (m + 2), ∑ k ∈ Finset.range Km, (Q c n).coeff k * (-2 : ℤ) ^ k =
        ∑ n ∈ Finset.range (m + 2), (Q c n).eval (-2) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      exact sum_coeff_pow_eq_eval_of_gt_deg (Q c n) (hK_deg m n (Finset.mem_range.mp hn)) (-2)
    rw [hev]
    have h2_split : Finset.range (m + 2) = ({0, 1} : Finset ℕ) ∪ Finset.Ico 2 (m + 2) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico]
      omega
    have h2_disj : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 (m + 2)) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hn1 hn2
      omega
    rw [h2_split, Finset.sum_union h2_disj]
    have htail0 : ∑ n ∈ Finset.Ico 2 (m + 2), (Q c n).eval (-2) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      simp only [Finset.mem_Ico] at hn
      rw [eval_Q_neg_two]
      have hn0 : n ≠ 0 := by omega
      have hn1 : n ≠ 1 := by omega
      simp [hn0, hn1]
    rw [htail0, add_zero, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), eval_Q_neg_two, eval_Q_neg_two]
    simp only [↓reduceIte, Nat.one_ne_zero]
    rfl
  rw [hlow, add_sub_cancel_left]
  refine Finset.dvd_sum fun n hn => ?_
  simp only [Finset.mem_Ico] at hn
  refine Finset.dvd_sum fun k _ => ?_
  by_cases hkn : k < n
  · rw [coeff_Q_eq_zero_of_lt c hkn, zero_mul]
    exact dvd_zero _
  · have hmk : m ≤ k := by omega
    have hpow : (-2 : ℤ) ^ k = (-2 : ℤ) ^ m * (-2 : ℤ) ^ (k - m) := by
      rw [← pow_add, Nat.add_sub_cancel' hmk]
    have hdvd2 : (2 : ℤ) ^ m ∣ (-2 : ℤ) ^ m := by
      have heq : (-2 : ℤ) = (2 : ℤ) * (-1 : ℤ) := by ring
      rw [heq, mul_pow]
      exact dvd_mul_right _ _
    rw [hpow, ← mul_assoc, mul_comm ((Q c n).coeff k)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd2 _) _

private lemma part1 (c : ℕ → Polynomial ℤ) :
    (∑' k : ℕ, (gamma c k : ℤ_[2]) * (-2 : ℤ_[2]) ^ k) =
      (((c 0).eval (-1) + 2 * (c 1).eval (-1) : ℤ) : ℤ_[2]) := by
  have hnorm_term : ∀ k : ℕ, ‖(gamma c k : ℤ_[2]) * (-2 : ℤ_[2]) ^ k‖ ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    have h1 : ‖(gamma c k : ℤ_[2]) * (-2 : ℤ_[2]) ^ k‖ ≤
        ‖(gamma c k : ℤ_[2])‖ * ‖(-2 : ℤ_[2]) ^ k‖ := norm_mul_le _ _
    have h2 : ‖(-2 : ℤ_[2]) ^ k‖ ≤ ‖(-2 : ℤ_[2])‖ ^ k := norm_pow_le (-2 : ℤ_[2]) k
    have h3 : ‖(gamma c k : ℤ_[2])‖ ≤ 1 := PadicInt.norm_le_one _
    rw [norm_neg_two_padic] at h2
    calc
      ‖(gamma c k : ℤ_[2]) * (-2 : ℤ_[2]) ^ k‖
        ≤ ‖(gamma c k : ℤ_[2])‖ * ‖(-2 : ℤ_[2]) ^ k‖ := h1
      _ ≤ 1 * (1 / 2 : ℝ) ^ k := mul_le_mul h3 h2 (norm_nonneg _) zero_le_one
      _ = (1 / 2 : ℝ) ^ k := one_mul _
  have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum_norm : Summable (fun k : ℕ => ‖(gamma c k : ℤ_[2]) * (-2 : ℤ_[2]) ^ k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_term hgeom
  have hsum : Summable (fun k : ℕ => (gamma c k : ℤ_[2]) * (-2 : ℤ_[2]) ^ k) :=
    hsum_norm.of_norm
  obtain ⟨K, hK_ge, hdvd_diff⟩ := part1_exists_K c
  obtain ⟨target, htarget⟩ : ∃ target : ℤ, target = (c 0).eval (-1) + 2 * (c 1).eval (-1) := ⟨_, rfl⟩
  rw [← htarget] at hdvd_diff ⊢
  obtain ⟨S, hS_def⟩ : ∃ S : ℕ → ℤ, ∀ N : ℕ, S N = ∑ k ∈ Finset.range N, gamma c k * (-2 : ℤ) ^ k :=
    ⟨fun N => ∑ k ∈ Finset.range N, gamma c k * (-2 : ℤ) ^ k, fun _ => rfl⟩
  have hK_tendsto : Filter.Tendsto K Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun m => Nat.le_trans (Nat.le_add_right m 2) (hK_ge m)) Filter.tendsto_id
  have htend_tsum : Filter.Tendsto (fun m : ℕ => (S (K m) : ℤ_[2])) Filter.atTop
      (nhds (∑' k : ℕ, (gamma c k : ℤ_[2]) * (-2 : ℤ_[2]) ^ k)) := by
    have hcomp := hsum.hasSum.tendsto_sum_nat.comp hK_tendsto
    refine hcomp.congr fun m => ?_
    dsimp only [Function.comp_apply]
    rw [hS_def]
    push_cast
    rfl
  have htend_target : Filter.Tendsto (fun m : ℕ => (S (K m) : ℤ_[2])) Filter.atTop
      (nhds (target : ℤ_[2])) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
    have hm_dvd : (2 : ℤ) ^ m ∣ (S (K m) - target) := by
      rw [hS_def]
      exact hdvd_diff m
    rcases hm_dvd with ⟨d, hd⟩
    have hsub : (S (K m) : ℤ_[2]) - (target : ℤ_[2]) = ((2 : ℤ_[2]) ^ m) * (d : ℤ_[2]) := by
      have hcast : ((S (K m) - target : ℤ) : ℤ_[2]) = (((2 : ℤ) ^ m * d : ℤ) : ℤ_[2]) := congrArg Int.cast hd
      push_cast at hcast
      exact hcast
    rw [hsub]
    have h1 : ‖((2 : ℤ_[2]) ^ m) * (d : ℤ_[2])‖ ≤ ‖(2 : ℤ_[2]) ^ m‖ * ‖(d : ℤ_[2])‖ := norm_mul_le _ _
    have h2 : ‖(2 : ℤ_[2]) ^ m‖ ≤ ‖(2 : ℤ_[2])‖ ^ m := norm_pow_le (2 : ℤ_[2]) m
    rw [norm_two_padic] at h2
    have h3 : ‖(d : ℤ_[2])‖ ≤ 1 := PadicInt.norm_le_one _
    calc
      ‖((2 : ℤ_[2]) ^ m) * (d : ℤ_[2])‖
        ≤ ‖(2 : ℤ_[2]) ^ m‖ * ‖(d : ℤ_[2])‖ := h1
      _ ≤ (1 / 2 : ℝ) ^ m * 1 := mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) ^ m := mul_one _
  exact tendsto_nhds_unique htend_tsum htend_target

private lemma prime_dvd_choose {p i : ℕ} (hp : p.Prime) (hi1 : 1 ≤ i) (hip : i < p) :
    p ∣ Nat.choose p i := by
  have hle : i ≤ p := hip.le
  have hfac := Nat.choose_mul_factorial_mul_factorial hle
  have hdvd_prod : p ∣ (Nat.choose p i * Nat.factorial i) * Nat.factorial (p - i) := by
    rw [hfac]
    exact Nat.dvd_factorial hp.pos le_rfl
  have hnot1 : ¬ p ∣ Nat.factorial i := mt hp.dvd_factorial.mp (by omega)
  have hnot2 : ¬ p ∣ Nat.factorial (p - i) := mt hp.dvd_factorial.mp (by omega)
  rcases hp.dvd_mul.mp hdvd_prod with h12 | h3
  · rcases hp.dvd_mul.mp h12 with h1 | h2
    · exact h1
    · exact absurd h2 hnot1
  · exact absurd h3 hnot2

private lemma X_sub_one_pow_mem_ideal {p M : ℕ} (hp : p.Prime) :
    (Polynomial.X - 1 : Polynomial ℤ) ^ (M * (p - 1)) ∈
      Ideal.span ({((p : Polynomial ℤ) ^ M), Polynomial.cyclotomic p ℤ} : Set (Polynomial ℤ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hcyc : Polynomial.cyclotomic p ℤ = ∑ i ∈ Finset.range p, Polynomial.X ^ i :=
    Polynomial.cyclotomic_prime ℤ p
  have hgeom : (Polynomial.cyclotomic p ℤ).comp (Polynomial.X + 1) * Polynomial.X =
      (Polynomial.X + 1 : Polynomial ℤ) ^ p - 1 := by
    rw [hcyc]
    have hmap : (∑ i ∈ Finset.range p, (Polynomial.X : Polynomial ℤ) ^ i).comp (Polynomial.X + 1) =
        ∑ i ∈ Finset.range p, (Polynomial.X + 1 : Polynomial ℤ) ^ i := by
      simp
    rw [hmap]
    have hg := geom_sum_mul (Polynomial.X + 1 : Polynomial ℤ) p
    have hsub : (Polynomial.X + 1 : Polynomial ℤ) - 1 = Polynomial.X := by ring
    rw [hsub] at hg
    exact hg
  have hbinom : (Polynomial.X + 1 : Polynomial ℤ) ^ p - 1 =
      (Polynomial.X ^ (p - 1) +
        ∑ i ∈ Finset.Ico 1 p, (Nat.choose p i : Polynomial ℤ) * Polynomial.X ^ (i - 1)) * Polynomial.X := by
    rw [add_pow]
    have hsplit0 : Finset.range (p + 1) = insert 0 (Finset.Ico 1 (p + 1)) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hsplitp : Finset.Ico 1 (p + 1) = insert p (Finset.Ico 1 p) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hsplit0, Finset.sum_insert (by simp), hsplitp, Finset.sum_insert (by simp)]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, tsub_self, Nat.choose_self]
    have hxp : (Polynomial.X : Polynomial ℤ) ^ p = Polynomial.X ^ (p - 1) * Polynomial.X := by
      rw [← pow_succ, Nat.sub_add_cancel hp1]
    have hmid : (∑ x ∈ Finset.Ico 1 p,
          (Polynomial.X : Polynomial ℤ) ^ x * (Nat.choose p x : Polynomial ℤ)) =
        (∑ i ∈ Finset.Ico 1 p, (Nat.choose p i : Polynomial ℤ) * Polynomial.X ^ (i - 1)) * Polynomial.X := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_Ico] at hi
      have hi_pow : (Polynomial.X : Polynomial ℤ) ^ i = Polynomial.X ^ (i - 1) * Polynomial.X := by
        rw [← pow_succ, Nat.sub_add_cancel hi.1]
      rw [hi_pow]
      ring
    rw [hxp, hmid]
    ring
  have hshift_eq : (Polynomial.cyclotomic p ℤ).comp (Polynomial.X + 1) =
      Polynomial.X ^ (p - 1) +
        ∑ i ∈ Finset.Ico 1 p, (Nat.choose p i : Polynomial ℤ) * Polynomial.X ^ (i - 1) := by
    apply mul_right_cancel₀ Polynomial.X_ne_zero
    rw [hgeom, hbinom]
  have hdvd_sum : (p : Polynomial ℤ) ∣
      ∑ i ∈ Finset.Ico 1 p, (Nat.choose p i : Polynomial ℤ) * Polynomial.X ^ (i - 1) := by
    refine Finset.dvd_sum fun i hi => ?_
    simp only [Finset.mem_Ico] at hi
    rcases prime_dvd_choose hp hi.1 hi.2 with ⟨d, hd⟩
    refine ⟨(d : Polynomial ℤ) * Polynomial.X ^ (i - 1), ?_⟩
    have hcast : (Nat.choose p i : Polynomial ℤ) = (p : Polynomial ℤ) * (d : Polynomial ℤ) := by
      exact_mod_cast hd
    rw [hcast, mul_assoc]
  rcases hdvd_sum with ⟨R0, hR0⟩
  have hcomp_cancel : ((Polynomial.cyclotomic p ℤ).comp (Polynomial.X + 1)).comp (Polynomial.X - 1) =
      Polynomial.cyclotomic p ℤ := by
    rw [Polynomial.comp_assoc]
    have hx : (Polynomial.X + 1 : Polynomial ℤ).comp (Polynomial.X - 1) = Polynomial.X := by
      simp [Polynomial.add_comp, Polynomial.X_comp]
    rw [hx, Polynomial.comp_X]
  have hdecomp : (Polynomial.X - 1 : Polynomial ℤ) ^ (p - 1) =
      Polynomial.cyclotomic p ℤ - (p : Polynomial ℤ) * R0.comp (Polynomial.X - 1) := by
    have hc := congrArg (fun f : Polynomial ℤ => f.comp (Polynomial.X - 1)) hshift_eq
    rw [hcomp_cancel, hR0] at hc
    simp only [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.mul_comp] at hc
    have hp_comp : (p : Polynomial ℤ).comp (Polynomial.X - 1) = (p : Polynomial ℤ) := by
      change (Polynomial.C (p : ℤ)).comp (Polynomial.X - 1) = Polynomial.C (p : ℤ)
      exact Polynomial.C_comp
    rw [hp_comp] at hc
    linear_combination -hc
  set I := Ideal.span ({((p : Polynomial ℤ) ^ M), Polynomial.cyclotomic p ℤ} : Set (Polynomial ℤ))
  have hpm_mem : ((p : Polynomial ℤ) ^ M) ∈ I :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hcyc_mem : Polynomial.cyclotomic p ℤ ∈ I :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  set R := R0.comp (Polynomial.X - 1)
  have hpowM : (Polynomial.X - 1 : Polynomial ℤ) ^ (M * (p - 1)) =
      (Polynomial.cyclotomic p ℤ + (-(p : Polynomial ℤ) * R)) ^ M := by
    rw [mul_comm M (p - 1), pow_mul, hdecomp]
    ring
  rw [hpowM, add_pow]
  refine Ideal.sum_mem I fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · simp only [pow_zero, one_mul, tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [mul_pow]
    have hneg_pow : (-(p : Polynomial ℤ)) ^ M = (-1 : Polynomial ℤ) ^ M * (p : Polynomial ℤ) ^ M := by
      have h1 : -(p : Polynomial ℤ) = (-1 : Polynomial ℤ) * (p : Polynomial ℤ) := by ring
      rw [h1, mul_pow]
    rw [hneg_pow, mul_comm ((-1 : Polynomial ℤ) ^ M), mul_assoc]
    exact Ideal.mul_mem_right _ I hpm_mem
  · have hcyc_pow : (Polynomial.cyclotomic p ℤ) ^ i ∈ I := Ideal.pow_mem_of_mem I hcyc_mem i hi_pos
    rw [mul_assoc]
    exact Ideal.mul_mem_right _ I hcyc_pow

private lemma trunc_sub_dvd (q : Polynomial ℤ) (N : ℕ) :
    Polynomial.X ^ N ∣ (q - ∑ k ∈ Finset.range N, Polynomial.C (q.coeff k) * Polynomial.X ^ k) := by
  set D := max N (q.natDegree + 1)
  have hq : q = ∑ k ∈ Finset.range D, Polynomial.C (q.coeff k) * Polynomial.X ^ k := by
    ext m
    rw [coeff_finset_sum]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hm : m < D
    · rw [Finset.sum_ite_eq (Finset.range D) m (fun k => q.coeff k)]
      simp [Finset.mem_range.mpr hm]
    · have hzero : ∑ x ∈ Finset.range D, (if m = x then q.coeff x else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        simp only [Finset.mem_range] at hx
        have hmx : m ≠ x := by omega
        simp [hmx]
      rw [hzero]
      have hgt : q.natDegree < m := by
        have hle : q.natDegree + 1 ≤ D := le_max_right _ _
        omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt
  have hsplit : Finset.range D = Finset.range N ∪ Finset.Ico N D := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    have hND : N ≤ D := le_max_left _ _
    omega
  have hdisj : Disjoint (Finset.range N) (Finset.Ico N D) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
    omega
  have hsub_eq : q - ∑ k ∈ Finset.range N, Polynomial.C (q.coeff k) * Polynomial.X ^ k =
      ∑ k ∈ Finset.Ico N D, Polynomial.C (q.coeff k) * Polynomial.X ^ k := by
    calc
      q - ∑ k ∈ Finset.range N, Polynomial.C (q.coeff k) * Polynomial.X ^ k
        = (∑ k ∈ Finset.range D, Polynomial.C (q.coeff k) * Polynomial.X ^ k) -
            ∑ k ∈ Finset.range N, Polynomial.C (q.coeff k) * Polynomial.X ^ k := by rw [← hq]
      _ = ∑ k ∈ Finset.Ico N D, Polynomial.C (q.coeff k) * Polynomial.X ^ k := by
            rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hsub_eq]
  refine Finset.dvd_sum fun k hk => ?_
  simp only [Finset.mem_Ico] at hk
  refine ⟨Polynomial.C (q.coeff k) * Polynomial.X ^ (k - N), ?_⟩
  calc
    Polynomial.C (q.coeff k) * Polynomial.X ^ k
      = Polynomial.C (q.coeff k) * (Polynomial.X ^ N * Polynomial.X ^ (k - N)) := by
        rw [← pow_add, Nat.add_sub_cancel' hk.1]
    _ = Polynomial.X ^ N * (Polynomial.C (q.coeff k) * Polynomial.X ^ (k - N)) := by ring

private lemma part2 {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M) (c : ℕ → Polynomial ℤ) :
    (∑ k ∈ Finset.range (M * (p - 1)), Polynomial.C (gamma c k) * (Polynomial.X - 1) ^ k) -
      (∑ n ∈ Finset.range p, P c n) ∈
      Ideal.span ({((p : Polynomial ℤ) ^ M), Polynomial.cyclotomic p ℤ} : Set (Polynomial ℤ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set N := M * (p - 1)
  set I := Ideal.span ({((p : Polynomial ℤ) ^ M), Polynomial.cyclotomic p ℤ} : Set (Polynomial ℤ))
  have hcyc_mem : Polynomial.cyclotomic p ℤ ∈ I :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hXN_mem : (Polynomial.X - 1 : Polynomial ℤ) ^ N ∈ I := X_sub_one_pow_mem_ideal hp
  have hswap : ∑ k ∈ Finset.range N, Polynomial.C (gamma c k) * (Polynomial.X - 1) ^ k =
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N, Polynomial.C ((Q c n).coeff k) * (Polynomial.X - 1) ^ k := by
    calc
      ∑ k ∈ Finset.range N, Polynomial.C (gamma c k) * (Polynomial.X - 1) ^ k
        = ∑ k ∈ Finset.range N, (∑ n ∈ Finset.range N, Polynomial.C ((Q c n).coeff k)) * (Polynomial.X - 1) ^ k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [gamma_eq_sum_range c (Finset.mem_range.mp hk), map_sum]
      _ = ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N, Polynomial.C ((Q c n).coeff k) * (Polynomial.X - 1) ^ k := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
      _ = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N, Polynomial.C ((Q c n).coeff k) * (Polynomial.X - 1) ^ k :=
          Finset.sum_comm
  have hterm_mem : ∀ n : ℕ,
      (∑ k ∈ Finset.range N, Polynomial.C ((Q c n).coeff k) * (Polynomial.X - 1) ^ k) - P c n ∈ I := by
    intro n
    rcases trunc_sub_dvd (Q c n) N with ⟨R, hR⟩
    have hcomp := congrArg (fun f : Polynomial ℤ => f.comp (Polynomial.X - 1)) hR
    have hQ_cancel : (Q c n).comp (Polynomial.X - 1) = P c n := by
      unfold Q
      rw [Polynomial.comp_assoc]
      have hx : (Polynomial.X + 1 : Polynomial ℤ).comp (Polynomial.X - 1) = Polynomial.X := by
        simp [Polynomial.add_comp, Polynomial.X_comp]
      rw [hx, Polynomial.comp_X]
    have hsum_comp : (∑ k ∈ Finset.range N, Polynomial.C ((Q c n).coeff k) * Polynomial.X ^ k).comp
        (Polynomial.X - 1) =
        ∑ k ∈ Finset.range N, Polynomial.C ((Q c n).coeff k) * (Polynomial.X - 1) ^ k := by
      simp
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at hcomp
    rw [hQ_cancel, hsum_comp] at hcomp
    have hneg : (∑ k ∈ Finset.range N, Polynomial.C ((Q c n).coeff k) * (Polynomial.X - 1) ^ k) - P c n =
        (Polynomial.X - 1) ^ N * (-R.comp (Polynomial.X - 1)) := by
      linear_combination -hcomp
    rw [hneg]
    exact Ideal.mul_mem_right _ I hXN_mem
  have hP_mem_ge : ∀ n : ℕ, p ≤ n → P c n ∈ I := by
    intro n hpn
    have hmem_Icc : p ∈ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      exact ⟨hp.one_lt.le, hpn⟩
    have hdvd_prod : (1 - Polynomial.X ^ p : Polynomial ℤ) ∣
        ∏ j ∈ Finset.Icc 1 n, (1 - Polynomial.X ^ j : Polynomial ℤ) :=
      Finset.dvd_prod_of_mem (fun j : ℕ => (1 - Polynomial.X ^ j : Polynomial ℤ)) hmem_Icc
    have hcyc_dvd : Polynomial.cyclotomic p ℤ ∣ (1 - Polynomial.X ^ p : Polynomial ℤ) := by
      refine ⟨1 - Polynomial.X, ?_⟩
      rw [Polynomial.cyclotomic_prime ℤ p]
      have hg := geom_sum_mul (Polynomial.X : Polynomial ℤ) p
      calc
        (1 - Polynomial.X ^ p : Polynomial ℤ)
          = -((Polynomial.X : Polynomial ℤ) ^ p - 1) := by ring
        _ = -((∑ i ∈ Finset.range p, (Polynomial.X : Polynomial ℤ) ^ i) * (Polynomial.X - 1)) := by rw [← hg]
        _ = (∑ i ∈ Finset.range p, (Polynomial.X : Polynomial ℤ) ^ i) * (1 - Polynomial.X) := by ring
    have hcyc_dvd_P : Polynomial.cyclotomic p ℤ ∣ P c n :=
      dvd_mul_of_dvd_right (dvd_trans hcyc_dvd hdvd_prod) (c n)
    rcases hcyc_dvd_P with ⟨q, hq⟩
    rw [hq]
    exact Ideal.mul_mem_right _ I hcyc_mem
  rw [hswap]
  have h1 : (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N, Polynomial.C ((Q c n).coeff k) * (Polynomial.X - 1) ^ k) -
      (∑ n ∈ Finset.range N, P c n) ∈ I := by
    rw [← Finset.sum_sub_distrib]
    exact Ideal.sum_mem I fun n _ => hterm_mem n
  by_cases hpN : p ≤ N
  · have hsplit : Finset.range N = Finset.range p ∪ Finset.Ico p N := by
      ext n
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range p) (Finset.Ico p N) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_range, Finset.mem_Ico] at hn1 hn2
      omega
    have h2 : ∑ n ∈ Finset.Ico p N, P c n ∈ I :=
      Ideal.sum_mem I fun n hn => hP_mem_ge n (Finset.mem_Ico.mp hn).1
    have hPN : ∑ n ∈ Finset.range N, P c n =
        (∑ n ∈ Finset.range p, P c n) + ∑ n ∈ Finset.Ico p N, P c n := by
      rw [hsplit, Finset.sum_union hdisj]
    have hdiff_eq :
        (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N, Polynomial.C ((Q c n).coeff k) * (Polynomial.X - 1) ^ k) -
          (∑ n ∈ Finset.range p, P c n) =
        ((∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N, Polynomial.C ((Q c n).coeff k) * (Polynomial.X - 1) ^ k) -
          (∑ n ∈ Finset.range N, P c n)) + ∑ n ∈ Finset.Ico p N, P c n := by
      rw [hPN]
      ring
    rw [hdiff_eq]
    exact I.add_mem h1 h2
  · have hNp : N ≤ p := by omega
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hN_ge : p - 1 ≤ N := by
      dsimp only [N]
      calc
        p - 1 = 1 * (p - 1) := (one_mul _).symm
        _ ≤ M * (p - 1) := Nat.mul_le_mul_right (p - 1) hM
    have hN_eq : N = p - 1 := by omega
    have hrange_p : Finset.range p = insert (p - 1) (Finset.range N) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_insert]
      omega
    have hnot_mem : p - 1 ∉ Finset.range N := by
      simp [hN_eq]
    have hP_last_diff : P c (p - 1) -
        ∑ k ∈ Finset.range N, Polynomial.C ((Q c (p - 1)).coeff k) * (Polynomial.X - 1) ^ k ∈ I := by
      have hneg := I.neg_mem (hterm_mem (p - 1))
      have heq : -((∑ k ∈ Finset.range N, Polynomial.C ((Q c (p - 1)).coeff k) * (Polynomial.X - 1) ^ k) -
          P c (p - 1)) =
          P c (p - 1) - ∑ k ∈ Finset.range N, Polynomial.C ((Q c (p - 1)).coeff k) * (Polynomial.X - 1) ^ k := by
        ring
      rwa [heq] at hneg
    have hsum_zero : ∑ k ∈ Finset.range N, Polynomial.C ((Q c (p - 1)).coeff k) * (Polynomial.X - 1) ^ k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_range] at hk
      rw [coeff_Q_eq_zero_of_lt c (by omega : k < p - 1), map_zero, zero_mul]
    rw [hsum_zero, sub_zero] at hP_last_diff
    have hdiff_eq :
        (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N, Polynomial.C ((Q c n).coeff k) * (Polynomial.X - 1) ^ k) -
          (∑ n ∈ Finset.range p, P c n) =
        ((∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N, Polynomial.C ((Q c n).coeff k) * (Polynomial.X - 1) ^ k) -
          (∑ n ∈ Finset.range N, P c n)) - P c (p - 1) := by
      rw [hrange_p, Finset.sum_insert hnot_mem]
      ring
    rw [hdiff_eq]
    exact I.sub_mem h1 hP_last_diff

end Conjectures.Goldbach.GasHabiroOhtsukiGluing_aux

theorem Conjectures.Goldbach.GasHabiroOhtsukiGluing :
    (∀ c : ℕ → Polynomial ℤ, let γ (k : ℕ) : ℤ := (∑ n ∈ Finset.range (k + 1), (c n * ∏ j ∈ Finset.Icc 1 n, (1 - Polynomial.X ^ j : Polynomial ℤ)).comp (Polynomial.X + 1)).coeff k; (∑' k : ℕ, (γ k : ℤ_[2]) * (-2 : ℤ_[2]) ^ k) = (((c 0).eval (-1) + 2 * (c 1).eval (-1) : ℤ) : ℤ_[2])) ∧ (∀ (p M : ℕ), p.Prime → 1 ≤ M → ∀ c : ℕ → Polynomial ℤ, let γ (k : ℕ) : ℤ := (∑ n ∈ Finset.range (k + 1), (c n * ∏ j ∈ Finset.Icc 1 n, (1 - Polynomial.X ^ j : Polynomial ℤ)).comp (Polynomial.X + 1)).coeff k; (∑ k ∈ Finset.range (M * (p - 1)), Polynomial.C (γ k) * (Polynomial.X - 1) ^ k) - (∑ n ∈ Finset.range p, c n * ∏ j ∈ Finset.Icc 1 n, (1 - Polynomial.X ^ j : Polynomial ℤ)) ∈ Ideal.span ({((p : Polynomial ℤ) ^ M), Polynomial.cyclotomic p ℤ} : Set (Polynomial ℤ))) := by
  exact ⟨fun c => Conjectures.Goldbach.GasHabiroOhtsukiGluing_aux.part1 c,
    fun _ _ hp hM c => Conjectures.Goldbach.GasHabiroOhtsukiGluing_aux.part2 hp hM c⟩
