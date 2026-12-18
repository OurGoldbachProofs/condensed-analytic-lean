import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

private theorem power_add_lower (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    x ^ (k + 1) + ((k : ℝ) + 1) * y * x ^ k ≤ (x + y) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      x ^ (k + 1 + 1) + ((↑(k + 1) : ℝ) + 1) * y * x ^ (k + 1)
          ≤ (x ^ (k + 1) + ((k : ℝ) + 1) * y * x ^ k) * (x + y) := by
            have hnonneg : 0 ≤ ((k : ℝ) + 1) * (y ^ 2) * x ^ k := by positivity
            have heq :
                (x ^ (k + 1) + ((k : ℝ) + 1) * y * x ^ k) * (x + y) =
                  (x ^ (k + 1 + 1) + ((↑(k + 1) : ℝ) + 1) * y * x ^ (k + 1)) +
                    ((k : ℝ) + 1) * (y ^ 2) * x ^ k := by
              push_cast
              simp only [pow_succ]
              ring
            rw [heq]
            exact le_add_of_nonneg_right hnonneg
      _ ≤ (x + y) ^ (k + 1) * (x + y) :=
        mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
      _ = (x + y) ^ (k + 1 + 1) := (pow_succ _ _).symm

private theorem elem_insert (a : ℕ → ℝ) {x : ℕ} {s : Finset ℕ} (hx : x ∉ s) (k : ℕ) :
    (∑ t ∈ (insert x s).powersetCard (k+1), ∏ i ∈ t, a i) =
      (∑ t ∈ s.powersetCard (k+1), ∏ i ∈ t, a i) +
        a x * (∑ t ∈ s.powersetCard k, ∏ i ∈ t, a i) := by
  have hnot {j : ℕ} {t : Finset ℕ} (ht : t ∈ s.powersetCard j) : x ∉ t :=
    fun h => hx ((Finset.mem_powersetCard.mp ht).1 h)
  have hdisj : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert x)) := by
    rw [Finset.disjoint_left]
    intro t ht him
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp him
    exact hnot ht (Finset.mem_insert_self x u)
  have hinj : ∀ u ∈ s.powersetCard k, ∀ v ∈ s.powersetCard k,
      insert x u = insert x v → u = v := by
    intro u hu v hv he
    simpa only [Finset.erase_insert (hnot hu), Finset.erase_insert (hnot hv)]
      using congrArg (fun t : Finset ℕ => t.erase x) he
  rw [Finset.powersetCard_succ_insert hx k, Finset.sum_union hdisj,
    Finset.sum_image hinj, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  exact Finset.prod_insert (hnot ht)

private theorem elem_factorial_bound (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (s : Finset ℕ) :
    ∀ k : ℕ, (∑ t ∈ s.powersetCard k, ∏ i ∈ t, a i) * (k.factorial : ℝ) ≤
      (∑ i ∈ s, a i)^k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    cases k with
    | zero => simp [Finset.powersetCard_zero]
    | succ k =>
      have hz : (∅ : Finset ℕ).powersetCard (k+1) = ∅ :=
        Finset.card_eq_zero.mp (by simp)
      simp [hz]
  | @insert x s hx ih =>
    intro k
    cases k with
    | zero => simp [Finset.powersetCard_zero]
    | succ k =>
      let S := ∑ i ∈ s, a i
      have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => ha i)
      rw [elem_insert a hx, Finset.sum_insert hx]
      calc
        ((∑ t ∈ s.powersetCard (k+1), ∏ i ∈ t, a i) +
            a x * (∑ t ∈ s.powersetCard k, ∏ i ∈ t, a i)) * ((k+1).factorial : ℝ) =
            (∑ t ∈ s.powersetCard (k+1), ∏ i ∈ t, a i) * ((k+1).factorial : ℝ) +
              ((k : ℝ) + 1) * a x *
                ((∑ t ∈ s.powersetCard k, ∏ i ∈ t, a i) * (k.factorial : ℝ)) := by
                rw [add_mul]
                congr 1
                rw [Nat.factorial_succ, Nat.cast_mul]
                push_cast
                ring
        _ ≤ S^(k+1) + ((k : ℝ) + 1) * a x * S^k := by
          exact add_le_add (ih (k+1))
            (mul_le_mul_of_nonneg_left (ih k) (mul_nonneg (by positivity) (ha x)))
        _ ≤ (S + a x)^(k+1) := power_add_lower S (a x) hS (ha x) k
        _ = (a x + S)^(k+1) := by rw [add_comm S (a x)]

theorem Conjectures.Goldbach.GasFredholmDetEntireBound : (∀ (a : ℕ → ℝ), (∀ n : ℕ, 0 ≤ a n) → Summable a → ∀ (k : ℕ) (s : Finset ℕ), (∑ t ∈ s.powersetCard k, ∏ i ∈ t, a i) ≤ (∑' n : ℕ, a n) ^ k / (Nat.factorial k : ℝ)) := by
  intro a ha hs k s
  have hk : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  apply (le_div_iff₀ hk).mpr
  have hS : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg (fun i _ => ha i)
  exact (elem_factorial_bound a ha s k).trans
    (pow_le_pow_left₀ hS (hs.sum_le_tsum s (fun i _ => ha i)) k)
