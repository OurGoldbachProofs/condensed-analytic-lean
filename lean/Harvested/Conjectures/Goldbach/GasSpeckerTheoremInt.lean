import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.Int

namespace SpeckerProof

-- Each coordinate uses a finite recursion because the rows vanish on longer prefixes.
private def expandTail (a : ℕ → ℕ → ℤ) (m : ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | t + 1, n, k => a n k + m n * expandTail a m t (n + 1) k

theorem tailSolutions (a : ℕ → ℕ → ℤ) (m : ℕ → ℤ)
    (hz : ∀ n k : ℕ, k < n → a n k = 0) :
    ∃ y : ℕ → (ℕ → ℤ), ∀ n, y n = a n + m n • y (n + 1) := by
  refine ⟨fun n k => expandTail a m (k + 1 - n) n k, ?_⟩
  intro n
  funext k
  change expandTail a m (k + 1 - n) n k =
    a n k + m n • expandTail a m (k + 1 - (n + 1)) (n + 1) k
  rw [Int.zsmul_eq_mul]
  by_cases hk : k < n
  · have h₁ : k + 1 - n = 0 := by omega
    have h₂ : k + 1 - (n + 1) = 0 := by omega
    simp [h₁, h₂, hz n k hk, expandTail]
  · have h : k + 1 - n = (k + 1 - (n + 1)) + 1 := by omega
    conv_lhs => rw [h]
    rfl

-- A nonzero value on every tail would give an impossible descent of integer magnitudes.
theorem noDescent (b v : ℕ → ℤ) (hb : ∀ n, 0 < b n)
    (h : ∀ n, v n = b n + (2 * b n + 2) * v (n + 1)) : False := by
  have step (n : ℕ) : (v (n + 1)).natAbs < (v n).natAbs := by
    have hb' := hb n
    have hn := h n
    have hc : 0 ≤ 2 * b n + 1 := by omega
    by_cases hs : 0 ≤ v (n + 1)
    · apply Int.natAbs_lt_natAbs_of_nonneg_of_lt hs
      nlinarith [mul_nonneg hc hs]
    · have hs' : 0 ≤ -v (n + 1) - 1 := by omega
      have hlt : v n < v (n + 1) := by nlinarith [mul_nonneg hc hs']
      exact Int.strictAntiOn_natAbs (show v n ≤ 0 by omega)
        (show v (n + 1) ≤ 0 by omega) hlt
  have bound (n : ℕ) : n + (v n).natAbs ≤ (v 0).natAbs := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := step n
      omega
  have hlast := bound ((v 0).natAbs + 1)
  omega

theorem tailVanishes
    (recRows : ∀ (a : ℕ → ℕ → ℤ) (m : ℕ → ℤ),
      (∀ n k : ℕ, k < n → a n k = 0) →
      ∃ y : ℕ → (ℕ → ℤ), ∀ n, y n = a n + m n • y (n+1))
    (desc : ∀ (b v : ℕ → ℤ), (∀ n, 0 < b n) →
      (∀ n, v n = b n + (2 * b n + 2) * v (n+1)) → False)
    (f : (ℕ → ℤ) →+ ℤ) :
    ∃ N : ℕ, ∀ x : ℕ → ℤ, (∀ k : ℕ, k < N → x k = 0) → f x = 0 := by
  classical
  by_contra hh
  push Not at hh
  have pos (n : ℕ) : ∃ x : ℕ → ℤ, (∀ k : ℕ, k < n → x k = 0) ∧ 0 < f x := by
    obtain ⟨u, hu, hne⟩ := hh n
    by_cases hp : 0 < f u
    · exact ⟨u, hu, hp⟩
    · refine ⟨-u, ?_, ?_⟩
      · intro k hk
        simp [hu k hk]
      · rw [map_neg]
        omega
  choose a hz hb using pos
  obtain ⟨y, hy⟩ := recRows a (fun n => 2 * f (a n) + 2) hz
  apply desc (fun n => f (a n)) (fun n => f (y n)) hb
  intro n
  calc
    f (y n) = f (a n + (2 * f (a n) + 2) • y (n+1)) := congrArg f (hy n)
    _ = f (a n) + (2 * f (a n) + 2) * f (y (n+1)) := by
      rw [map_add, f.map_zsmul]
      rfl

theorem finiteFormula (f : (ℕ → ℤ) →+ ℤ) (N : ℕ)
    (h : ∀ x : ℕ → ℤ, (∀ k : ℕ, k < N → x k = 0) → f x = 0) :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → f (Pi.single n 1) = 0) ∧
    ∀ a : ℕ → ℤ, f a = ∑' n : ℕ, f (Pi.single n 1) * a n := by
  classical
  let e (n : ℕ) : ℕ → ℤ := Pi.single n 1
  have hzero (n : ℕ) (hn : N ≤ n) : f (e n) = 0 :=
    h _ (fun k hk => Pi.single_eq_of_ne (ne_of_lt (lt_of_lt_of_le hk hn)) _)
  refine ⟨⟨N, hzero⟩, ?_⟩
  intro a
  let v : ℕ → ℤ := ∑ n ∈ Finset.range N, a n • e n
  have hv (k : ℕ) (hk : k < N) : v k = a k := by
    simp only [v, Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single k]
    · simp [e]
    · intro j _ hj
      simp [e, Pi.single_eq_of_ne (Ne.symm hj)]
    · intro hk'
      exact (hk' (Finset.mem_range.mpr hk)).elim
  have heq := h (a - v) (fun k hk => by simp [hv k hk])
  rw [map_sub, sub_eq_zero] at heq
  calc
    f a = f v := heq
    _ = ∑ n ∈ Finset.range N, f (e n) * a n := by
      change f (∑ n ∈ Finset.range N, a n • e n) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [map_zsmul, zsmul_eq_mul, mul_comm]; simp
    _ = ∑' n : ℕ, f (e n) * a n := by
      apply (tsum_eq_sum ?_).symm
      intro n hn
      rw [hzero n (Nat.le_of_not_gt (fun hlt => hn (Finset.mem_range.mpr hlt))), zero_mul]

end SpeckerProof

theorem Conjectures.Goldbach.GasSpeckerTheoremInt : (∀ f : (ℕ → ℤ) →+ ℤ, (∃ N : ℕ, ∀ n : ℕ, N ≤ n → f (Pi.single n 1) = 0) ∧ ∀ a : ℕ → ℤ, f a = ∑' n : ℕ, f (Pi.single n 1) * a n) := by
  intro f
  obtain ⟨N, hN⟩ := SpeckerProof.tailVanishes SpeckerProof.tailSolutions SpeckerProof.noDescent f
  exact SpeckerProof.finiteFormula f N hN
