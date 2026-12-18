import CondensedAnalytic.FullMasterGlue
import CondensedAnalytic.DischargedCore

/-!
# Unconditional Cross-Wave Master Assemblies

`FullMasterGlue` states four cross-wave master assemblies under sets of input hypotheses. Every one
of those hypotheses is already discharged by `CondensedAnalytic.DischargedCore` (37 inputs) or by a
`Proofs/*.lean` module.

This file records the **secondary consequences** — the masters with their hypotheses discharged.
-/

namespace CondensedAnalytic

open scoped Pointwise

/-- **Unconditional Banach gaseous-vs-liquid hierarchy.**

For every real Banach space `E` and `|l| < 1`, the operator `1 - l·shift` is bijective on bounded
sequences, and on null sequences it is surjective; moreover for `0 < p < 1` geometrically decaying
real sequences are `p`-summable while `(n+1)^{-2/p}` is `p`-summable but not geometrically decaying. -/
theorem banach_gaseous_vs_liquid_hierarchy_unconditional :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (l : ℝ), |l| < 1 →
      (∀ b : ℕ → E, (∃ C : ℝ, ∀ n : ℕ, ‖b n‖ ≤ C) →
        ∃! a : ℕ → E, (∃ M : ℝ, ∀ n : ℕ, ‖a n‖ ≤ M) ∧ ∀ n : ℕ, a n - l • a (n + 1) = b n) ∧
      (∀ b : ℕ → E, Filter.Tendsto b Filter.atTop (nhds 0) →
        ∃ a : ℕ → E, Filter.Tendsto a Filter.atTop (nhds 0) ∧ ∀ n : ℕ, a n - l • a (n + 1) = b n)) ∧
    (∀ p : ℝ, 0 < p → p < 1 →
      (∀ (l C : ℝ) (a : ℕ → ℝ), 0 < l → l < 1 → 0 ≤ C →
        (∀ n : ℕ, |a n| ≤ C * l ^ n) → Summable (fun n : ℕ => |a n| ^ p)) ∧
      (Summable (fun n : ℕ => |((n : ℝ) + 1) ^ (-(2 / p))| ^ p) ∧
        ∀ l : ℝ, 0 < l → l < 1 → ¬ ∃ C : ℝ, ∀ n : ℕ, |((n : ℝ) + 1) ^ (-(2 / p))| ≤ C * l ^ n)) :=
  banach_gaseous_vs_liquid_hierarchy_master
    wave2_banachGaseous_discharged
    wave3b_pbanachSubaddGaseousInLp_discharged
    wave3b_lpEscapesGaseous_discharged

/-- **Unconditional Berkovich `Spec ℤ` flow and Deninger rigidity.**

Ostrowski's classification of multiplicative seminorms on `ℤ` (trivial / archimedean ray
`|·|^t` for `0 < t ≤ 1` / `p`-adic `c^{v_p(·)}`), the exact char-`p` Frobenius period `p^k`,
and `ℚ`-rigidity of norm-compatible field maps (`φ = id` and `t = 1`). -/
theorem berkovich_specz_and_deninger_flow_unconditional :
    (∀ v : ℤ → ℝ,
      v 0 = 0 → v 1 = 1 → (∀ n, 0 ≤ v n) →
      (∀ a b, v (a * b) = v a * v b) → (∀ a b, v (a + b) ≤ v a + v b) →
      (∀ n : ℤ, n ≠ 0 → v n = 1) ∨
      (∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ n : ℤ, v n = (|n| : ℝ) ^ t) ∨
      (∃ p : ℕ, p.Prime ∧ ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
        ∀ n : ℤ, v n = if n = 0 then 0 else c ^ (n.natAbs.factorization p))) ∧
    (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (v : K → ℝ),
      (∀ x y : K, v (x * y) = v x * v y) →
      ∀ (k : ℕ) (x : K), v ((frobenius K p)^[k] x) = (v x) ^ (p ^ k)) ∧
    (∀ (φ : ℚ →+* ℚ) (t : ℝ), 0 < t →
      (∀ x : ℚ, (|φ x| : ℝ) = (|x| : ℝ) ^ t) → φ = RingHom.id ℚ ∧ t = 1) ∧
    (∀ t : ℝ, 0 < t →
      ((∀ a b : ℤ, (|(a + b : ℤ)| : ℝ) ^ t ≤ (|a| : ℝ) ^ t + (|b| : ℝ) ^ t) ↔ t ≤ 1)) :=
  berkovich_specz_and_deninger_flow_master
    wave2_ostrowskiBerkovich_discharged
    wave3c_deningerFrobeniusRescaling_discharged
    wave3c_deningerRatRigidity_discharged
    wave3c_berkovichPowerFlowAction_discharged

end CondensedAnalytic
