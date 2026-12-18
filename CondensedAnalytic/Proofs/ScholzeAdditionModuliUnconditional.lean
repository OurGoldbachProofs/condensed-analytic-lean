import Conjectures.Goldbach.GasScholzeAddForbidsPrimePerm
import Conjectures.Goldbach.GasScholzeAddSignFlipExotic
import Conjectures.Goldbach.GasScholzeAddPositivityRigid
import CondensedAnalytic.Wave3Assembly

/-!
# Unconditional Classification of Norm-Compatible Additions on `(ℤ, ·, |·|_∞)`

`Wave3Assembly.scholze_addition_moduli_master_from_wave3c` states Scholze's 2026 classification
(`MO#508426`) under three input hypotheses:

* `ScholzeAddForbidsPrimePermInput`  (10a) — `Conjectures.Goldbach.GasScholzeAddForbidsPrimePerm`
* `ScholzeAddSignFlipExoticInput`    (10b) — `Conjectures.Goldbach.GasScholzeAddSignFlipExotic`
* `ScholzeAddPositivityRigidInput`   (10c) — `Conjectures.Goldbach.GasScholzeAddPositivityRigid`

All three are already proved in the spine. This file records the **secondary consequence**: the
classification holds with those three hypotheses discharged.
-/

namespace CondensedAnalytic

open scoped Pointwise

/-- **Unconditional classification of norm-compatible additions on `(ℤ, ·, |·|_∞)`.**

1. A multiplicative automorphism `φ` of `ℤ` is norm-compatible (`|φ.symm (φ a + φ b)| ≤ |a| + |b|`)
   if and only if it preserves the absolute value.
2. There exists a norm-compatible `φ` that is **not** the identity (the exotic sign flip).
3. Any norm-compatible, positivity-preserving `φ` is the identity.

All three previously-hypothetical inputs are discharged by the corresponding
`Conjectures.Goldbach.GasScholzeAdd*` theorems. -/
theorem scholze_addition_moduli_unconditional :
    (∀ φ : ℤ ≃* ℤ, (∀ a b : ℤ, |φ.symm (φ a + φ b)| ≤ |a| + |b|) ↔ (∀ n : ℤ, |φ n| = |n|)) ∧
    (∃ φ : ℤ ≃* ℤ, φ ≠ MulEquiv.refl ℤ ∧ ∀ a b : ℤ, |φ.symm (φ a + φ b)| ≤ |a| + |b|) ∧
    (∀ φ : ℤ ≃* ℤ,
      (∀ a b : ℤ, |φ.symm (φ a + φ b)| ≤ |a| + |b|) →
      (∀ a b : ℤ, 0 < a → 0 < b → 0 < φ.symm (φ a + φ b)) →
      φ = MulEquiv.refl ℤ) :=
  scholze_addition_moduli_master_from_wave3c
    Conjectures.Goldbach.GasScholzeAddForbidsPrimePerm
    Conjectures.Goldbach.GasScholzeAddSignFlipExotic
    Conjectures.Goldbach.GasScholzeAddPositivityRigid

end CondensedAnalytic
