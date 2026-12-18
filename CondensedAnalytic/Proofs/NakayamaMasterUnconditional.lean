import CondensedAnalytic.Proofs.NakayamaSurjLift
import CondensedAnalytic.Proofs.SchanuelFlatKerZero

/-!
# Unconditional Nakayama–Flat Descent

`Wave3Assembly.fredholm_nakayama_descent_from_wave3b` states Scholze's *RealLocalLanglands*
Prop. VI.1.7 under two input hypotheses: `NakayamaSurjLiftInput` (5a) and
`SchanuelFlatKerZeroInput` (5b).

Both are now proved theorems:

* `CondensedAnalytic.Proofs.nakayama_surj_lift`           (`Proofs/NakayamaSurjLift.lean`)
* `CondensedAnalytic.Proofs.schanuel_flat_ker_zero`       (`Proofs/SchanuelFlatKerZero.lean`)

This file records the **secondary consequence**: the descent theorem holds with those two
hypotheses discharged.
-/

namespace CondensedAnalytic.Proofs

/-- **Unconditional Nakayama–flat descent.**

Let `A → B` be a surjective ring homomorphism whose kernel lies in the Jacobson radical of `A`,
let `M` be a flat, finitely presented `A`-module, and suppose `Fin r → B` is `B`-linearly
isomorphic to `B ⊗[A] M`. Then `Fin r → A` is `A`-linearly isomorphic to `M`.

Both previously-hypothetical inputs (5a Nakayama surjection-lift and 5b Schanuel flat-kernel-zero)
are discharged, so no assumption remains beyond those of the descent statement itself. -/
theorem fredholm_nakayama_descent_unconditional
    (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    (hsurj : Function.Surjective (algebraMap A B))
    (hjac : RingHom.ker (algebraMap A B) ≤ Ideal.jacobson (⊥ : Ideal A))
    (M : Type) [AddCommGroup M] [Module A M] [Module.FinitePresentation A M] [Module.Flat A M]
    (r : ℕ) (he : Nonempty ((Fin r → B) ≃ₗ[B] TensorProduct A B M)) :
    Nonempty ((Fin r → A) ≃ₗ[A] M) :=
  fredholm_nakayama_descent_from_wave3b
    nakayama_surj_lift
    schanuel_flat_ker_zero
    A B hsurj hjac M r he

end CondensedAnalytic.Proofs
