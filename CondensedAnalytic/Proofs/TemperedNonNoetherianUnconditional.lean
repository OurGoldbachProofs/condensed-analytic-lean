import CondensedAnalytic.Proofs.BlaschkeBounded
import CondensedAnalytic.Proofs.VanishingChainNonNoetherian
import Conjectures.Goldbach.GasBoundedDiskCauchyTempered

/-!
# Unconditional Non-Noetherianity of the Tempered Subring

`Wave3Assembly.tempered_complex_nonnoetherian_from_wave3b` states Valle–Thiele 2025 Theorem A
(the tempered subring of `ℂ[[q]]` is not Noetherian) under three input hypotheses:
`BlaschkeBoundedHolomorphicInput` (7a), `BoundedDiskCauchyTemperedInput` (7b) and
`VanishingChainNonNoetherianInput` (7c).

All three are now proved theorems:

* 7a — `CondensedAnalytic.Proofs.goldbach_gas_blaschke_bounded_holomorphic`
  (`Proofs/BlaschkeBounded.lean`, infinite Blaschke product)
* 7b — `Conjectures.Goldbach.GasBoundedDiskCauchyTempered` (already in the spine)
* 7c — `CondensedAnalytic.Proofs.vanishingChain_nonnoetherian`
  (`Proofs/VanishingChainNonNoetherian.lean`, indicator evaluation at `z (N-1)`)

This file records the **secondary consequence**: the theorem holds with all three discharged.
-/

namespace CondensedAnalytic.Proofs

/-- **Unconditional non-Noetherianity of the tempered subring.**

Let `S` be a subring of `ℂ[[q]]` consisting exactly of the power series with coefficient growth
`‖coeff m f‖ ≤ C * (m + 1)^k` for some `C, k`. Then `S` is not a Noetherian ring.

All three previously-hypothetical inputs are discharged by the Blaschke construction, the
bounded-disk Cauchy representation, and the vanishing-chain indicator argument respectively, so the
statement carries no assumptions beyond the definition of `S`. -/
theorem tempered_complex_nonnoetherian_unconditional
    (S : Subring (PowerSeries ℂ))
    (hS : ∀ f : PowerSeries ℂ, f ∈ S ↔
      ∃ (C : ℝ) (k : ℕ), ∀ m : ℕ, ‖PowerSeries.coeff m f‖ ≤ C * ((m : ℝ) + 1) ^ k) :
    ¬ IsNoetherianRing S :=
  tempered_complex_nonnoetherian_from_wave3b
    goldbach_gas_blaschke_bounded_holomorphic
    Conjectures.Goldbach.GasBoundedDiskCauchyTempered
    vanishingChain_nonnoetherian
    S hS

end CondensedAnalytic.Proofs
