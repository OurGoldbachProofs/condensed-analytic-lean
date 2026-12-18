import CondensedAnalytic.LightSolid
import CondensedAnalytic.NuclearFredholm
import CondensedAnalytic.FixedRadiusRing
import CondensedAnalytic.HabiroRing
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Wave-2 Typed Discipline Foundation Interfaces (`CondensedAnalytic.Wave2Interfaces`)

Each structure corresponds 1-to-1 with a Wave-2 self-contained pure-Mathlib pillar task spanning:
- Layer 1: Light Solid Abelian Groups (*Analytic Stacks* Lectures 5–6)
- Layer 2: Gaseous Banach Spaces (*Analytic Stacks* Lecture 12)
- Layer 3: Harbater–Scholze Global PID Theorem (*Analytic.pdf* Lecture VII, Thm. 7.1)
- Layer 5: Berkovich `ℳ(ℤ)` Ostrowski Classification & Habiro Cross-Prime Gluing (GSWZ 2024)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CondensedAnalytic

open CategoryTheory Limits

/-- Wave-2 Task 1 (Layer 1): `P_R = R[ℕ∪{∞}]/R[∞]` is a direct summand of `R[ℕ∪{∞}]` and is
internally projective in `LightCondMod R`. -/
structure NullSeqDirectSummandInput : Prop where
  internallyProjective_quot : ∀ (R : Type) [CommRing R],
    InternallyProjective (nullSeqQuotientMod R)
  splits_biproduct : ∀ (R : Type) [CommRing R],
    Nonempty (((LightCondensed.free R).obj (LightProfinite.of PUnit).toCondensed ⊞
      nullSeqQuotientMod R) ≅ freeNullSeqMod R)

/-- Wave-2 Task 2 (Layer 1): The discrete integers `ℤ = 𝟙_ LightCondAb` are light solid
(`1 - shift` induces an isomorphism on `ihom P ℤ`). -/
structure IntLightSolidInput : Prop where
  int_isLightSolid : IsLightSolid (MonoidalCategory.tensorUnit LightCondAb)

/-- Wave-2 Task 3 (Layer 1): Continuous additive homs `ℝ →+ ℤ` vanish (even fiberwise over any
light profinite set `S`), and the harmonic null sequence witnesses that `ℝ` is NOT solid. -/
structure HomRealIntZeroInput : Prop where
  fiberwise_hom_zero : ∀ (S : LightProfinite.{0}) (f : S × ℝ → ℤ),
    Continuous f → (∀ s x y, f (s, x + y) = f (s, x) + f (s, y)) → ∀ s x, f (s, x) = 0
  real_not_solid_witness : ¬ ∃ a : ℕ → ℝ,
    Filter.Tendsto a Filter.atTop (nhds 0) ∧
    ∀ n : ℕ, a n - a (n + 1) = ((n : ℝ) + 1)⁻¹

/-- Wave-2 Task 4 (Layer 1/2): `IsEndoLocal φ` is closed under arbitrary small limits and short
exact sequence extensions whenever `P` is internally projective. -/
structure EndoLocalLimitsExtInput : Prop where
  closed_under_limits : ∀ (R : Type) [CommRing R] {P : LightCondMod R}
    (φ : P ⟶ P) (J : Type) [SmallCategory J] (F : J ⥤ LightCondMod R) [HasLimit F],
    (∀ j : J, IsEndoLocal φ (F.obj j)) → IsEndoLocal φ (limit F)
  closed_under_extensions : ∀ (R : Type) [CommRing R] {P : LightCondMod R}
    [InternallyProjective P] (φ : P ⟶ P) (S : ShortComplex (LightCondMod R)),
    S.ShortExact → IsEndoLocal φ S.X₁ → IsEndoLocal φ S.X₃ → IsEndoLocal φ S.X₂

/-- Wave-2 Task 5 (Layer 2): Every real Banach space is gaseous — for `|λ| < 1`,
`a ↦ (n ↦ a n - λ • a (n+1))` is bijective on bounded sequences and preserves null sequences. -/
structure BanachGaseousInput : Prop where
  gaseous_bijection : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (l : ℝ), |l| < 1 →
    (∀ b : ℕ → E, (∃ C : ℝ, ∀ n : ℕ, ‖b n‖ ≤ C) →
      ∃! a : ℕ → E, (∃ M : ℝ, ∀ n : ℕ, ‖a n‖ ≤ M) ∧ ∀ n : ℕ, a n - l • a (n + 1) = b n) ∧
    (∀ b : ℕ → E, Filter.Tendsto b Filter.atTop (nhds 0) →
      ∃ a : ℕ → E, Filter.Tendsto a Filter.atTop (nhds 0) ∧ ∀ n : ℕ, a n - l • a (n + 1) = b n)

/-- Wave-2 Task 6 (Layer 3): Harbater–Scholze Lecture VII Theorem 7.1(1) — for `0 < ‖x‖ ≤ r < 1`
in `ℂ`, `ker(ev_x)` in `ℤ((T))_{>r}` is principal. -/
structure HarbaterComplexKernelInput : Prop where
  complex_ker_principal : ∀ (r : ℝ) (x : ℂ), 0 < r → r < 1 → 0 < ‖x‖ → ‖x‖ ≤ r →
    ∃ f : LaurentSeries ℤ, IsFixedRadiusLaurent r f ∧
      ∀ g : LaurentSeries ℤ, IsFixedRadiusLaurent r g →
        ((∑' n : ℤ, ((g.coeff n : ℤ) : ℂ) * x ^ n) = 0 ↔
          ∃ q : LaurentSeries ℤ, IsFixedRadiusLaurent r q ∧ g = f * q)

/-- Wave-2 Task 7 (Layer 3): Harbater–Scholze Lecture VII Theorem 7.1(3) — for `0 < ‖x‖ < 1` in
`ℚ_[p]`, `ker(ev_x)` in `ℤ((T))_{>r}` is principal. -/
structure HarbaterPadicKernelInput : Prop where
  padic_ker_principal : ∀ (p : ℕ) [Fact p.Prime] (r : ℝ) (x : ℚ_[p]),
    0 < r → r < 1 → 0 < ‖x‖ → ‖x‖ < 1 →
    ∃ f : LaurentSeries ℤ, IsFixedRadiusLaurent r f ∧
      ∀ g : LaurentSeries ℤ, IsFixedRadiusLaurent r g →
        ((∑' n : ℤ, ((g.coeff n : ℤ) : ℚ_[p]) * x ^ n) = 0 ↔
          ∃ q : LaurentSeries ℤ, IsFixedRadiusLaurent r q ∧ g = f * q)

/-- Wave-2 Task 8 (Layer 3 Flagship): Harbater (1984) / Scholze Theorem 7.1 — `ℤ((T))_{>r}` is a
Principal Ideal Domain (`IsPrincipalIdealRing`) for every `0 < r < 1`. -/
structure HarbaterPIDInput : Prop where
  is_pid : ∀ r : ℝ, 0 < r → r < 1 →
    ∃ S : Subring (LaurentSeries ℤ),
      (∀ f : LaurentSeries ℤ, f ∈ S ↔ IsFixedRadiusLaurent r f) ∧
      IsPrincipalIdealRing S

/-- Wave-2 Task 9 (Layer 5 Flagship): Complete Ostrowski classification of all multiplicative
seminorms on `ℤ` (proving the point-set of the Berkovich spectrum `ℳ(ℤ)` is the star tree). -/
structure OstrowskiBerkovichInput : Prop where
  classify_seminorms : ∀ v : ℤ → ℝ,
    v 0 = 0 → v 1 = 1 → (∀ n, 0 ≤ v n) →
    (∀ a b, v (a * b) = v a * v b) → (∀ a b, v (a + b) ≤ v a + v b) →
    (∀ n : ℤ, n ≠ 0 → v n = 1) ∨
    (∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ n : ℤ, v n = (|n| : ℝ) ^ t) ∨
    (∃ p : ℕ, p.Prime ∧ ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ n : ℤ, v n = if n = 0 then 0 else c ^ (n.natAbs.factorization p))

/-- Wave-2 Task 10 (Layer 5 Flagship): Habiro–Ohtsuki / GSWZ (2024) cross-prime `p`-adic gluing:
exact `2`-adic evaluation at `q = -1` AND mod `(p^M, Φ_p(q))` congruence for every prime `p`. -/
structure HabiroCrossPrimeGluingInput : Prop where
  two_adic_gluing : ∀ c : ℕ → Polynomial ℤ,
    let γ (k : ℕ) : ℤ :=
      (∑ n ∈ Finset.range (k + 1),
        (c n * qPochhammer n).comp (Polynomial.X + 1)).coeff k
    (∑' k : ℕ, (γ k : ℤ_[2]) * (-2 : ℤ_[2]) ^ k) =
      (((c 0).eval (-1) + 2 * (c 1).eval (-1) : ℤ) : ℤ_[2])
  prime_cyclotomic_gluing : ∀ (p M : ℕ) (_hp : p.Prime) (_hM : 1 ≤ M) (c : ℕ → Polynomial ℤ),
    let γ (k : ℕ) : ℤ :=
      (∑ n ∈ Finset.range (k + 1),
        (c n * qPochhammer n).comp (Polynomial.X + 1)).coeff k
    (∑ k ∈ Finset.range (M * (p - 1)),
        Polynomial.C (γ k) * (Polynomial.X - 1) ^ k) -
      (∑ n ∈ Finset.range p, c n * qPochhammer n) ∈
        Ideal.span ({((p : Polynomial ℤ) ^ M), Polynomial.cyclotomic p ℤ} : Set (Polynomial ℤ))

end CondensedAnalytic
