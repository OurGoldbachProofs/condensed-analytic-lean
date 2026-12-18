import CondensedAnalytic.Proofs.SolidLimitAndProdzShift
import Mathlib.Condensed.Discrete.Module
import Mathlib.CategoryTheory.Sites.Subcanonical
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Self-Conquered Core Engine: `R[X]^■ ≅ ∏_{i ∈ I} R` & Universal Solidity Criterion

For any commutative ring `R : Type 1` and any profinite space `X : Profinite.{0}` such that
`LocallyConstant X R` admits a free `R`-basis `b : Module.Basis I R (LocallyConstant X R)`
(`I : Type 0`), we prove directly in Lean 4.36.0:

1. `freePointIsoDiscrete`: `(profiniteFree R).obj * ≅ discreteRingSheaf R`
2. `finFreeIsoPi`: `(finFree R).obj F ≅ ∏_{x : F} discreteRingSheaf R`
3. `profiniteSolidIsoPi`: `(profiniteSolid R).obj X ≅ ∏_{i : I} discreteRingSheaf R` via an
   explicit limit cone on `StructuredArrow X FintypeCat.toProfinite`, identifying the canonical
   solidification map `(profiniteSolidification R).app X` with the basis evaluation morphism
   `Pi.lift (fun i => b i)`.
4. `isSolid_base_of_basis_and_prod_dual`: if every `LocallyConstant X R` admits a small basis and
   every condensed `R`-linear functional `∏_I R ⟶ R` is a finite linear combination of coordinate
   projections, then `(profiniteFree R).obj *` is solid (`CondensedMod.IsSolid R`), and hence by
   `SolidLimitAndProdzShift` EVERY `(profiniteSolid R).obj S` is solid!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace CondensedAnalytic.Proofs

open CategoryTheory Limits Condensed Opposite

attribute [local instance] FintypeCat.fintype

section BasicConstructions

variable (R : Type 1) [CommRing R]

/-- The discrete condensed `R`-module `T ↦ LocallyConstant T R`. -/
noncomputable abbrev discreteRingSheaf : CondensedMod.{0} R :=
  (CondensedMod.LocallyConstant.functor R).obj (ModuleCat.of R R)

/-- Explicit view of a section of `discreteRingSheaf R` over `T` as `LocallyConstant T R`. -/
noncomputable abbrev lcOf (T : CompHaus.{0}) (x : (discreteRingSheaf R).obj.obj (op T)) :
    LocallyConstant T R := x

/-- Scalar multiplication by `r : R` as an endomorphism of `discreteRingSheaf R`. -/
noncomputable def smulEnd (r : R) : discreteRingSheaf R ⟶ discreteRingSheaf R :=
  (CondensedMod.LocallyConstant.functor R).map (ModuleCat.ofHom (LinearMap.lsmul R R r))

@[simp]
lemma smulEnd_app_apply (r : R) (T : CompHaus.{0}) (f : LocallyConstant T R) (t : T) :
    lcOf R T ((smulEnd R r).hom.app (op T) f) t = r * f t := rfl

lemma smulEnd_one : smulEnd R 1 = 𝟙 (discreteRingSheaf R) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext T
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply LocallyConstant.ext
  intro t
  change (1 : R) * lcOf R T.unop f t = lcOf R T.unop f t
  exact one_mul _

lemma smulEnd_zero : smulEnd R 0 = 0 := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext T
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply LocallyConstant.ext
  intro t
  change (0 : R) * lcOf R T.unop f t = 0
  exact zero_mul _

lemma smulEnd_add (r₁ r₂ : R) : smulEnd R (r₁ + r₂) = smulEnd R r₁ + smulEnd R r₂ := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext T
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply LocallyConstant.ext
  intro t
  change (r₁ + r₂) * lcOf R T.unop f t = r₁ * lcOf R T.unop f t + r₂ * lcOf R T.unop f t
  exact add_mul r₁ r₂ _

/-- Pointwise conservativity for `discreteRingSheaf R`: two morphisms `A ⟶ discreteRingSheaf R`
that agree on sections over the one-point space `CompHaus.of PUnit` are equal. -/
lemma eq_of_app_punit {A : CondensedMod.{0} R} {Φ Ψ : A ⟶ discreteRingSheaf R}
    (h : Φ.hom.app (op (CompHaus.of PUnit.{1})) = Ψ.hom.app (op (CompHaus.of PUnit.{1}))) :
    Φ = Ψ := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext T
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply LocallyConstant.ext
  intro t
  let pt : CompHaus.of PUnit.{1} ⟶ T.unop :=
    ConcreteCategory.ofHom ⟨fun _ => t, continuous_const⟩
  have h1 := NatTrans.naturality_apply Φ.hom pt.op x
  have h2 := NatTrans.naturality_apply Ψ.hom pt.op x
  have h1' := congrArg (fun g : LocallyConstant (CompHaus.of PUnit.{1}) R => g PUnit.unit) h1
  have h2' := congrArg (fun g : LocallyConstant (CompHaus.of PUnit.{1}) R => g PUnit.unit) h2
  calc lcOf R T.unop (Φ.hom.app T x) t
      = lcOf R (CompHaus.of PUnit.{1})
          ((discreteRingSheaf R).obj.map pt.op (Φ.hom.app (op T.unop) x)) PUnit.unit := rfl
    _ = lcOf R (CompHaus.of PUnit.{1})
          (Φ.hom.app (op (CompHaus.of PUnit.{1})) (A.obj.map pt.op x)) PUnit.unit := h1'.symm
    _ = lcOf R (CompHaus.of PUnit.{1})
          (Ψ.hom.app (op (CompHaus.of PUnit.{1})) (A.obj.map pt.op x)) PUnit.unit := by rw [h]
    _ = lcOf R (CompHaus.of PUnit.{1})
          ((discreteRingSheaf R).obj.map pt.op (Ψ.hom.app (op T.unop) x)) PUnit.unit := h2'
    _ = lcOf R T.unop (Ψ.hom.app T x) t := rfl

/-- Canonical equivalence `Hom((profiniteFree R).obj X, M) ≃ M.obj.obj (op X)` for any
`M : CondensedMod.{0} R` and `X : Profinite.{0}`. -/
noncomputable def homProfiniteFreeToModEquiv (X : Profinite.{0}) (M : CondensedMod.{0} R) :
    ((profiniteFree R).obj X ⟶ M) ≃ M.obj.obj (op (profiniteToCompHaus.obj X)) :=
  ((Condensed.freeForgetAdjunction R).homEquiv (profiniteToCondensed.obj X) M).trans
    ((coherentTopology CompHaus.{0}).uliftYonedaEquiv (X := profiniteToCompHaus.obj X)
      (F := (Condensed.forget R).obj M))

lemma homProfiniteFreeToModEquiv_comp_right (X : Profinite.{0}) {M N : CondensedMod.{0} R}
    (f : (profiniteFree R).obj X ⟶ M) (α : M ⟶ N) :
    homProfiniteFreeToModEquiv R X N (f ≫ α) =
      α.hom.app (op (profiniteToCompHaus.obj X)) (homProfiniteFreeToModEquiv R X M f) := by
  dsimp [homProfiniteFreeToModEquiv]
  rw [Adjunction.homEquiv_naturality_right]
  exact (coherentTopology CompHaus.{0}).uliftYonedaEquiv_comp _ ((Condensed.forget R).map α)

lemma homProfiniteFreeToModEquiv_naturality_left {X Y : Profinite.{0}} (g : X ⟶ Y)
    (M : CondensedMod.{0} R) (f : (profiniteFree R).obj Y ⟶ M) :
    homProfiniteFreeToModEquiv R X M ((profiniteFree R).map g ≫ f) =
      M.obj.map (profiniteToCompHaus.map g).op (homProfiniteFreeToModEquiv R Y M f) := by
  dsimp [homProfiniteFreeToModEquiv]
  rw [Adjunction.homEquiv_naturality_left]
  exact ((coherentTopology CompHaus.{0}).uliftYonedaEquiv_naturality _
    (profiniteToCompHaus.map g)).symm

lemma homProfiniteFreeToModEquiv_add (X : Profinite.{0}) (M : CondensedMod.{0} R)
    (f₁ f₂ : (profiniteFree R).obj X ⟶ M) :
    homProfiniteFreeToModEquiv R X M (f₁ + f₂) =
      homProfiniteFreeToModEquiv R X M f₁ + homProfiniteFreeToModEquiv R X M f₂ := by
  have h : ∀ f : (profiniteFree R).obj X ⟶ M,
      homProfiniteFreeToModEquiv R X M f =
        f.hom.app (op (profiniteToCompHaus.obj X))
          (homProfiniteFreeToModEquiv R X ((profiniteFree R).obj X) (𝟙 _)) := fun f => by
    rw [← homProfiniteFreeToModEquiv_comp_right, Category.id_comp]
  rw [h (f₁ + f₂), h f₁, h f₂]
  rfl

lemma homProfiniteFreeToModEquiv_zero (X : Profinite.{0}) (M : CondensedMod.{0} R) :
    homProfiniteFreeToModEquiv R X M 0 = 0 := by
  rw [← Category.id_comp (0 : (profiniteFree R).obj X ⟶ M), homProfiniteFreeToModEquiv_comp_right]
  rfl

/-- Specialized equivalence `Hom((profiniteFree R).obj X, discreteRingSheaf R) ≃ LocallyConstant X R`. -/
noncomputable def homProfiniteFreeEquiv (X : Profinite.{0}) :
    ((profiniteFree R).obj X ⟶ discreteRingSheaf R) ≃ LocallyConstant X R :=
  homProfiniteFreeToModEquiv R X (discreteRingSheaf R)

lemma homProfiniteFreeEquiv_comp_smulEnd (X : Profinite.{0})
    (f : (profiniteFree R).obj X ⟶ discreteRingSheaf R) (r : R) :
    homProfiniteFreeEquiv R X (f ≫ smulEnd R r) = r • homProfiniteFreeEquiv R X f := by
  have h := homProfiniteFreeToModEquiv_comp_right R X f (smulEnd R r)
  apply LocallyConstant.ext
  intro x
  exact congrArg (fun g : LocallyConstant X R => g x) h

lemma homProfiniteFreeEquiv_add (X : Profinite.{0})
    (f₁ f₂ : (profiniteFree R).obj X ⟶ discreteRingSheaf R) :
    homProfiniteFreeEquiv R X (f₁ + f₂) =
      homProfiniteFreeEquiv R X f₁ + homProfiniteFreeEquiv R X f₂ :=
  homProfiniteFreeToModEquiv_add R X (discreteRingSheaf R) f₁ f₂

lemma homProfiniteFreeEquiv_zero (X : Profinite.{0}) :
    homProfiniteFreeEquiv R X 0 = 0 :=
  homProfiniteFreeToModEquiv_zero R X (discreteRingSheaf R)

lemma homProfiniteFreeEquiv_sum {ι : Type*} (s : Finset ι) (X : Profinite.{0})
    (f : ι → ((profiniteFree R).obj X ⟶ discreteRingSheaf R)) :
    homProfiniteFreeEquiv R X (∑ i ∈ s, f i) = ∑ i ∈ s, homProfiniteFreeEquiv R X (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact homProfiniteFreeEquiv_zero R X
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, homProfiniteFreeEquiv_add, ih]

lemma homProfiniteFreeEquiv_naturality {X Y : Profinite.{0}} (g : X ⟶ Y)
    (f : (profiniteFree R).obj Y ⟶ discreteRingSheaf R) :
    homProfiniteFreeEquiv R X ((profiniteFree R).map g ≫ f) =
      (homProfiniteFreeEquiv R Y f).comap g.hom.hom :=
  homProfiniteFreeToModEquiv_naturality_left R g (discreteRingSheaf R) f

/-- Canonical equivalence `Hom(discreteRingSheaf R, M) ≃ M.obj.obj (op (CompHaus.of PUnit))`. -/
noncomputable def homDiscreteToModEquiv (M : CondensedMod.{0} R) :
    (discreteRingSheaf R ⟶ M) ≃ M.obj.obj (op (CompHaus.of PUnit.{1})) :=
  ((CondensedMod.LocallyConstant.adjunction R).homEquiv (ModuleCat.of R R) M).trans
    { toFun := fun φ => φ (1 : R)
      invFun := fun m => ModuleCat.ofHom (LinearMap.toSpanSingleton R _ m)
      left_inv := fun φ => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        change r • φ (1 : R) = φ r
        rw [← map_smul, smul_eq_mul, mul_one]
      right_inv := fun m => by
        change (1 : R) • m = m
        exact one_smul R m }

lemma homDiscreteToModEquiv_comp_right {M N : CondensedMod.{0} R}
    (f : discreteRingSheaf R ⟶ M) (α : M ⟶ N) :
    homDiscreteToModEquiv R N (f ≫ α) =
      α.hom.app (op (CompHaus.of PUnit.{1})) (homDiscreteToModEquiv R M f) := by
  dsimp [homDiscreteToModEquiv]
  rw [Adjunction.homEquiv_naturality_right]
  rfl

/-- The rank-1 free condensed `R`-module `(profiniteFree R).obj *` is canonically isomorphic to
the discrete condensed `R`-module `discreteRingSheaf R`. -/
noncomputable def freePointIsoDiscrete :
    (profiniteFree R).obj (Profinite.of PUnit.{1}) ≅ discreteRingSheaf R where
  hom := (homProfiniteFreeToModEquiv R (Profinite.of PUnit.{1}) (discreteRingSheaf R)).symm
    (homDiscreteToModEquiv R (discreteRingSheaf R) (𝟙 (discreteRingSheaf R)))
  inv := (homDiscreteToModEquiv R ((profiniteFree R).obj (Profinite.of PUnit.{1}))).symm
    (homProfiniteFreeToModEquiv R (Profinite.of PUnit.{1}) _ (𝟙 _))
  hom_inv_id := by
    apply (homProfiniteFreeToModEquiv R (Profinite.of PUnit.{1}) _).injective
    rw [homProfiniteFreeToModEquiv_comp_right, Equiv.apply_symm_apply]
    change (((homDiscreteToModEquiv R ((profiniteFree R).obj (Profinite.of PUnit.{1}))).symm
      (homProfiniteFreeToModEquiv R (Profinite.of PUnit.{1}) _ (𝟙 _))).hom.app
      (op (CompHaus.of PUnit.{1}))) (homDiscreteToModEquiv R (discreteRingSheaf R)
      (𝟙 (discreteRingSheaf R))) = _
    rw [← homDiscreteToModEquiv_comp_right, Category.id_comp, Equiv.apply_symm_apply]
  inv_hom_id := by
    apply (homDiscreteToModEquiv R (discreteRingSheaf R)).injective
    rw [homDiscreteToModEquiv_comp_right, Equiv.apply_symm_apply]
    change (((homProfiniteFreeToModEquiv R (Profinite.of PUnit.{1}) (discreteRingSheaf R)).symm
      (homDiscreteToModEquiv R (discreteRingSheaf R) (𝟙 (discreteRingSheaf R)))).hom.app
      (op (profiniteToCompHaus.obj (Profinite.of PUnit.{1}))))
      (homProfiniteFreeToModEquiv R (Profinite.of PUnit.{1}) _ (𝟙 _)) = _
    rw [← homProfiniteFreeToModEquiv_comp_right, Category.id_comp, Equiv.apply_symm_apply]

lemma homDiscreteToModEquiv_id :
    homDiscreteToModEquiv R (discreteRingSheaf R) (𝟙 (discreteRingSheaf R)) =
      LocallyConstant.const (CompHaus.of PUnit.{1}) (1 : R) := by
  dsimp only [homDiscreteToModEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [Adjunction.homEquiv_id]
  have hunit : (CondensedMod.LocallyConstant.adjunction R).unit.app (ModuleCat.of R R) =
      (CondensedMod.LocallyConstant.functorIsoDiscreteAux₁ R (ModuleCat.of R R)).hom := by
    change (discreteUnderlyingAdj (ModuleCat R)).unit.app (ModuleCat.of R R) ≫
      (underlying (ModuleCat R)).map
        ((CondensedMod.LocallyConstant.functorIsoDiscreteAux₂ R (ModuleCat.of R R)).hom ≫
        (discreteUnderlyingAdj (ModuleCat R)).counit.app (discreteRingSheaf R)) = _
    rw [Functor.map_comp, ← Category.assoc]
    dsimp only [CondensedMod.LocallyConstant.functorIsoDiscreteAux₂, Functor.mapIso_hom]
    have hnat : (discreteUnderlyingAdj (ModuleCat R)).unit.app (ModuleCat.of R R) ≫
        (underlying (ModuleCat R)).map
          ((discrete (ModuleCat R)).map (CondensedMod.LocallyConstant.functorIsoDiscreteAux₁ R
            (ModuleCat.of R R)).hom) =
        (CondensedMod.LocallyConstant.functorIsoDiscreteAux₁ R (ModuleCat.of R R)).hom ≫
          (discreteUnderlyingAdj (ModuleCat R)).unit.app _ :=
      ((discreteUnderlyingAdj (ModuleCat R)).unit.naturality _).symm
    have htri := (discreteUnderlyingAdj (ModuleCat R)).right_triangle_components (discreteRingSheaf R)
    rw [hnat, Category.assoc]
    change (CondensedMod.LocallyConstant.functorIsoDiscreteAux₁ R (ModuleCat.of R R)).hom ≫
        ((discreteUnderlyingAdj (ModuleCat R)).unit.app
            ((underlying (ModuleCat R)).obj (discreteRingSheaf R)) ≫
          (underlying (ModuleCat R)).map
            ((discreteUnderlyingAdj (ModuleCat R)).counit.app (discreteRingSheaf R))) = _
    rw [htri]
    exact Category.comp_id _
  rw [hunit]
  rfl

lemma freePointIsoDiscrete_inv_comp (f : (profiniteFree R).obj (Profinite.of PUnit.{1}) ⟶
    discreteRingSheaf R) :
    (freePointIsoDiscrete R).inv ≫ f =
      smulEnd R ((homProfiniteFreeEquiv R (Profinite.of PUnit.{1}) f) PUnit.unit) := by
  have h1 : homDiscreteToModEquiv R (discreteRingSheaf R) ((freePointIsoDiscrete R).inv ≫ f) =
      homProfiniteFreeEquiv R (Profinite.of PUnit.{1}) f := by
    change homDiscreteToModEquiv R (discreteRingSheaf R)
      ((homDiscreteToModEquiv R ((profiniteFree R).obj (Profinite.of PUnit.{1}))).symm
        (homProfiniteFreeToModEquiv R (Profinite.of PUnit.{1}) _ (𝟙 _)) ≫ f) = _
    rw [homDiscreteToModEquiv_comp_right, Equiv.apply_symm_apply]
    change f.hom.app (op (profiniteToCompHaus.obj (Profinite.of PUnit.{1})))
      (homProfiniteFreeToModEquiv R (Profinite.of PUnit.{1}) _ (𝟙 _)) = _
    rw [← homProfiniteFreeToModEquiv_comp_right, Category.id_comp]
    rfl
  apply (homDiscreteToModEquiv R (discreteRingSheaf R)).injective
  rw [h1]
  have h3 : homDiscreteToModEquiv R (discreteRingSheaf R)
      (smulEnd R ((homProfiniteFreeEquiv R (Profinite.of PUnit.{1}) f) PUnit.unit)) =
      (smulEnd R ((homProfiniteFreeEquiv R (Profinite.of PUnit.{1}) f) PUnit.unit)).hom.app
        (op (CompHaus.of PUnit.{1})) (LocallyConstant.const (CompHaus.of PUnit.{1}) (1 : R)) := by
    rw [← homDiscreteToModEquiv_id R, ← homDiscreteToModEquiv_comp_right, Category.id_comp]
  rw [h3]
  apply LocallyConstant.ext
  intro u
  cases u
  change (homProfiniteFreeEquiv R (Profinite.of PUnit.{1}) f) PUnit.unit =
    (homProfiniteFreeEquiv R (Profinite.of PUnit.{1}) f) PUnit.unit * 1
  rw [mul_one]

/-- Point inclusion `* ⟶ F` for `x : F`. -/
def finPointMap (F : FintypeCat.{0}) (x : F) :
    Profinite.of PUnit.{1} ⟶ FintypeCat.toProfinite.obj F :=
  ConcreteCategory.ofHom ⟨fun _ => x, continuous_const⟩

/-- Indicator locally constant function `δ_y : F → R` on a finite discrete space `F`. -/
noncomputable def finDeltaLC (F : FintypeCat.{0}) (y : F) :
    LocallyConstant (FintypeCat.toProfinite.obj F) R :=
  ⟨fun z => by classical exact if z = y then (1 : R) else 0, IsLocallyConstant.of_discrete _⟩

/-- Projection `(finFree R).obj F ⟶ discreteRingSheaf R` dual to `δ_y`. -/
noncomputable def finFreeProj (F : FintypeCat.{0}) (y : F) :
    (finFree R).obj F ⟶ discreteRingSheaf R :=
  (homProfiniteFreeEquiv R (FintypeCat.toProfinite.obj F)).symm (finDeltaLC R F y)

/-- Inclusion `discreteRingSheaf R ⟶ (finFree R).obj F` corresponding to `x : F`. -/
noncomputable def finFreeIncl (F : FintypeCat.{0}) (x : F) :
    discreteRingSheaf R ⟶ (finFree R).obj F :=
  (freePointIsoDiscrete R).inv ≫ (profiniteFree R).map (finPointMap F x)

lemma finFreeIncl_comp_finFreeProj (F : FintypeCat.{0}) (x y : F) :
    finFreeIncl R F x ≫ finFreeProj R F y = by
      classical exact if x = y then 𝟙 (discreteRingSheaf R) else 0 := by
  classical
  dsimp [finFreeIncl]
  rw [Category.assoc, freePointIsoDiscrete_inv_comp]
  have hev : (homProfiniteFreeEquiv R (Profinite.of PUnit.{1})
      ((profiniteFree R).map (finPointMap F x) ≫ finFreeProj R F y)) PUnit.unit =
      if x = y then (1 : R) else 0 := by
    rw [homProfiniteFreeEquiv_naturality]
    dsimp [finFreeProj]
    rw [Equiv.apply_symm_apply]
    rfl
  change smulEnd R ((homProfiniteFreeEquiv R (Profinite.of PUnit.{1})
      ((profiniteFree R).map (finPointMap F x) ≫ finFreeProj R F y)) PUnit.unit) = _
  rw [hev]
  split_ifs
  · exact smulEnd_one R
  · exact smulEnd_zero R

/-- Explicit isomorphism `(finFree R).obj F ≅ ∏_{y : F} discreteRingSheaf R` for finite `F`. -/
noncomputable def finFreeIsoPi (F : FintypeCat.{0}) :
    (finFree R).obj F ≅ ∏ᶜ (fun _ : F => discreteRingSheaf R) where
  hom := Pi.lift (finFreeProj R F)
  inv := ∑ x : F, Pi.π (fun _ : F => discreteRingSheaf R) x ≫ finFreeIncl R F x
  hom_inv_id := by
    classical
    have : PreservesColimitsOfSize.{0, 0} (Condensed.free.{0} R) :=
      (Condensed.freeForgetAdjunction R).leftAdjoint_preservesColimits
    have hc1 := isColimitOfPreserves profiniteToCompHaus (finProfiniteCoproductIsColimit F)
    have hc2 := isColimitOfPreserves compHausToCondensed hc1
    have hc3 := isColimitOfPreserves (Condensed.free R) hc2
    apply hc3.hom_ext
    rintro ⟨z⟩
    change (profiniteFree R).map (finPointMap F z) ≫
        (Pi.lift (finFreeProj R F) ≫
          ∑ x : F, Pi.π (fun _ : F => discreteRingSheaf R) x ≫ finFreeIncl R F x) =
      (profiniteFree R).map (finPointMap F z) ≫
        𝟙 ((profiniteFree R).obj (FintypeCat.toProfinite.obj F))
    rw [Category.comp_id]
    apply (cancel_epi (freePointIsoDiscrete R).inv).1
    change (freePointIsoDiscrete R).inv ≫ ((profiniteFree R).map (finPointMap F z) ≫
        (Pi.lift (finFreeProj R F) ≫
          ∑ x : F, Pi.π (fun _ : F => discreteRingSheaf R) x ≫ finFreeIncl R F x)) =
      finFreeIncl R F z
    rw [← Category.assoc]
    change finFreeIncl R F z ≫ (Pi.lift (finFreeProj R F) ≫
        ∑ x : F, Pi.π (fun _ : F => discreteRingSheaf R) x ≫ finFreeIncl R F x) =
      finFreeIncl R F z
    rw [Preadditive.comp_sum, Preadditive.comp_sum]
    have hterm : ∀ x : F, finFreeIncl R F z ≫ (Pi.lift (finFreeProj R F) ≫
        (Pi.π (fun _ : F => discreteRingSheaf R) x ≫ finFreeIncl R F x)) =
        if z = x then finFreeIncl R F x else 0 := by
      intro x
      have hπ : Pi.lift (finFreeProj R F) ≫ Pi.π (fun _ : F => discreteRingSheaf R) x =
          finFreeProj R F x := limit.lift_π _ (Discrete.mk x)
      rw [← Category.assoc (Pi.lift (finFreeProj R F)), hπ, ← Category.assoc,
        finFreeIncl_comp_finFreeProj]
      split_ifs <;> simp
    simp_rw [hterm]
    simp
  inv_hom_id := by
    classical
    apply Limits.limit.hom_ext
    rintro ⟨y⟩
    change (∑ x : F, Pi.π (fun _ : F => discreteRingSheaf R) x ≫ finFreeIncl R F x) ≫
        Pi.lift (finFreeProj R F) ≫ Pi.π (fun _ : F => discreteRingSheaf R) y =
      𝟙 _ ≫ Pi.π (fun _ : F => discreteRingSheaf R) y
    rw [Category.id_comp, limit.lift_π _ (Discrete.mk y)]
    dsimp only [Fan.mk_π_app]
    rw [Preadditive.sum_comp]
    have hterm : ∀ x : F, (Pi.π (fun _ : F => discreteRingSheaf R) x ≫ finFreeIncl R F x) ≫
        finFreeProj R F y =
        if x = y then Pi.π (fun _ : F => discreteRingSheaf R) x else 0 := by
      intro x
      rw [Category.assoc, finFreeIncl_comp_finFreeProj]
      split_ifs <;> simp
    simp_rw [hterm]
    simp

lemma finFreeIsoPi_hom_π (F : FintypeCat.{0}) (y : F) :
    (finFreeIsoPi R F).hom ≫ Pi.π (fun _ : F => discreteRingSheaf R) y = finFreeProj R F y :=
  limit.lift_π _ (Discrete.mk y)

lemma finFree_map_comp_finFreeProj {F₁ F₂ : FintypeCat.{0}} (f : F₁ ⟶ F₂) (y₂ : F₂) :
    (finFree R).map f ≫ finFreeProj R F₂ y₂ =
      by classical exact
        ∑ y₁ ∈ Finset.univ.filter (fun y₁ : F₁ => f y₁ = y₂), finFreeProj R F₁ y₁ := by
  classical
  apply (homProfiniteFreeEquiv R (FintypeCat.toProfinite.obj F₁)).injective
  change homProfiniteFreeEquiv R (FintypeCat.toProfinite.obj F₁)
      ((profiniteFree R).map (FintypeCat.toProfinite.map f) ≫ finFreeProj R F₂ y₂) = _
  rw [homProfiniteFreeEquiv_naturality, homProfiniteFreeEquiv_sum]
  dsimp [finFreeProj]
  simp_rw [Equiv.apply_symm_apply]
  apply LocallyConstant.ext
  intro z
  have hsum_ev : ∀ (u : Finset F₁) (g : F₁ → LocallyConstant (FintypeCat.toProfinite.obj F₁) R),
      (∑ y₁ ∈ u, g y₁) z = ∑ y₁ ∈ u, g y₁ z := fun u g =>
    map_sum (LocallyConstant.evalₗ R z) g u
  rw [hsum_ev]
  change (if f z = y₂ then (1 : R) else 0) =
    ∑ y₁ ∈ Finset.univ.filter (fun y₁ : F₁ => f y₁ = y₂), (if z = y₁ then (1 : R) else 0)
  let z' : F₁ := z
  change (if f z' = y₂ then (1 : R) else 0) =
    ∑ y₁ ∈ Finset.univ.filter (fun y₁ : F₁ => f y₁ = y₂), (if z' = y₁ then (1 : R) else 0)
  by_cases hz : f z' = y₂
  · rw [ite_eq_left_iff.2 (fun h => False.elim (h hz))]
    symm
    refine (Finset.sum_eq_single z' ?_ ?_).trans (by simp)
    · intro y₁ _ hne
      exact ite_eq_right_iff.2 (fun h => False.elim (hne h.symm))
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ z', hz⟩))
  · rw [ite_eq_right_iff.2 (fun h => False.elim (hz h))]
    symm
    refine Finset.sum_eq_zero fun y₁ hy₁ => ?_
    have hfy : f y₁ = y₂ := (Finset.mem_filter.1 hy₁).2
    have hne : z' ≠ y₁ := fun heq => hz (heq ▸ hfy)
    exact ite_eq_right_iff.2 (fun h => False.elim (hne h))

/-- Evaluation of a product of copies of `discreteRingSheaf R` at `T : CompHaus.{0}` as the
function space `J → LocallyConstant T R`. -/
noncomputable def piSectionsEquiv (J : Type 0) (T : CompHaus.{0}) :
    ((∏ᶜ (fun _ : J => discreteRingSheaf R)).obj.obj (op T)) ≃ₗ[R]
      (J → LocallyConstant T R) := by
  let F : Discrete J ⥤ CondensedMod.{0} R := Discrete.functor (fun _ : J => discreteRingSheaf R)
  let G : CondensedMod.{0} R ⥤ Type 1 :=
    sheafToPresheaf (coherentTopology CompHaus.{0}) (ModuleCat.{1} R) ⋙
      (evaluation CompHaus.{0}ᵒᵖ (ModuleCat.{1} R)).obj (op T) ⋙
      CategoryTheory.forget (ModuleCat.{1} R)
  have hlimG : IsLimit (G.mapCone (limit.cone F)) :=
    isLimitOfPreserves G (limit.isLimit F)
  let tCone := Types.productLimitCone (fun _ : J => LocallyConstant T R)
  let eTyp : ((∏ᶜ (fun _ : J => discreteRingSheaf R)).obj.obj (op T)) ≃
      (J → LocallyConstant T R) :=
    (hlimG.conePointUniqueUpToIso tCone.isLimit).toEquiv
  have hfun : ∀ x j, eTyp x j =
      lcOf R T ((Pi.π (fun _ : J => discreteRingSheaf R) j).hom.app (op T) x) := by
    intro x j
    have hfac := congrArg (fun m => m x)
      (hlimG.conePointUniqueUpToIso_hom_comp tCone.isLimit ⟨j⟩)
    exact hfac
  exact
    { toFun := fun x j =>
        lcOf R T ((Pi.π (fun _ : J => discreteRingSheaf R) j).hom.app (op T) x)
      map_add' := fun x y => by
        funext j
        exact map_add ((Pi.π (fun _ : J => discreteRingSheaf R) j).hom.app (op T)).hom x y
      map_smul' := fun r x => by
        funext j
        exact map_smul ((Pi.π (fun _ : J => discreteRingSheaf R) j).hom.app (op T)).hom r x
      invFun := eTyp.symm
      left_inv := fun x => by
        have hx : (fun j => lcOf R T ((Pi.π (fun _ : J => discreteRingSheaf R) j).hom.app (op T) x)) =
            eTyp x := by
          funext j
          exact (hfun x j).symm
        change eTyp.symm (fun j => lcOf R T ((Pi.π (fun _ : J => discreteRingSheaf R) j).hom.app (op T) x)) = x
        rw [hx, eTyp.symm_apply_apply]
      right_inv := fun f => by
        funext j
        change lcOf R T ((Pi.π (fun _ : J => discreteRingSheaf R) j).hom.app (op T) (eTyp.symm f)) = f j
        rw [← hfun (eTyp.symm f) j, eTyp.apply_symm_apply] }

@[simp]
lemma piSectionsEquiv_apply (J : Type 0) (T : CompHaus.{0})
    (x : (∏ᶜ (fun _ : J => discreteRingSheaf R)).obj.obj (op T)) (j : J) :
    piSectionsEquiv R J T x j =
      lcOf R T ((Pi.π (fun _ : J => discreteRingSheaf R) j).hom.app (op T) x) := rfl

/-- Evaluation of `∏_{i : I} discreteRingSheaf R` at the one-point space `*` as `I → R`. -/
noncomputable def piPointEquiv (I : Type 0) :
    ((∏ᶜ (fun _ : I => discreteRingSheaf R)).obj.obj (op (CompHaus.of PUnit.{1}))) ≃ₗ[R] (I → R) :=
  (piSectionsEquiv R I (CompHaus.of PUnit.{1})).trans
    (LinearEquiv.piCongrRight fun _ =>
      { toFun := fun f => f PUnit.unit
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun r => LocallyConstant.const _ r
        left_inv := fun f => by ext u; cases u; rfl
        right_inv := fun _ => rfl })

@[simp]
lemma piPointEquiv_apply (I : Type 0)
    (x : (∏ᶜ (fun _ : I => discreteRingSheaf R)).obj.obj (op (CompHaus.of PUnit.{1}))) (i : I) :
    piPointEquiv R I x i =
      lcOf R (CompHaus.of PUnit.{1})
        ((Pi.π (fun _ : I => discreteRingSheaf R) i).hom.app (op (CompHaus.of PUnit.{1})) x)
        PUnit.unit := rfl

end BasicConstructions

section ProfiniteSolidIsProduct

variable (R : Type 1) [CommRing R]

/-- Support-sum identity for an arbitrary (possibly infinite-index) `Module.Basis`. -/
lemma basis_sum_support_repr {M I : Type*} [AddCommGroup M] [Module R M]
    (b : Module.Basis I R M) (x : M) :
    ∑ i ∈ (b.repr x).support, b.repr x i • b i = x := by
  simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr x

/-- Helper: linearity of finite `Finsupp`-weighted projection sums into `discreteRingSheaf R`. -/
lemma finsupp_pi_smulEnd_add {I : Type 0} (v₁ v₂ : I →₀ R) :
    ∑ i ∈ (v₁ + v₂).support,
        Pi.π (fun _ : I => discreteRingSheaf R) i ≫ smulEnd R ((v₁ + v₂) i) =
      (∑ i ∈ v₁.support, Pi.π (fun _ : I => discreteRingSheaf R) i ≫ smulEnd R (v₁ i)) +
      (∑ i ∈ v₂.support, Pi.π (fun _ : I => discreteRingSheaf R) i ≫ smulEnd R (v₂ i)) := by
  classical
  let S : Finset I := v₁.support ∪ v₂.support
  have h12 : ∑ i ∈ (v₁ + v₂).support,
      Pi.π (fun _ : I => discreteRingSheaf R) i ≫ smulEnd R ((v₁ + v₂) i) =
      ∑ i ∈ S, Pi.π (fun _ : I => discreteRingSheaf R) i ≫ smulEnd R (v₁ i + v₂ i) := by
    refine Finset.sum_subset Finsupp.support_add fun i _ hi => ?_
    rw [Finsupp.notMem_support_iff.1 hi, smulEnd_zero, Limits.comp_zero]
  have h1 : ∑ i ∈ v₁.support,
      Pi.π (fun _ : I => discreteRingSheaf R) i ≫ smulEnd R (v₁ i) =
      ∑ i ∈ S, Pi.π (fun _ : I => discreteRingSheaf R) i ≫ smulEnd R (v₁ i) := by
    refine Finset.sum_subset Finset.subset_union_left fun i _ hi => ?_
    rw [Finsupp.notMem_support_iff.1 hi, smulEnd_zero, Limits.comp_zero]
  have h2 : ∑ i ∈ v₂.support,
      Pi.π (fun _ : I => discreteRingSheaf R) i ≫ smulEnd R (v₂ i) =
      ∑ i ∈ S, Pi.π (fun _ : I => discreteRingSheaf R) i ≫ smulEnd R (v₂ i) := by
    refine Finset.sum_subset Finset.subset_union_right fun i _ hi => ?_
    rw [Finsupp.notMem_support_iff.1 hi, smulEnd_zero, Limits.comp_zero]
  rw [h12, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smulEnd_add, Preadditive.comp_add]

lemma finsupp_pi_smulEnd_sum {I : Type 0} {ι : Type*} (u : Finset ι) (w : ι → (I →₀ R)) :
    ∑ i ∈ (∑ j ∈ u, w j).support,
        Pi.π (fun _ : I => discreteRingSheaf R) i ≫ smulEnd R ((∑ j ∈ u, w j) i) =
      ∑ j ∈ u, ∑ i ∈ (w j).support,
        Pi.π (fun _ : I => discreteRingSheaf R) i ≫ smulEnd R (w j i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, finsupp_pi_smulEnd_add, ih]

/-- Fiber indicator `1_{g⁻¹(y)} ∈ LocallyConstant X R` for `g : X ⟶ F` (`F : FintypeCat`). -/
noncomputable def fiberIndicator {X : Profinite.{0}}
    (g : StructuredArrow X FintypeCat.toProfinite) (y : g.right) : LocallyConstant X R :=
  (finDeltaLC R g.right y).comap g.hom.hom.hom

lemma fiberIndicator_eq_sum_preimage {X : Profinite.{0}}
    {g₁ g₂ : StructuredArrow X FintypeCat.toProfinite} (φ : g₁ ⟶ g₂) (y₂ : g₂.right) :
    fiberIndicator R g₂ y₂ =
      by classical exact
        ∑ y₁ ∈ Finset.univ.filter (fun y₁ : g₁.right => φ.right y₁ = y₂),
          fiberIndicator R g₁ y₁ := by
  classical
  apply LocallyConstant.ext
  intro x
  have hw : φ.right (g₁.hom x) = g₂.hom x :=
    congrArg (fun f : X ⟶ FintypeCat.toProfinite.obj g₂.right => f x) (StructuredArrow.w φ)
  have hsum_ev : ∀ (u : Finset g₁.right) (h : g₁.right → LocallyConstant X R),
      (∑ y₁ ∈ u, h y₁) x = ∑ y₁ ∈ u, h y₁ x := fun u h =>
    map_sum (LocallyConstant.evalₗ R x) h u
  rw [hsum_ev]
  change (if g₂.hom x = y₂ then (1 : R) else 0) =
    ∑ y₁ ∈ Finset.univ.filter (fun y₁ : g₁.right => φ.right y₁ = y₂),
      (if g₁.hom x = y₁ then (1 : R) else 0)
  let gx : g₁.right := g₁.hom x
  have hgx : g₂.hom x = φ.right gx := hw.symm
  rw [hgx]
  change (if φ.right gx = y₂ then (1 : R) else 0) =
    ∑ y₁ ∈ Finset.univ.filter (fun y₁ : g₁.right => φ.right y₁ = y₂),
      (if gx = y₁ then (1 : R) else 0)
  by_cases hx : φ.right gx = y₂
  · rw [ite_eq_left_iff.2 (fun h => False.elim (h hx))]
    symm
    refine (Finset.sum_eq_single gx ?_ ?_).trans (by simp)
    · intro y₁ _ hne
      exact ite_eq_right_iff.2 (fun h => False.elim (hne h.symm))
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩))
  · rw [ite_eq_right_iff.2 (fun h => False.elim (hx h))]
    symm
    refine Finset.sum_eq_zero fun y₁ hy₁ => ?_
    have hfy : φ.right y₁ = y₂ := (Finset.mem_filter.1 hy₁).2
    have hne : gx ≠ y₁ := fun heq => hx (heq ▸ hfy)
    exact ite_eq_right_iff.2 (fun h => False.elim (hne h))

/-- The cone leg `∏_{i : I} R ⟶ (finFree R).obj g.right` defined by expanding each fiber
indicator `1_{g⁻¹(y)}` in the basis `b` of `LocallyConstant X R`. -/
noncomputable def solidProductConeLeg {X : Profinite.{0}} {I : Type 0}
    (b : Module.Basis I R (LocallyConstant X R))
    (g : StructuredArrow X FintypeCat.toProfinite) :
    ∏ᶜ (fun _ : I => discreteRingSheaf R) ⟶ (finFree R).obj g.right :=
  Pi.lift (fun y : g.right =>
    ∑ i ∈ (b.repr (fiberIndicator R g y)).support,
      Pi.π (fun _ : I => discreteRingSheaf R) i ≫ smulEnd R (b.repr (fiberIndicator R g y) i)) ≫
    (finFreeIsoPi R g.right).inv

lemma solidProductConeLeg_comp_finFreeProj {X : Profinite.{0}} {I : Type 0}
    (b : Module.Basis I R (LocallyConstant X R))
    (g : StructuredArrow X FintypeCat.toProfinite) (y : g.right) :
    solidProductConeLeg R b g ≫ finFreeProj R g.right y =
      ∑ i ∈ (b.repr (fiberIndicator R g y)).support,
        Pi.π (fun _ : I => discreteRingSheaf R) i ≫ smulEnd R (b.repr (fiberIndicator R g y) i) := by
  dsimp [solidProductConeLeg]
  rw [← finFreeIsoPi_hom_π, ← Category.assoc, Category.assoc (Pi.lift _),
    Iso.inv_hom_id, Category.comp_id]
  exact limit.lift_π _ (Discrete.mk y)

/-- The explicit cone with apex `∏_{i : I} R` over `StructuredArrow.proj X toProfinite ⋙ finFree R`. -/
noncomputable def solidProductCone {X : Profinite.{0}} {I : Type 0}
    (b : Module.Basis I R (LocallyConstant X R)) :
    Cone (StructuredArrow.proj X FintypeCat.toProfinite ⋙ finFree R) where
  pt := ∏ᶜ (fun _ : I => discreteRingSheaf R)
  π :=
    { app := solidProductConeLeg R b
      naturality := fun g₁ g₂ φ => by
        classical
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Functor.comp_obj, Functor.comp_map,
          StructuredArrow.proj_obj, StructuredArrow.proj_map]
        rw [Category.id_comp]
        rw [← cancel_mono (finFreeIsoPi R g₂.right).hom]
        apply Limits.limit.hom_ext
        rintro ⟨y₂⟩
        rw [Category.assoc, Category.assoc, finFreeIsoPi_hom_π,
          solidProductConeLeg_comp_finFreeProj, Category.assoc]
        change _ = solidProductConeLeg R b g₁ ≫ ((finFree R).map φ.right ≫ finFreeProj R g₂.right y₂)
        rw [finFree_map_comp_finFreeProj, Preadditive.comp_sum]
        simp_rw [solidProductConeLeg_comp_finFreeProj]
        have hrepr : b.repr (fiberIndicator R g₂ y₂) =
            ∑ y₁ ∈ Finset.univ.filter (fun y₁ : g₁.right => φ.right y₁ = y₂),
              b.repr (fiberIndicator R g₁ y₁) := by
          rw [fiberIndicator_eq_sum_preimage R φ y₂, map_sum]
        rw [hrepr]
        exact finsupp_pi_smulEnd_sum R _ (fun y₁ => b.repr (fiberIndicator R g₁ y₁)) }

/-- Helper: every fiber of a morphism `X ⟶ FintypeCat.toProfinite.obj F` is open. -/
lemma fiber_open_finProfinite {X : Profinite.{0}} (F : FintypeCat.{0})
    (g : X ⟶ FintypeCat.toProfinite.obj F) (y : F) :
    IsOpen ((fun x : X => (g x : F)) ⁻¹' {y}) := by
  let _ : TopologicalSpace F := ⊥
  have hcont : Continuous (fun x : X => (g x : F)) := g.hom.hom.continuous
  exact hcont.isOpen_preimage {y} trivial

/-- Helper: build a `Profinite` morphism into `FintypeCat.toProfinite.obj F` from open fibers. -/
def toFinProfiniteHom {X : Profinite.{0}} (F : FintypeCat.{0})
    (f : X → F) (hf : ∀ y : F, IsOpen (f ⁻¹' {y})) :
    X ⟶ FintypeCat.toProfinite.obj F :=
  ConcreteCategory.ofHom
    { toFun := f
      continuous_toFun := by
        let _ : TopologicalSpace F := ⊥
        rw [continuous_def]
        intro s _
        have hEq : f ⁻¹' s = ⋃ y ∈ s, f ⁻¹' {y} := by ext x; simp
        rw [hEq]
        exact isOpen_biUnion fun y _ => hf y }

/-- Key algebraic lemma: given any `R`-module `M` and compatible families `a g : g.right → M`
over `StructuredArrow X FintypeCat.toProfinite`, there is a unique `R`-linear map
`φ : LocallyConstant X R →ₗ[R] M` with `φ (fiberIndicator g y) = a g y`. -/
lemma existsUnique_linearMap_of_compatible {X : Profinite.{0}} {M : Type 1}
    [AddCommGroup M] [Module R M]
    (a : ∀ g : StructuredArrow X FintypeCat.toProfinite, g.right → M)
    (hcompat : ∀ {g₁ g₂ : StructuredArrow X FintypeCat.toProfinite} (φ : g₁ ⟶ g₂) (y₂ : g₂.right),
      a g₂ y₂ = by classical exact
        ∑ y₁ ∈ Finset.univ.filter (fun y₁ : g₁.right => φ.right y₁ = y₂), a g₁ y₁) :
    ∃! Φ : LocallyConstant X R →ₗ[R] M,
      ∀ (g : StructuredArrow X FintypeCat.toProfinite) (y : g.right),
        Φ (fiberIndicator R g y) = a g y := by
  classical
  -- Step 1: values outside `Set.range g.hom` automatically vanish!
  have ha_zero : ∀ (g : StructuredArrow X FintypeCat.toProfinite) (y : g.right),
      y ∉ Set.range g.hom → a g y = 0 := by
    intro g y hy
    let F' : FintypeCat.{0} := FintypeCat.of { z : g.right // z ≠ y }
    let g' : StructuredArrow X FintypeCat.toProfinite :=
      StructuredArrow.mk (Y := F')
        (toFinProfiniteHom F' (fun x => ⟨g.hom x, fun heq => hy ⟨x, heq⟩⟩) fun z => by
          have hpre : (fun x : X => (⟨g.hom x, fun heq => hy ⟨x, heq⟩⟩ : F')) ⁻¹' {z} =
              (fun x : X => (g.hom x : g.right)) ⁻¹' {z.1} := by
            ext x
            simp [Subtype.ext_iff]
          rw [hpre]
          exact fiber_open_finProfinite g.right g.hom z.1)
    let ι : F' ⟶ g.right := FintypeCat.homMk Subtype.val
    let φ : g' ⟶ g := StructuredArrow.homMk ι (by ext x; rfl)
    have hc := hcompat φ y
    rw [hc]
    refine Finset.sum_eq_zero fun z hz => ?_
    exact False.elim (z.2 (Finset.mem_filter.1 hz).2)
  -- Step 2: any locally constant function `h : LocallyConstant X R` factors through a small
  -- finite quotient `Quotient (Setoid.ker h) : Type 0`!
  have hfactor : ∀ h : LocallyConstant X R,
      ∃ (g : StructuredArrow X FintypeCat.toProfinite) (u : g.right → R),
        ∀ x : X, u (g.hom x) = h x := by
    intro h
    let Q : Type 0 := Quotient (Setoid.ker h)
    let uQ : Q → R := Quotient.lift h (fun _ _ hab => hab)
    have huQ_inj : Function.Injective uQ := by
      intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn with
      | _ x₁ =>
        induction q₂ using Quotient.inductionOn with
        | _ x₂ => exact Quotient.sound hq
    have hfinRange : Finite (Set.range h) := h.range_finite.to_subtype
    have hfinQ : Finite Q :=
      Finite.of_injective (fun q => (⟨uQ q, by
        induction q using Quotient.inductionOn with
        | _ x => exact ⟨x, rfl⟩⟩ : Set.range h)) (fun q₁ q₂ hq =>
          huQ_inj (congrArg Subtype.val hq))
    let F : FintypeCat.{0} := FintypeCat.of Q
    let g : StructuredArrow X FintypeCat.toProfinite :=
      StructuredArrow.mk (Y := F)
        (toFinProfiniteHom F (fun x => Quotient.mk (Setoid.ker h) x) fun q => by
          have hopen : IsOpen (h ⁻¹' {uQ q}) := h.isLocallyConstant.isOpen_fiber (uQ q)
          convert hopen using 1
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          constructor
          · intro hxq
            rw [← hxq]
            rfl
          · intro hxu
            exact huQ_inj hxu)
    exact ⟨g, uQ, fun x => rfl⟩
  -- Step 3: the weighted sum `∑ y, u y • a g y` depends only on `u ∘ g.hom`.
  have hwell : ∀ (g₁ g₂ : StructuredArrow X FintypeCat.toProfinite)
      (u₁ : g₁.right → R) (u₂ : g₂.right → R),
      (∀ x : X, u₁ (g₁.hom x) = u₂ (g₂.hom x)) →
      ∑ y₁ : g₁.right, u₁ y₁ • a g₁ y₁ = ∑ y₂ : g₂.right, u₂ y₂ • a g₂ y₂ := by
    intro g₁ g₂ u₁ u₂ heq
    let F₁₂ : FintypeCat.{0} := FintypeCat.of (g₁.right × g₂.right)
    let g₁₂ : StructuredArrow X FintypeCat.toProfinite :=
      StructuredArrow.mk (Y := F₁₂)
        (toFinProfiniteHom F₁₂ (fun x => (g₁.hom x, g₂.hom x)) fun z => by
          have hpre : (fun x : X => ((g₁.hom x, g₂.hom x) : g₁.right × g₂.right)) ⁻¹' {z} =
              ((fun x : X => (g₁.hom x : g₁.right)) ⁻¹' {z.1}) ∩
              ((fun x : X => (g₂.hom x : g₂.right)) ⁻¹' {z.2}) := by
            ext x
            simp [Prod.ext_iff]
          rw [hpre]
          exact (fiber_open_finProfinite g₁.right g₁.hom z.1).inter
            (fiber_open_finProfinite g₂.right g₂.hom z.2))
    let φ₁ : g₁₂ ⟶ g₁ := StructuredArrow.homMk (FintypeCat.homMk Prod.fst) (by ext x; rfl)
    let φ₂ : g₁₂ ⟶ g₂ := StructuredArrow.homMk (FintypeCat.homMk Prod.snd) (by ext x; rfl)
    have h1 : ∑ y₁ : g₁.right, u₁ y₁ • a g₁ y₁ =
        ∑ z : g₁.right × g₂.right, u₁ z.1 • a g₁₂ z := by
      calc ∑ y₁ : g₁.right, u₁ y₁ • a g₁ y₁
          = ∑ y₁ : g₁.right, u₁ y₁ •
              ∑ z ∈ Finset.univ.filter (fun z : g₁.right × g₂.right => z.1 = y₁), a g₁₂ z := by
                refine Finset.sum_congr rfl fun y₁ _ => ?_
                rw [hcompat φ₁ y₁]
                congr 1
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext z
                simp [φ₁]
        _ = ∑ y₁ : g₁.right,
              ∑ z ∈ Finset.univ.filter (fun z : g₁.right × g₂.right => z.1 = y₁), u₁ z.1 • a g₁₂ z := by
                refine Finset.sum_congr rfl fun y₁ _ => ?_
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun z hz => ?_
                rw [(Finset.mem_filter.1 hz).2]
        _ = ∑ z : g₁.right × g₂.right, u₁ z.1 • a g₁₂ z := by
                rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
                  (fun _ _ => Finset.mem_univ _)]
    have h2 : ∑ y₂ : g₂.right, u₂ y₂ • a g₂ y₂ =
        ∑ z : g₁.right × g₂.right, u₂ z.2 • a g₁₂ z := by
      calc ∑ y₂ : g₂.right, u₂ y₂ • a g₂ y₂
          = ∑ y₂ : g₂.right, u₂ y₂ •
              ∑ z ∈ Finset.univ.filter (fun z : g₁.right × g₂.right => z.2 = y₂), a g₁₂ z := by
                refine Finset.sum_congr rfl fun y₂ _ => ?_
                rw [hcompat φ₂ y₂]
                congr 1
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext z
                simp [φ₂]
        _ = ∑ y₂ : g₂.right,
              ∑ z ∈ Finset.univ.filter (fun z : g₁.right × g₂.right => z.2 = y₂), u₂ z.2 • a g₁₂ z := by
                refine Finset.sum_congr rfl fun y₂ _ => ?_
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun z hz => ?_
                rw [(Finset.mem_filter.1 hz).2]
        _ = ∑ z : g₁.right × g₂.right, u₂ z.2 • a g₁₂ z := by
                rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd)
                  (fun _ _ => Finset.mem_univ _)]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ Set.range g₁₂.hom
    · obtain ⟨x, hx⟩ := hz
      have hx1 : g₁.hom x = z.1 := congrArg Prod.fst hx
      have hx2 : g₂.hom x = z.2 := congrArg Prod.snd hx
      rw [← hx1, ← hx2, heq x]
    · rw [ha_zero g₁₂ z hz, smul_zero, smul_zero]
  -- Step 4: construct `Φ` via `Classical.choose` on `hfactor`.
  let val : LocallyConstant X R → M := fun h =>
    ∑ y : (hfactor h).choose.right, (hfactor h).choose_spec.choose y • a (hfactor h).choose y
  have hval_eq : ∀ (h : LocallyConstant X R) (g : StructuredArrow X FintypeCat.toProfinite)
      (u : g.right → R), (∀ x : X, u (g.hom x) = h x) → val h = ∑ y : g.right, u y • a g y := by
    intro h g u hu
    exact hwell _ g _ u (fun x => ((hfactor h).choose_spec.choose_spec x).trans (hu x).symm)
  let Φ : LocallyConstant X R →ₗ[R] M :=
    { toFun := val
      map_add' := fun h₁ h₂ => by
        obtain ⟨g₁, u₁, hu₁⟩ := hfactor h₁
        obtain ⟨g₂, u₂, hu₂⟩ := hfactor h₂
        let F₁₂ : FintypeCat.{0} := FintypeCat.of (g₁.right × g₂.right)
        let g₁₂ : StructuredArrow X FintypeCat.toProfinite :=
          StructuredArrow.mk (Y := F₁₂)
            (toFinProfiniteHom F₁₂ (fun x => (g₁.hom x, g₂.hom x)) fun z => by
              have hpre : (fun x : X => ((g₁.hom x, g₂.hom x) : g₁.right × g₂.right)) ⁻¹' {z} =
                  ((fun x : X => (g₁.hom x : g₁.right)) ⁻¹' {z.1}) ∩
                  ((fun x : X => (g₂.hom x : g₂.right)) ⁻¹' {z.2}) := by
                ext x
                simp [Prod.ext_iff]
              rw [hpre]
              exact (fiber_open_finProfinite g₁.right g₁.hom z.1).inter
                (fiber_open_finProfinite g₂.right g₂.hom z.2))
        rw [hval_eq (h₁ + h₂) g₁₂ (fun z => u₁ z.1 + u₂ z.2) (fun x => by
            change u₁ (g₁.hom x) + u₂ (g₂.hom x) = h₁ x + h₂ x
            rw [hu₁ x, hu₂ x]),
          hval_eq h₁ g₁₂ (fun z => u₁ z.1) (fun x => hu₁ x),
          hval_eq h₂ g₁₂ (fun z => u₂ z.2) (fun x => hu₂ x),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => add_smul _ _ _
      map_smul' := fun r h => by
        obtain ⟨g, u, hu⟩ := hfactor h
        rw [RingHom.id_apply, hval_eq (r • h) g (fun y => r * u y) (fun x => by
            change r * u (g.hom x) = r * h x
            rw [hu x]),
          hval_eq h g u hu, Finset.smul_sum]
        refine Finset.sum_congr rfl fun y _ => mul_smul r (u y) (a g y) }
  refine ⟨Φ, ?_, ?_⟩
  · intro g y
    change val (fiberIndicator R g y) = a g y
    have hfib : ∀ x : X, (if g.hom x = y then (1 : R) else 0) = fiberIndicator R g y x := fun _ => rfl
    rw [hval_eq (fiberIndicator R g y) g (fun z => if z = y then (1 : R) else 0) hfib]
    refine (Finset.sum_eq_single y ?_ ?_).trans (by simp)
    · intro z _ hne
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ y))
  · intro Ψ hΨ
    ext h
    obtain ⟨g, u, hu⟩ := hfactor h
    have hh : h = ∑ y : g.right, u y • fiberIndicator R g y := by
      apply LocallyConstant.ext
      intro x
      have hsum_ev : (∑ y : g.right, u y • fiberIndicator R g y) x =
          ∑ y : g.right, (u y • fiberIndicator R g y) x :=
        map_sum (LocallyConstant.evalₗ R x) _ _
      rw [hsum_ev]
      let gx : g.right := g.hom x
      change h x = ∑ y : g.right, u y * (if gx = y then (1 : R) else 0)
      rw [← hu x]
      change u gx = ∑ y : g.right, u y * (if gx = y then (1 : R) else 0)
      symm
      refine (Finset.sum_eq_single gx ?_ ?_).trans (by simp)
      · intro y _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ gx))
    rw [hh, map_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, map_smul, hΨ g y]
    change u y • a g y = u y • val (fiberIndicator R g y)
    congr 1
    symm
    have hfib : ∀ x : X, (if g.hom x = y then (1 : R) else 0) = fiberIndicator R g y x := fun _ => rfl
    rw [hval_eq (fiberIndicator R g y) g (fun z => if z = y then (1 : R) else 0) hfib]
    refine (Finset.sum_eq_single y ?_ ?_).trans (by simp)
    · intro z _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ y))

/-- The explicit cone `solidProductCone R b` is a limit cone in `CondensedMod.{0} R`. -/
noncomputable def solidProductConeIsLimit {X : Profinite.{0}} {I : Type 0}
    (b : Module.Basis I R (LocallyConstant X R)) :
    IsLimit (solidProductCone R b) := by
  classical
  apply isLimitOfReflects (sheafToPresheaf (coherentTopology CompHaus.{0}) (ModuleCat.{1} R))
  apply evaluationJointlyReflectsLimits
  intro T'
  let T : CompHaus.{0} := T'.unop
  let E : CondensedMod.{0} R ⥤ ModuleCat.{1} R :=
    sheafToPresheaf (coherentTopology CompHaus.{0}) (ModuleCat.{1} R) ⋙
      (evaluation CompHaus.{0}ᵒᵖ (ModuleCat.{1} R)).obj (op T)
  change IsLimit (E.mapCone (solidProductCone R b))
  let finSec (F : FintypeCat.{0}) :
      ((finFree R).obj F).obj.obj (op T) ≃ₗ[R] (F → LocallyConstant T R) :=
    ({ toFun := ((finFreeIsoPi R F).hom.hom.app (op T)).hom
       map_add' := map_add ((finFreeIsoPi R F).hom.hom.app (op T)).hom
       map_smul' := map_smul ((finFreeIsoPi R F).hom.hom.app (op T)).hom
       invFun := ((finFreeIsoPi R F).inv.hom.app (op T)).hom
       left_inv := fun x => congrArg (fun m : (finFree R).obj F ⟶ (finFree R).obj F =>
         m.hom.app (op T) x) (finFreeIsoPi R F).hom_inv_id
       right_inv := fun x => congrArg (fun m : ∏ᶜ (fun _ : F => discreteRingSheaf R) ⟶ _ =>
         m.hom.app (op T) x) (finFreeIsoPi R F).inv_hom_id } :
      ((finFree R).obj F).obj.obj (op T) ≃ₗ[R]
        (∏ᶜ (fun _ : F => discreteRingSheaf R)).obj.obj (op T)).trans (piSectionsEquiv R F T)
  have hfinSec_apply : ∀ (F : FintypeCat.{0}) (x : ((finFree R).obj F).obj.obj (op T)) (y : F),
      finSec F x y = lcOf R T ((finFreeProj R F y).hom.app (op T) x) := by
    intro F x y
    dsimp [finSec]
    exact congrArg (fun m : (finFree R).obj F ⟶ discreteRingSheaf R =>
      lcOf R T (m.hom.app (op T) x)) (finFreeIsoPi_hom_π R F y)
  have hleg_apply : ∀ (x : (∏ᶜ (fun _ : I => discreteRingSheaf R)).obj.obj (op T))
      (g : StructuredArrow X FintypeCat.toProfinite) (y : g.right),
      finSec g.right ((solidProductConeLeg R b g).hom.app (op T) x) y =
        ∑ i ∈ (b.repr (fiberIndicator R g y)).support,
          b.repr (fiberIndicator R g y) i • piSectionsEquiv R I T x i := by
    intro x g y
    rw [hfinSec_apply]
    change lcOf R T (((solidProductConeLeg R b g ≫ finFreeProj R g.right y).hom.app (op T)) x) = _
    rw [solidProductConeLeg_comp_finFreeProj]
    have hsum : ∀ (s : Finset I) (f : I → (∏ᶜ (fun _ : I => discreteRingSheaf R) ⟶
        discreteRingSheaf R)),
        lcOf R T (((∑ i ∈ s, f i).hom.app (op T)) x) =
          ∑ i ∈ s, lcOf R T ((f i).hom.app (op T) x) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg (lcOf R T ((f a).hom.app (op T) x) + ·) ih
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply LocallyConstant.ext
    intro t
    exact smulEnd_app_apply R (b.repr (fiberIndicator R g y) i) T _ t
  let compat_of_cone (s : Cone ((StructuredArrow.proj X FintypeCat.toProfinite ⋙ finFree R) ⋙ E))
      (p : s.pt) :
      ∀ {g₁ g₂ : StructuredArrow X FintypeCat.toProfinite} (φ : g₁ ⟶ g₂) (y₂ : g₂.right),
        finSec g₂.right (s.π.app g₂ p) y₂ =
          ∑ y₁ ∈ Finset.univ.filter (fun y₁ : g₁.right => φ.right y₁ = y₂),
            finSec g₁.right (s.π.app g₁ p) y₁ := by
    intro g₁ g₂ φ y₂
    have hw : ((finFree R).map φ.right).hom.app (op T) (s.π.app g₁ p) = s.π.app g₂ p :=
      congrArg (fun m : s.pt ⟶ ((finFree R).obj g₂.right).obj.obj (op T) => m p) (s.w φ)
    rw [← hw, hfinSec_apply]
    change lcOf R T (((finFree R).map φ.right ≫ finFreeProj R g₂.right y₂).hom.app (op T)
      (s.π.app g₁ p)) = _
    rw [finFree_map_comp_finFreeProj]
    have hsum : ∀ (u : Finset g₁.right) (f : g₁.right → ((finFree R).obj g₁.right ⟶
        discreteRingSheaf R)),
        lcOf R T (((∑ y₁ ∈ u, f y₁).hom.app (op T)) (s.π.app g₁ p)) =
          ∑ y₁ ∈ u, lcOf R T ((f y₁).hom.app (op T) (s.π.app g₁ p)) := by
      intro u f
      induction u using Finset.induction_on with
      | empty => rfl
      | insert a₀ u₀ ha₀ ih =>
        rw [Finset.sum_insert ha₀, Finset.sum_insert ha₀]
        exact congrArg (lcOf R T ((f a₀).hom.app (op T) (s.π.app g₁ p)) + ·) ih
    rw [hsum]
    refine Finset.sum_congr rfl fun y₁ _ => (hfinSec_apply g₁.right _ y₁).symm
  let Φ_of (s : Cone ((StructuredArrow.proj X FintypeCat.toProfinite ⋙ finFree R) ⋙ E)) (p : s.pt) :
      LocallyConstant X R →ₗ[R] LocallyConstant T R :=
    (existsUnique_linearMap_of_compatible R
      (fun g y => finSec g.right (s.π.app g p) y) (compat_of_cone s p)).choose
  have hΦ_spec : ∀ s p g y, Φ_of s p (fiberIndicator R g y) = finSec g.right (s.π.app g p) y :=
    fun s p => (existsUnique_linearMap_of_compatible R
      (fun g y => finSec g.right (s.π.app g p) y) (compat_of_cone s p)).choose_spec.1
  have hΦ_uniq : ∀ s p (Ψ : LocallyConstant X R →ₗ[R] LocallyConstant T R),
      (∀ g y, Ψ (fiberIndicator R g y) = finSec g.right (s.π.app g p) y) → Ψ = Φ_of s p :=
    fun s p => (existsUnique_linearMap_of_compatible R
      (fun g y => finSec g.right (s.π.app g p) y) (compat_of_cone s p)).choose_spec.2
  let liftHom (s : Cone ((StructuredArrow.proj X FintypeCat.toProfinite ⋙ finFree R) ⋙ E)) :
      s.pt ⟶ (E.mapCone (solidProductCone R b)).pt :=
    ModuleCat.ofHom
      { toFun := fun p => (piSectionsEquiv R I T).symm (fun i => Φ_of s p (b i))
        map_add' := fun p₁ p₂ => by
          apply (piSectionsEquiv R I T).injective
          rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
            LinearEquiv.apply_symm_apply]
          have hadd : Φ_of s p₁ + Φ_of s p₂ = Φ_of s (p₁ + p₂) := by
            apply hΦ_uniq s (p₁ + p₂)
            intro g y
            change Φ_of s p₁ (fiberIndicator R g y) + Φ_of s p₂ (fiberIndicator R g y) =
              finSec g.right (s.π.app g (p₁ + p₂)) y
            rw [hΦ_spec s p₁ g y, hΦ_spec s p₂ g y, map_add (s.π.app g).hom, map_add]
            rfl
          funext i
          exact (congrArg (fun f : LocallyConstant X R →ₗ[R] LocallyConstant T R => f (b i))
            hadd).symm
        map_smul' := fun r p => by
          apply (piSectionsEquiv R I T).injective
          rw [RingHom.id_apply, map_smul, LinearEquiv.apply_symm_apply,
            LinearEquiv.apply_symm_apply]
          have hsmul : r • Φ_of s p = Φ_of s (r • p) := by
            apply hΦ_uniq s (r • p)
            intro g y
            change r • Φ_of s p (fiberIndicator R g y) = finSec g.right (s.π.app g (r • p)) y
            rw [hΦ_spec s p g y, map_smul (s.π.app g).hom, map_smul]
            rfl
          funext i
          exact (congrArg (fun f : LocallyConstant X R →ₗ[R] LocallyConstant T R => f (b i))
            hsmul).symm }
  refine IsLimit.mk liftHom (fun s g => ?_) (fun s m hm => ?_)
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    apply (finSec g.right).injective
    funext y
    change finSec g.right ((solidProductConeLeg R b g).hom.app (op T) (liftHom s p)) y =
      finSec g.right (s.π.app g p) y
    rw [hleg_apply]
    change ∑ i ∈ (b.repr (fiberIndicator R g y)).support,
        b.repr (fiberIndicator R g y) i •
          piSectionsEquiv R I T ((piSectionsEquiv R I T).symm (fun j => Φ_of s p (b j))) i = _
    rw [LinearEquiv.apply_symm_apply, ← hΦ_spec s p g y]
    have hlin : fiberIndicator R g y =
        ∑ i ∈ (b.repr (fiberIndicator R g y)).support,
          (b.repr (fiberIndicator R g y) i) • b i := (basis_sum_support_repr R b _).symm
    conv_rhs => rw [hlin, map_sum]
    refine Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    apply (piSectionsEquiv R I T).injective
    change piSectionsEquiv R I T (m p) =
      piSectionsEquiv R I T ((piSectionsEquiv R I T).symm (fun i => Φ_of s p (b i)))
    rw [LinearEquiv.apply_symm_apply]
    let Ψ : LocallyConstant X R →ₗ[R] LocallyConstant T R :=
      b.constr R (fun i => piSectionsEquiv R I T (m p) i)
    have hΨ : ∀ g y, Ψ (fiberIndicator R g y) = finSec g.right (s.π.app g p) y := by
      intro g y
      have hmg : (solidProductConeLeg R b g).hom.app (op T) (m p) = s.π.app g p :=
        congrArg (fun f : s.pt ⟶ ((finFree R).obj g.right).obj.obj (op T) => f p) (hm g)
      rw [← hmg, hleg_apply]
      have hlin : fiberIndicator R g y =
          ∑ i ∈ (b.repr (fiberIndicator R g y)).support,
            (b.repr (fiberIndicator R g y) i) • b i := (basis_sum_support_repr R b _).symm
      conv_lhs => rw [hlin, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      dsimp [Ψ]
      rw [Module.Basis.constr_basis]
    have heq := hΦ_uniq s p Ψ hΨ
    funext i
    have hi := congrArg (fun f : LocallyConstant X R →ₗ[R] LocallyConstant T R => f (b i)) heq
    dsimp [Ψ] at hi
    rw [Module.Basis.constr_basis] at hi
    exact hi

/-- **Core Isomorphism**: `(profiniteSolid R).obj X ≅ ∏_{i : I} discreteRingSheaf R` whenever
`LocallyConstant X R` has an `R`-basis indexed by `I : Type 0`. -/
noncomputable def profiniteSolidIsoPi {X : Profinite.{0}} {I : Type 0}
    (b : Module.Basis I R (LocallyConstant X R)) :
    (profiniteSolid R).obj X ≅ ∏ᶜ (fun _ : I => discreteRingSheaf R) :=
  (profiniteSolidIsPointwiseRightKanExtension R X).conePointUniqueUpToIso
    (solidProductConeIsLimit R b)

/-- Under `profiniteSolidIsoPi`, the canonical solidification morphism
`(profiniteSolidification R).app X : R[X] ⟶ R[X]^■ ≅ ∏_I R` has `i`-th coordinate `b i`. -/
lemma profiniteSolidification_comp_iso_π {X : Profinite.{0}} {I : Type 0}
    (b : Module.Basis I R (LocallyConstant X R)) (i : I) :
    ((profiniteSolidification R).app X ≫ (profiniteSolidIsoPi R b).hom) ≫
      Pi.π (fun _ : I => discreteRingSheaf R) i =
      (homProfiniteFreeEquiv R X).symm (b i) := by
  let β : (profiniteFree R).obj X ⟶ ∏ᶜ (fun _ : I => discreteRingSheaf R) :=
    Pi.lift (fun j => (homProfiniteFreeEquiv R X).symm (b j))
  suffices hβ : (profiniteSolidification R).app X ≫ (profiniteSolidIsoPi R b).hom = β by
    rw [hβ]
    exact limit.lift_π _ (Discrete.mk i)
  apply (solidProductConeIsLimit R b).hom_ext
  intro g
  have h1 : ((profiniteSolidification R).app X ≫ (profiniteSolidIsoPi R b).hom) ≫
      solidProductConeLeg R b g = (profiniteFree R).map g.hom := by
    rw [Category.assoc]
    have hfac := (profiniteSolidIsPointwiseRightKanExtension R X).conePointUniqueUpToIso_hom_comp
      (solidProductConeIsLimit R b) g
    dsimp only [profiniteSolidIsoPi]
    change (profiniteSolidification R).app X ≫
      (((profiniteSolidIsPointwiseRightKanExtension R X).conePointUniqueUpToIso
        (solidProductConeIsLimit R b)).hom ≫ (solidProductCone R b).π.app g) = _
    rw [hfac]
    change (profiniteSolidification R).app X ≫
      ((profiniteSolid R).map g.hom ≫ (profiniteSolidCounit R).app g.right) =
      (profiniteFree R).map g.hom
    rw [← Category.assoc, ← (profiniteSolidification R).naturality g.hom, Category.assoc]
    have hcounit : (profiniteSolidification R).app (FintypeCat.toProfinite.obj g.right) ≫
        (profiniteSolidCounit R).app g.right = 𝟙 ((finFree R).obj g.right) := by
      have h := Functor.liftOfIsRightKanExtension_fac (profiniteSolid R) (profiniteSolidCounit R)
        (profiniteFree R) (𝟙 (finFree R))
      exact congrArg (fun α : FintypeCat.toProfinite ⋙ profiniteFree R ⟶ finFree R =>
        α.app g.right) h
    rw [hcounit]
    exact Category.comp_id _
  change ((profiniteSolidification R).app X ≫ (profiniteSolidIsoPi R b).hom) ≫
      solidProductConeLeg R b g = β ≫ solidProductConeLeg R b g
  rw [h1]
  symm
  rw [← cancel_mono (finFreeIsoPi R g.right).hom]
  apply Limits.limit.hom_ext
  rintro ⟨y⟩
  rw [Category.assoc, Category.assoc, finFreeIsoPi_hom_π,
    solidProductConeLeg_comp_finFreeProj, Preadditive.comp_sum]
  change _ = ((profiniteFree R).map g.hom ≫ (finFreeIsoPi R g.right).hom) ≫
    Pi.π (fun _ : g.right => discreteRingSheaf R) y
  rw [Category.assoc, finFreeIsoPi_hom_π]
  apply (homProfiniteFreeEquiv R X).injective
  rw [homProfiniteFreeEquiv_sum, homProfiniteFreeEquiv_naturality]
  dsimp [finFreeProj]
  rw [Equiv.apply_symm_apply]
  have hterm : ∀ j : I, homProfiniteFreeEquiv R X
      (β ≫ Pi.π (fun _ : I => discreteRingSheaf R) j ≫
        smulEnd R (b.repr (fiberIndicator R g y) j)) =
      b.repr (fiberIndicator R g y) j • b j := by
    intro j
    rw [← Category.assoc]
    have hπ : β ≫ Pi.π (fun _ : I => discreteRingSheaf R) j =
        (homProfiniteFreeEquiv R X).symm (b j) := limit.lift_π _ (Discrete.mk j)
    rw [hπ, homProfiniteFreeEquiv_comp_smulEnd, Equiv.apply_symm_apply]
  refine (Finset.sum_congr rfl fun j _ => hterm j).trans ?_
  exact basis_sum_support_repr R b (fiberIndicator R g y)

/-- **Universal Solidity Criterion**: if `LocallyConstant X R` admits a small basis for every
`X : Profinite.{0}` and every condensed morphism `∏_I R ⟶ R` is a finite linear combination of
coordinate projections, then `(profiniteFree R).obj *` is solid (`CondensedMod.IsSolid R`). -/
theorem isSolid_base_of_basis_and_prod_dual
    (hBasis : ∀ X : Profinite.{0}, ∃ I : Type 0, Nonempty (Module.Basis I R (LocallyConstant X R)))
    (hDual : ∀ (I : Type 0) (Φ : ∏ᶜ (fun _ : I => discreteRingSheaf R) ⟶ discreteRingSheaf R),
      ∃ (s : Finset I) (c : I → R),
        Φ = ∑ i ∈ s, Pi.π (fun _ : I => discreteRingSheaf R) i ≫ smulEnd R (c i)) :
    CondensedMod.IsSolid R ((profiniteFree R).obj (Profinite.of PUnit.{1})) := by
  refine isSolid_of_iso ?_ (freePointIsoDiscrete R).symm
  constructor
  intro X
  rw [isIso_iff_bijective]
  obtain ⟨I, ⟨b⟩⟩ := hBasis X
  let e := profiniteSolidIsoPi R b
  let s : (profiniteFree R).obj X ⟶ (profiniteSolid R).obj X := (profiniteSolidification R).app X
  change Function.Bijective (fun f : (profiniteSolid R).obj X ⟶ discreteRingSheaf R => s ≫ f)
  constructor
  · intro f₁ f₂ hEq
    dsimp only at hEq
    have hzero : s ≫ (f₁ - f₂) = 0 := by
      rw [Preadditive.comp_sub, hEq, sub_self]
    let Φ : ∏ᶜ (fun _ : I => discreteRingSheaf R) ⟶ discreteRingSheaf R := e.inv ≫ (f₁ - f₂)
    obtain ⟨t, c, hΦ⟩ := hDual I Φ
    have hcomp : (s ≫ e.hom) ≫ Φ = 0 := by
      dsimp [Φ]
      rw [Category.assoc, Iso.hom_inv_id_assoc, hzero]
    rw [hΦ, Preadditive.comp_sum] at hcomp
    have hLC : ∑ i ∈ t, c i • b i = 0 := by
      have h0 := congrArg (homProfiniteFreeEquiv R X) hcomp
      rw [homProfiniteFreeEquiv_sum, homProfiniteFreeEquiv_zero] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Category.assoc, profiniteSolidification_comp_iso_π,
        homProfiniteFreeEquiv_comp_smulEnd, Equiv.apply_symm_apply]
    have hc0 : ∀ i ∈ t, c i = 0 :=
      (linearIndependent_iff'.1 b.linearIndependent) t c hLC
    have hΦ0 : Φ = 0 := by
      rw [hΦ]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hc0 i hi, smulEnd_zero, Limits.comp_zero]
    have hsub : f₁ - f₂ = 0 := by
      have := congrArg (e.hom ≫ ·) hΦ0
      dsimp [Φ] at this
      rw [← Category.assoc, e.hom_inv_id, Category.id_comp, Limits.comp_zero] at this
      exact this
    exact sub_eq_zero.1 hsub
  · intro g
    let h : LocallyConstant X R := homProfiniteFreeEquiv R X g
    let Φ : ∏ᶜ (fun _ : I => discreteRingSheaf R) ⟶ discreteRingSheaf R :=
      ∑ i ∈ (b.repr h).support,
        Pi.π (fun _ : I => discreteRingSheaf R) i ≫ smulEnd R (b.repr h i)
    refine ⟨e.hom ≫ Φ, ?_⟩
    dsimp only
    apply (homProfiniteFreeEquiv R X).injective
    rw [← Category.assoc]
    dsimp [Φ]
    rw [Preadditive.comp_sum]
    have hsum_eq := homProfiniteFreeEquiv_sum R (b.repr h).support X
      (fun j => (s ≫ e.hom) ≫ Pi.π (fun _ : I => discreteRingSheaf R) j ≫ smulEnd R (b.repr h j))
    refine hsum_eq.trans ?_
    have hterm : ∀ i : I, homProfiniteFreeEquiv R X
        ((s ≫ e.hom) ≫ Pi.π (fun _ : I => discreteRingSheaf R) i ≫ smulEnd R (b.repr h i)) =
        b.repr h i • b i := by
      intro i
      rw [← Category.assoc, profiniteSolidification_comp_iso_π,
        homProfiniteFreeEquiv_comp_smulEnd, Equiv.apply_symm_apply]
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    exact basis_sum_support_repr R b h

end ProfiniteSolidIsProduct

end CondensedAnalytic.Proofs
