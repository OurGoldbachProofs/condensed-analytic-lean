import Mathlib.Topology.Constructions
import Mathlib.Topology.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Topology.Category.Profinite.Nobeling.Induction
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Ring.ULift
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Condensed.Discrete.Module
import Mathlib.Condensed.Solid
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Topology.Category.Profinite.Extend
import Mathlib.Condensed.Limits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Topology.Category.Profinite.AsLimit

section

/- The product model below is adapted from GasProfiniteSolidIsProd by wuxiaotiankevin,
   commit ee89a01e9e4b8d7494a1325bb7b853f8f2674083, under the repository's Apache 2.0 license. -/

open CategoryTheory Limits

namespace SolidZProductModel

section LocallyConstantColimit

variable {R : Type 1} [CommRing R] (S : Profinite.{0})

/-- Pullback of a function on a finite type along a morphism in `Profinite`. -/
def comapFinite {T : FintypeCat.{0}} (f : S ⟶ FintypeCat.toProfinite.obj T) (ψ : T → R) :
    LocallyConstant S R :=
  ⟨fun s => ψ (f s), fun U => by
    let V : Set (FintypeCat.toProfinite.obj T) := ψ ⁻¹' U
    have hpre : (fun s => ψ (f s)) ⁻¹' U = f ⁻¹' V := rfl
    rw [hpre]
    exact (isOpen_discrete V).preimage f.hom.hom.continuous⟩

omit [CommRing R] in
lemma comapFinite_apply {T : FintypeCat.{0}} (f : S ⟶ FintypeCat.toProfinite.obj T)
    (ψ : T → R) (s : S) :
    comapFinite S f ψ s = ψ (f s) := rfl

lemma comapFinite_add {T : FintypeCat.{0}} (f : S ⟶ FintypeCat.toProfinite.obj T)
    (ψ₁ ψ₂ : T → R) :
    comapFinite S f (ψ₁ + ψ₂) = comapFinite S f ψ₁ + comapFinite S f ψ₂ := by
  ext s; rfl

lemma comapFinite_smul {T : FintypeCat.{0}} (f : S ⟶ FintypeCat.toProfinite.obj T)
    (r : R) (ψ : T → R) :
    comapFinite S f (r • ψ) = r • comapFinite S f ψ := by
  ext s; rfl

/-- Indicator function on a finite type. -/
noncomputable def indicator (T : FintypeCat.{0}) (t : T) : T → R :=
  fun t' => by classical exact if t' = t then 1 else 0

lemma indicator_apply (T : FintypeCat.{0}) (t t' : T) :
    indicator (R := R) T t t' = by classical exact if t' = t then 1 else 0 := rfl

/-- Given a compatible family of linear maps on `X.right → R`, there is a unique
linear map on `LocallyConstant S R` factoring through all finite quotients. -/
lemma exists_unique_linearMap_of_compatible
    {N : Type 1} [AddCommGroup N] [Module R N]
    (α : ∀ X : StructuredArrow S FintypeCat.toProfinite, (X.right → R) →ₗ[R] N)
    (hα : ∀ {X Y : StructuredArrow S FintypeCat.toProfinite} (u : X ⟶ Y) (ψ : Y.right → R),
      α X (fun t₁ => ψ (u.right t₁)) = α Y ψ) :
    ∃! β : LocallyConstant S R →ₗ[R] N,
      ∀ (X : StructuredArrow S FintypeCat.toProfinite) (ψ : X.right → R),
        β (comapFinite S X.hom ψ) = α X ψ := by
  classical
  have hfactor : ∀ φ : LocallyConstant S R,
      ∃ (X : StructuredArrow S FintypeCat.toProfinite) (ψ : X.right → R),
        comapFinite S X.hom ψ = φ := by
    intro φ
    have hfin : (Set.range φ).Finite := φ.range_finite
    let _ : Fintype (Set.range φ) := hfin.fintype
    let n : ℕ := Fintype.card (Set.range φ)
    let e : Set.range φ ≃ Fin n := Fintype.equivFin (Set.range φ)
    let T : FintypeCat.{0} := FintypeCat.of (Fin n)
    let f_fun : S → FintypeCat.toProfinite.obj T := fun s => e ⟨φ s, s, rfl⟩
    have hf_cont : Continuous f_fun := by
      rw [continuous_discrete_rng]
      intro y
      have hpre : f_fun ⁻¹' {y} = φ ⁻¹' {(e.symm y).1} := by
        ext s
        change e ⟨φ s, s, rfl⟩ = y ↔ φ s = (e.symm y).1
        constructor
        · intro h
          have h1 : (⟨φ s, s, rfl⟩ : Set.range φ) = e.symm y := by
            rw [← h, Equiv.symm_apply_apply]
          exact congrArg Subtype.val h1
        · intro h
          have h1 : (⟨φ s, s, rfl⟩ : Set.range φ) = e.symm y := Subtype.ext h
          rw [h1]
          exact e.apply_symm_apply y
      rw [hpre]
      exact φ.isLocallyConstant {(e.symm y).1}
    let f : S ⟶ FintypeCat.toProfinite.obj T := ConcreteCategory.ofHom ⟨f_fun, hf_cont⟩
    let X : StructuredArrow S FintypeCat.toProfinite := StructuredArrow.mk f
    refine ⟨X, fun k => (e.symm k).1, ?_⟩
    ext s
    change (e.symm (e ⟨φ s, s, rfl⟩)).1 = φ s
    simp
  have hwell : ∀ (X₁ X₂ : StructuredArrow S FintypeCat.toProfinite)
      (ψ₁ : X₁.right → R) (ψ₂ : X₂.right → R),
      comapFinite S X₁.hom ψ₁ = comapFinite S X₂.hom ψ₂ →
      α X₁ ψ₁ = α X₂ ψ₂ := by
    intro X₁ X₂ ψ₁ ψ₂ hEq
    let pairFun : S → X₁.right × X₂.right := fun s => (X₁.hom s, X₂.hom s)
    let _ : Fintype (Set.range pairFun) := (Set.toFinite (Set.range pairFun)).fintype
    let T₃ : FintypeCat.{0} := FintypeCat.of (Set.range pairFun)
    let f₃_fun : S → FintypeCat.toProfinite.obj T₃ := fun s => ⟨pairFun s, s, rfl⟩
    have hf₃_cont : Continuous f₃_fun := by
      rw [continuous_discrete_rng]
      intro y
      let V₁ : Set (FintypeCat.toProfinite.obj X₁.right) := {y.1.1}
      let V₂ : Set (FintypeCat.toProfinite.obj X₂.right) := {y.1.2}
      have hpre : f₃_fun ⁻¹' {y} = (X₁.hom ⁻¹' V₁) ∩ (X₂.hom ⁻¹' V₂) := by
        ext s
        change (⟨(X₁.hom s, X₂.hom s), s, rfl⟩ : Set.range pairFun) = y ↔
          X₁.hom s = y.1.1 ∧ X₂.hom s = y.1.2
        exact Iff.trans Subtype.ext_iff Prod.ext_iff
      rw [hpre]
      exact ((isOpen_discrete V₁).preimage X₁.hom.hom.hom.continuous).inter
        ((isOpen_discrete V₂).preimage X₂.hom.hom.hom.continuous)
    let f₃ : S ⟶ FintypeCat.toProfinite.obj T₃ := ConcreteCategory.ofHom ⟨f₃_fun, hf₃_cont⟩
    let X₃ : StructuredArrow S FintypeCat.toProfinite := StructuredArrow.mk f₃
    let g₁ : X₃.right ⟶ X₁.right := FintypeCat.homMk (fun (y : Set.range pairFun) => y.1.1)
    let g₂ : X₃.right ⟶ X₂.right := FintypeCat.homMk (fun (y : Set.range pairFun) => y.1.2)
    have hw₁ : X₃.hom ≫ FintypeCat.toProfinite.map g₁ = X₁.hom := by
      ext s; rfl
    have hw₂ : X₃.hom ≫ FintypeCat.toProfinite.map g₂ = X₂.hom := by
      ext s; rfl
    let u₁ : X₃ ⟶ X₁ := StructuredArrow.homMk g₁ hw₁
    let u₂ : X₃ ⟶ X₂ := StructuredArrow.homMk g₂ hw₂
    rw [← hα u₁ ψ₁, ← hα u₂ ψ₂]
    congr 1
    funext ⟨⟨t₁, t₂⟩, s, hs⟩
    have hs1 : X₁.hom s = t₁ := congrArg Prod.fst hs
    have hs2 : X₂.hom s = t₂ := congrArg Prod.snd hs
    have hval := congrArg (fun f => f s) hEq
    simpa [comapFinite_apply, u₁, u₂, g₁, g₂, hs1, hs2] using hval
  let β_fun : LocallyConstant S R → N := fun φ =>
    α (hfactor φ).choose (hfactor φ).choose_spec.choose
  have hβ_eval : ∀ (X : StructuredArrow S FintypeCat.toProfinite) (ψ : X.right → R),
      β_fun (comapFinite S X.hom ψ) = α X ψ := by
    intro X ψ
    exact hwell _ X _ ψ (hfactor (comapFinite S X.hom ψ)).choose_spec.choose_spec
  have hβ_add : ∀ φ₁ φ₂ : LocallyConstant S R, β_fun (φ₁ + φ₂) = β_fun φ₁ + β_fun φ₂ := by
    intro φ₁ φ₂
    obtain ⟨X₁, ψ₁, h₁⟩ := hfactor φ₁
    obtain ⟨X₂, ψ₂, h₂⟩ := hfactor φ₂
    let _ : Fintype X₁.right := FintypeCat.fintype
    let _ : Fintype X₂.right := FintypeCat.fintype
    let T₃ : FintypeCat.{0} := FintypeCat.of (X₁.right × X₂.right)
    let f₃_fun : S → FintypeCat.toProfinite.obj T₃ := fun s => (X₁.hom s, X₂.hom s)
    have hf₃_cont : Continuous f₃_fun := by
      rw [continuous_discrete_rng]
      intro y
      let V₁ : Set (FintypeCat.toProfinite.obj X₁.right) := {y.1}
      let V₂ : Set (FintypeCat.toProfinite.obj X₂.right) := {y.2}
      have hpre : f₃_fun ⁻¹' {y} = (X₁.hom ⁻¹' V₁) ∩ (X₂.hom ⁻¹' V₂) := by
        ext s
        change (X₁.hom s, X₂.hom s) = y ↔ X₁.hom s = y.1 ∧ X₂.hom s = y.2
        exact Prod.ext_iff
      rw [hpre]
      exact ((isOpen_discrete V₁).preimage X₁.hom.hom.hom.continuous).inter
        ((isOpen_discrete V₂).preimage X₂.hom.hom.hom.continuous)
    let f₃ : S ⟶ FintypeCat.toProfinite.obj T₃ := ConcreteCategory.ofHom ⟨f₃_fun, hf₃_cont⟩
    let X₃ : StructuredArrow S FintypeCat.toProfinite := StructuredArrow.mk f₃
    let ψ₁' : X₃.right → R := fun p => ψ₁ p.1
    let ψ₂' : X₃.right → R := fun p => ψ₂ p.2
    have h₁' : comapFinite S X₃.hom ψ₁' = φ₁ := by rw [← h₁]; ext s; rfl
    have h₂' : comapFinite S X₃.hom ψ₂' = φ₂ := by rw [← h₂]; ext s; rfl
    have hsum : comapFinite S X₃.hom (ψ₁' + ψ₂') = φ₁ + φ₂ := by
      rw [comapFinite_add, h₁', h₂']
    rw [← hsum, ← h₁', ← h₂', hβ_eval, hβ_eval, hβ_eval, map_add]
  have hβ_smul : ∀ (r : R) (φ : LocallyConstant S R), β_fun (r • φ) = r • β_fun φ := by
    intro r φ
    obtain ⟨X, ψ, h⟩ := hfactor φ
    have hsm : comapFinite S X.hom (r • ψ) = r • φ := by
      rw [comapFinite_smul, h]
    rw [← hsm, ← h, hβ_eval, hβ_eval, map_smul]
  refine ⟨⟨⟨β_fun, hβ_add⟩, hβ_smul⟩, hβ_eval, ?_⟩
  intro β' hβ'
  ext φ
  obtain ⟨X, ψ, h⟩ := hfactor φ
  rw [← h, hβ']
  exact (hβ_eval X ψ).symm

end LocallyConstantColimit

section BiproductStructure

variable (R : Type 1) [CommRing R]

/-- The free condensed `R`-module on a point. -/
noncomputable abbrev ptMod : CondensedMod.{0} R :=
  (Condensed.profiniteFree R).obj (Profinite.of PUnit)

/-- Point inclusion `PUnit ⟶ T` in `Profinite`. -/
def ptProfinite (T : FintypeCat.{0}) (t : T) :
    Profinite.of PUnit ⟶ FintypeCat.toProfinite.obj T :=
  ConcreteCategory.ofHom ⟨fun _ => t, continuous_const⟩

/-- Inclusion of the `t`-th summand into `(finFree R).obj T`. -/
noncomputable def finFreeIn (T : FintypeCat.{0}) (t : T) :
    ptMod R ⟶ (Condensed.finFree R).obj T :=
  (Condensed.profiniteFree R).map (ptProfinite T t)

/-- `FintypeCat.toProfinite.obj T` mapped to `CompHaus` is the coproduct of `T`-many points. -/
def compHausFiniteCoproductIsColimit (T : FintypeCat.{0}) :
    IsColimit (Cofan.mk (profiniteToCompHaus.obj (FintypeCat.toProfinite.obj T))
      (fun t : T => profiniteToCompHaus.map (ptProfinite T t))) :=
  haveI : Finite (profiniteToCompHaus.obj (FintypeCat.toProfinite.obj T)) :=
    show Finite T from inferInstance
  haveI : DiscreteTopology (profiniteToCompHaus.obj (FintypeCat.toProfinite.obj T)) :=
    Finite.instDiscreteTopology
  Cofan.IsColimit.mk _
    (fun s => ConcreteCategory.ofHom
      (⟨fun t => (s.inj t) PUnit.unit, continuous_of_discreteTopology⟩ :
        C(profiniteToCompHaus.obj (FintypeCat.toProfinite.obj T), s.pt)))
    (fun s t => by
      ext ⟨⟩
      rfl)
    (fun s m hm => by
      ext t
      exact ConcreteCategory.congr_hom (hm t) PUnit.unit)

/-- `(finFree R).obj T` is the coproduct of `T`-many copies of `ptMod R`. -/
noncomputable def finFreeIsColimit (T : FintypeCat.{0}) :
    IsColimit (Cofan.mk ((Condensed.finFree R).obj T) (finFreeIn R T)) := by
  have : (Condensed.free R).IsLeftAdjoint := (Condensed.freeForgetAdjunction R).isLeftAdjoint
  let c₁ := Cofan.mk (profiniteToCompHaus.obj (FintypeCat.toProfinite.obj T))
    (fun t : T => profiniteToCompHaus.map (ptProfinite T t))
  have hc₁ : IsColimit c₁ := compHausFiniteCoproductIsColimit T
  have hc₂ : IsColimit (compHausToCondensed.mapCocone c₁) := isColimitOfPreserves _ hc₁
  have hc₃ : IsColimit ((Condensed.free R).mapCocone (compHausToCondensed.mapCocone c₁)) :=
    isColimitOfPreserves _ hc₂
  refine IsColimit.equivOfNatIsoOfIso ?_ _ _ ?_ hc₃
  · exact Discrete.natIso (fun _ => Iso.refl _)
  · refine Cocone.ext (Iso.refl _) (fun ⟨t⟩ => ?_)
    dsimp [c₁, finFreeIn, Condensed.profiniteFree, profiniteToCondensed]
    rw [Category.comp_id]
    rfl

/-- Helper: `CondensedMod.{0} R` has biproducts indexed by `T : FintypeCat.{0}`. -/
lemma hasBiproduct_finFree (T : FintypeCat.{0}) :
    HasBiproduct (fun _ : T => ptMod R) := by
  have : HasFiniteBiproducts (CondensedMod.{0} R) := HasFiniteBiproducts.of_hasFiniteProducts
  have : HasBiproductsOfShape T (CondensedMod.{0} R) := hasBiproductsOfShape_finite _
  infer_instance

/-- Canonical isomorphism between `(finFree R).obj T` and the biproduct `⨁_{t : T} ptMod R`. -/
noncomputable def finFreeIsoBiproduct (T : FintypeCat.{0}) :
    haveI := hasBiproduct_finFree R T
    (Condensed.finFree R).obj T ≅ ⨁ (fun _ : T => ptMod R) :=
  letI := hasBiproduct_finFree R T
  IsColimit.coconePointUniqueUpToIso (finFreeIsColimit R T)
    (biproduct.isColimit (fun _ : T => ptMod R))

/-- Projection from `(finFree R).obj T` to the `t`-th coordinate `ptMod R`. -/
noncomputable def finFreeProj (T : FintypeCat.{0}) (t : T) :
    (Condensed.finFree R).obj T ⟶ ptMod R :=
  letI := hasBiproduct_finFree R T
  (finFreeIsoBiproduct R T).hom ≫ biproduct.π (fun _ : T => ptMod R) t

lemma finFreeIn_comp_iso (T : FintypeCat.{0}) (t : T) :
    haveI := hasBiproduct_finFree R T
    finFreeIn R T t ≫ (finFreeIsoBiproduct R T).hom = biproduct.ι (fun _ : T => ptMod R) t := by
  have := hasBiproduct_finFree R T
  simpa [finFreeIsoBiproduct] using
    IsColimit.comp_coconePointUniqueUpToIso_hom (finFreeIsColimit R T)
      (biproduct.isColimit (fun _ : T => ptMod R)) ⟨t⟩

lemma finFreeIn_comp_proj (T : FintypeCat.{0}) (t₁ t₂ : T) :
    finFreeIn R T t₁ ≫ finFreeProj R T t₂ =
      by classical exact if t₁ = t₂ then 𝟙 (ptMod R) else 0 := by
  classical
  have := hasBiproduct_finFree R T
  rw [finFreeProj, ← Category.assoc, finFreeIn_comp_iso, biproduct.ι_π]
  split_ifs with h
  · subst h; simp
  · rfl

lemma finFree_hom_ext {A : CondensedMod.{0} R} {T : FintypeCat.{0}}
    {f g : A ⟶ (Condensed.finFree R).obj T}
    (h : ∀ t : T, f ≫ finFreeProj R T t = g ≫ finFreeProj R T t) : f = g := by
  have := hasBiproduct_finFree R T
  rw [← cancel_mono (finFreeIsoBiproduct R T).hom]
  apply biproduct.hom_ext
  intro t
  simpa [finFreeProj, Category.assoc] using h t

lemma finFree_map_comp_proj {T₁ T₂ : FintypeCat.{0}} (g : T₁ ⟶ T₂) (t₂ : T₂) :
    letI : Fintype T₁ := FintypeCat.fintype
    (Condensed.finFree R).map g ≫ finFreeProj R T₂ t₂ =
      ∑ t₁ : T₁, by classical exact if g t₁ = t₂ then finFreeProj R T₁ t₁ else 0 := by
  classical
  let _ : Fintype T₁ := FintypeCat.fintype
  apply (finFreeIsColimit R T₁).hom_ext
  intro ⟨t₁⟩
  change finFreeIn R T₁ t₁ ≫ ((Condensed.finFree R).map g ≫ finFreeProj R T₂ t₂) =
    finFreeIn R T₁ t₁ ≫ ∑ t₁' : T₁, if g t₁' = t₂ then finFreeProj R T₁ t₁' else 0
  have h1 : finFreeIn R T₁ t₁ ≫ (Condensed.finFree R).map g = finFreeIn R T₂ (g t₁) := by
    dsimp [finFreeIn, Condensed.finFree]
    rw [← Functor.map_comp]
    congr 1
  rw [← Category.assoc, h1, finFreeIn_comp_proj, Preadditive.comp_sum]
  rw [Finset.sum_eq_single t₁]
  · split_ifs with h
    · rw [finFreeIn_comp_proj]
      simp
    · simp
  · intro t₁' _ hne
    split_ifs
    · rw [finFreeIn_comp_proj]
      simp [Ne.symm hne]
    · simp
  · intro h
    exact absurd (Finset.mem_univ t₁) h

/-- Scalar multiplication of morphisms in `CondensedMod.{0} R` by `r : R`. -/
def smulHom {A B : CondensedMod.{0} R} (r : R) (f : A ⟶ B) : A ⟶ B :=
  (fullyFaithfulSheafToPresheaf (coherentTopology CompHaus.{0}) (ModuleCat.{1} R)).preimage
    { app := fun C => r • f.hom.app C
      naturality := fun C₁ C₂ u => by
        simp [Linear.comp_smul, Linear.smul_comp, f.hom.naturality] }

@[simp]
lemma smulHom_app {A B : CondensedMod.{0} R} (r : R) (f : A ⟶ B) (C : CompHaus.{0}ᵒᵖ) :
    (smulHom R r f).hom.app C = r • f.hom.app C := rfl

lemma smulHom_zero {A B : CondensedMod.{0} R} (f : A ⟶ B) : smulHom R 0 f = 0 := by
  ext C x
  simp

lemma smulHom_add {A B : CondensedMod.{0} R} (r₁ r₂ : R) (f : A ⟶ B) :
    smulHom R (r₁ + r₂) f = smulHom R r₁ f + smulHom R r₂ f := by
  ext C x
  simp [add_smul]

end BiproductStructure

section MainProof

variable (R : Type 1) [CommRing R] (S : Profinite.{0}) (I : Type)
  (b : Module.Basis I R (LocallyConstant S R))

/-- The product of `I`-many copies of `ptMod R`. -/
noncomputable abbrev prodPt : CondensedMod.{0} R :=
  limit (Discrete.functor (fun _ : I => ptMod R))

/-- Evaluation of a locally constant function `φ` on `prodPt` via the basis `b`. -/
noncomputable def evalBasis (φ : LocallyConstant S R) : prodPt R I ⟶ ptMod R :=
  (b.repr φ).sum (fun i r => smulHom R r (limit.π (Discrete.functor (fun _ : I => ptMod R)) ⟨i⟩))

lemma evalBasis_add (φ₁ φ₂ : LocallyConstant S R) :
    evalBasis R S I b (φ₁ + φ₂) = evalBasis R S I b φ₁ + evalBasis R S I b φ₂ := by
  unfold evalBasis
  rw [map_add]
  exact Finsupp.sum_add_index' (fun i => smulHom_zero R _) (fun i r₁ r₂ => smulHom_add R r₁ r₂ _)

lemma evalBasis_zero : evalBasis R S I b 0 = 0 := by
  simp [evalBasis]

lemma evalBasis_sum {α : Type*} (s : Finset α) (f : α → LocallyConstant S R) :
    evalBasis R S I b (∑ a ∈ s, f a) = ∑ a ∈ s, evalBasis R S I b (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [evalBasis_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, evalBasis_add, ih]

lemma evalBasis_app (φ : LocallyConstant S R) (C : CompHaus.{0}ᵒᵖ) (x : (prodPt R I).obj.obj C) :
    (evalBasis R S I b φ).hom.app C x =
      (b.repr φ).sum (fun i r =>
        r • (limit.π (Discrete.functor (fun _ : I => ptMod R)) ⟨i⟩).hom.app C x) := by
  let evalF : CondensedMod.{0} R ⥤ ModuleCat.{1} R :=
    sheafToPresheaf (coherentTopology CompHaus.{0}) (ModuleCat.{1} R) ⋙
      (evaluation CompHaus.{0}ᵒᵖ (ModuleCat.{1} R)).obj C
  have h1 : (evalBasis R S I b φ).hom.app C = evalF.map (evalBasis R S I b φ) := rfl
  rw [h1, evalBasis, Finsupp.sum, Functor.map_sum]
  change (∑ i ∈ (b.repr φ).support,
    evalF.map (smulHom R (b.repr φ i)
      (limit.π (Discrete.functor (fun _ : I => ptMod R)) ⟨i⟩))).hom x = _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply, Finsupp.sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change (smulHom R (b.repr φ i)
    (limit.π (Discrete.functor (fun _ : I => ptMod R)) ⟨i⟩)).hom.app C x = _
  rw [smulHom_app]
  rfl

lemma evalBasis_smul (r : R) (φ : LocallyConstant S R) :
    evalBasis R S I b (r • φ) = smulHom R r (evalBasis R S I b φ) := by
  ext C x
  rw [evalBasis_app, smulHom_app, ModuleCat.hom_smul, LinearMap.smul_apply, evalBasis_app]
  rw [map_smul, Finsupp.sum_smul_index' (by intro i; simp)]
  rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_assoc]

lemma lc_sum_apply {α : Type*} (s : Finset α) (f : α → LocallyConstant S R) (x : S) :
    (∑ a ∈ s, f a) x = ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (f a x + ·) ih

/-- Component of `prodCone` at `X`. -/
noncomputable def prodConeApp (X : StructuredArrow S FintypeCat.toProfinite) :
    prodPt R I ⟶ (Condensed.finFree R).obj X.right :=
  letI := hasBiproduct_finFree R X.right
  biproduct.lift (fun t : X.right =>
    evalBasis R S I b (comapFinite S X.hom (indicator (R := R) X.right t))) ≫
    (finFreeIsoBiproduct R X.right).inv

lemma prodConeApp_comp_proj (X : StructuredArrow S FintypeCat.toProfinite) (t : X.right) :
    prodConeApp R S I b X ≫ finFreeProj R X.right t =
      evalBasis R S I b (comapFinite S X.hom (indicator (R := R) X.right t)) := by
  have := hasBiproduct_finFree R X.right
  dsimp only [prodConeApp, finFreeProj]
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact biproduct.lift_π _ t

/-- The cone with apex `prodPt R I` over the diagram defining `(profiniteSolid R).obj S`. -/
noncomputable def prodCone :
    Cone (StructuredArrow.proj S FintypeCat.toProfinite ⋙ Condensed.finFree R) where
  pt := prodPt R I
  π :=
    { app := fun X => prodConeApp R S I b X
      naturality := fun X Y u => by
        classical
        let _ : Fintype X.right := FintypeCat.fintype
        let _ : Fintype Y.right := FintypeCat.fintype
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Functor.comp_obj,
          Functor.comp_map, StructuredArrow.proj_obj, StructuredArrow.proj_map]
        rw [Category.id_comp]
        symm
        apply finFree_hom_ext R
        intro t₂
        rw [Category.assoc]
        change _ ≫ (Condensed.finFree R).map u.right ≫ finFreeProj R Y.right t₂ = _
        rw [finFree_map_comp_proj, Preadditive.comp_sum, prodConeApp_comp_proj]
        have hsum :
            ∑ t₁ : X.right,
              prodConeApp R S I b X ≫
              (if u.right t₁ = t₂ then finFreeProj R X.right t₁ else 0) =
            evalBasis R S I b
              (∑ t₁ : X.right, if u.right t₁ = t₂
                then comapFinite S X.hom (indicator (R := R) X.right t₁) else 0) := by
          rw [evalBasis_sum]
          refine Finset.sum_congr rfl (fun t₁ _ => ?_)
          split_ifs
          · exact prodConeApp_comp_proj R S I b X t₁
          · simp [evalBasis_zero]
        rw [hsum]
        congr 1
        ext s
        have hcomm : FintypeCat.toProfinite.map u.right (X.hom s) = Y.hom s :=
          ConcreteCategory.congr_hom u.w s
        rw [lc_sum_apply]
        simp only [comapFinite_apply]
        let x0 : X.right := X.hom s
        trans (if u.right x0 = t₂ then (1 : R) else 0)
        · rw [Finset.sum_eq_single x0]
          · split_ifs
            · change indicator (R := R) X.right x0 x0 = 1
              simp [indicator_apply]
            · rfl
          · intro t₁ _ hne
            split_ifs
            · change indicator (R := R) X.right t₁ x0 = 0
              simp [indicator_apply, Ne.symm hne]
            · rfl
          · intro h
            exact absurd (Finset.mem_univ _) h
        · exact congrArg (fun t => if t = t₂ then (1 : R) else 0) hcomm }

/-- Helper: given a cone `s` at `C : CompHaus.{0}ᵒᵖ` and `w : s.pt`, produce the unique
`R`-linear map `LocallyConstant S R →ₗ[R] (ptMod R).obj.obj C`. -/
lemma exists_unique_coneLinearMap (C : CompHaus.{0}ᵒᵖ)
    (s : Cone ((StructuredArrow.proj S FintypeCat.toProfinite ⋙ Condensed.finFree R) ⋙
      sheafToPresheaf (coherentTopology CompHaus.{0}) (ModuleCat.{1} R) ⋙
      (evaluation CompHaus.{0}ᵒᵖ (ModuleCat.{1} R)).obj C))
    (w : s.pt) :
    ∃! β : LocallyConstant S R →ₗ[R] (ptMod R).obj.obj C,
      ∀ (X : StructuredArrow S FintypeCat.toProfinite) (ψ : X.right → R),
        letI : Fintype X.right := FintypeCat.fintype
        β (comapFinite S X.hom ψ) =
          ∑ t : X.right, ψ t • (finFreeProj R X.right t).hom.app C (s.π.app X w) := by
  classical
  let α : ∀ X : StructuredArrow S FintypeCat.toProfinite,
      (X.right → R) →ₗ[R] (ptMod R).obj.obj C := fun X =>
    letI : Fintype X.right := FintypeCat.fintype
    { toFun := fun ψ => ∑ t : X.right, ψ t • (finFreeProj R X.right t).hom.app C (s.π.app X w)
      map_add' := fun ψ₁ ψ₂ => by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r ψ => by
        simp [mul_smul, Finset.smul_sum] }
  apply exists_unique_linearMap_of_compatible S α
  intro X Y u ψ
  let _ : Fintype X.right := FintypeCat.fintype
  let _ : Fintype Y.right := FintypeCat.fintype
  dsimp [α]
  have hs : ((Condensed.finFree R).map u.right).hom.app C (s.π.app X w) = s.π.app Y w := by
    have hnat := s.w u
    exact ConcreteCategory.congr_hom hnat w
  let evalF : CondensedMod.{0} R ⥤ ModuleCat.{1} R :=
    sheafToPresheaf (coherentTopology CompHaus.{0}) (ModuleCat.{1} R) ⋙
      (evaluation CompHaus.{0}ᵒᵖ (ModuleCat.{1} R)).obj C
  calc
    ∑ t₁ : X.right, ψ (u.right t₁) • (finFreeProj R X.right t₁).hom.app C (s.π.app X w)
        = ∑ t₂ : Y.right, ψ t₂ •
            ∑ t₁ : X.right, if u.right t₁ = t₂
              then (finFreeProj R X.right t₁).hom.app C (s.π.app X w) else 0 := by
          simp_rw [Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun t₁ _ => ?_)
          rw [Finset.sum_eq_single (u.right t₁)]
          · simp
          · intro t₂ _ hne
            simp [Ne.symm hne]
          · intro h
            exact absurd (Finset.mem_univ _) h
    _ = ∑ t₂ : Y.right, ψ t₂ •
          (finFreeProj R Y.right t₂).hom.app C
            (((Condensed.finFree R).map u.right).hom.app C (s.π.app X w)) := by
          refine Finset.sum_congr rfl (fun t₂ _ => ?_)
          congr 1
          have hmp := finFree_map_comp_proj R u.right t₂
          have hmp_app :
              (finFreeProj R Y.right t₂).hom.app C
                (((Condensed.finFree R).map u.right).hom.app C (s.π.app X w)) =
              (evalF.map (∑ t₁ : X.right, if u.right t₁ = t₂
                then finFreeProj R X.right t₁ else 0)) (s.π.app X w) := by
            rw [← hmp]; rfl
          rw [hmp_app, Functor.map_sum]
          change _ = (∑ t₁ : X.right,
            evalF.map (if u.right t₁ = t₂ then finFreeProj R X.right t₁ else 0)).hom
              (s.π.app X w)
          rw [ModuleCat.hom_sum, LinearMap.sum_apply]
          refine Finset.sum_congr rfl (fun t₁ _ => ?_)
          split_ifs
          · rfl
          · simp
    _ = ∑ t₂ : Y.right, ψ t₂ • (finFreeProj R Y.right t₂).hom.app C (s.π.app Y w) := by
          rw [hs]

/-- The cone `prodCone` is a limit cone in `CondensedMod.{0} R`. -/
noncomputable def prodConeIsLimit : IsLimit (prodCone R S I b) := by
  let Fsh := sheafToPresheaf (coherentTopology CompHaus.{0}) (ModuleCat.{1} R)
  have hpre : IsLimit (Fsh.mapCone (prodCone R S I b)) := by
    apply evaluationJointlyReflectsLimits
    intro C
    let evalF : CondensedMod.{0} R ⥤ ModuleCat.{1} R :=
      Fsh ⋙ (evaluation CompHaus.{0}ᵒᵖ (ModuleCat.{1} R)).obj C
    have hQ : IsLimit (evalF.mapCone (limit.cone (Discrete.functor (fun _ : I => ptMod R)))) :=
      isLimitOfPreserves evalF (limit.isLimit _)
    have hFin : ∀ T : FintypeCat.{0},
        IsLimit (evalF.mapCone (Fan.mk ((Condensed.finFree R).obj T) (finFreeProj R T))) := by
      intro T
      have := hasBiproduct_finFree R T
      have hbip : IsLimit (Fan.mk ((Condensed.finFree R).obj T) (finFreeProj R T)) := by
        refine IsLimit.ofIsoLimit (biproduct.isLimit (fun _ : T => ptMod R)) ?_
        refine Cone.ext (finFreeIsoBiproduct R T).symm (fun ⟨t⟩ => ?_)
        simp [finFreeProj]
      exact isLimitOfPreserves evalF hbip
    let βOf := fun (s : Cone ((StructuredArrow.proj S FintypeCat.toProfinite ⋙ Condensed.finFree R) ⋙
        Fsh ⋙ (evaluation CompHaus.{0}ᵒᵖ (ModuleCat.{1} R)).obj C)) (w : s.pt) =>
      (exists_unique_coneLinearMap R S C s w).choose
    have hβOf : ∀ s w (X : StructuredArrow S FintypeCat.toProfinite) (ψ : X.right → R),
        letI : Fintype X.right := FintypeCat.fintype
        βOf s w (comapFinite S X.hom ψ) =
          ∑ t : X.right, ψ t • (finFreeProj R X.right t).hom.app C (s.π.app X w) :=
      fun s w => (exists_unique_coneLinearMap R S C s w).choose_spec.1
    have hβUniq : ∀ s w (β' : LocallyConstant S R →ₗ[R] (ptMod R).obj.obj C),
        (∀ (X : StructuredArrow S FintypeCat.toProfinite) (ψ : X.right → R),
          letI : Fintype X.right := FintypeCat.fintype
          β' (comapFinite S X.hom ψ) =
            ∑ t : X.right, ψ t • (finFreeProj R X.right t).hom.app C (s.π.app X w)) →
        β' = βOf s w :=
      fun s w => (exists_unique_coneLinearMap R S C s w).choose_spec.2
    have hβ_add : ∀ s w₁ w₂, βOf s (w₁ + w₂) = βOf s w₁ + βOf s w₂ := by
      intro s w₁ w₂
      symm
      apply hβUniq s (w₁ + w₂)
      intro X ψ
      let _ : Fintype X.right := FintypeCat.fintype
      simp [hβOf, map_add, smul_add, Finset.sum_add_distrib]
    have hβ_smul : ∀ s (r : R) (w : s.pt), βOf s (r • w) = r • βOf s w := by
      intro s r w
      symm
      apply hβUniq s (r • w)
      intro X ψ
      let _ : Fintype X.right := FintypeCat.fintype
      simp [hβOf, map_smul, smul_comm r, Finset.smul_sum]
    let liftCone : ∀ s : Cone ((StructuredArrow.proj S FintypeCat.toProfinite ⋙ Condensed.finFree R) ⋙
        Fsh ⋙ (evaluation CompHaus.{0}ᵒᵖ (ModuleCat.{1} R)).obj C),
        Cone (Discrete.functor (fun _ : I => ptMod R) ⋙ evalF) := fun s =>
      Cone.mk s.pt (Discrete.natTrans (fun i =>
        ModuleCat.ofHom
          { toFun := fun w => βOf s w (b i.as)
            map_add' := fun w₁ w₂ => by simp [hβ_add]
            map_smul' := fun r w => by simp [hβ_smul] }))
    refine IsLimit.mk (fun s => hQ.lift (liftCone s)) (fun s X => ?_) (fun s m hm => ?_)
    · -- Prove `fac`.
      classical
      let _ : Fintype X.right := FintypeCat.fintype
      have := hasBiproduct_finFree R X.right
      apply (hFin X.right).hom_ext
      intro ⟨t⟩
      ext w
      have hproj :
          ((prodCone R S I b).π.app X) ≫ finFreeProj R X.right t =
            evalBasis R S I b (comapFinite S X.hom (indicator (R := R) X.right t)) :=
        prodConeApp_comp_proj R S I b X t
      have hproj_app :
          (finFreeProj R X.right t).hom.app C
            (((prodCone R S I b).π.app X).hom.app C (hQ.lift (liftCone s) w)) =
          (evalBasis R S I b (comapFinite S X.hom (indicator (R := R) X.right t))).hom.app C
            (hQ.lift (liftCone s) w) := by
        rw [← hproj]; rfl
      change (finFreeProj R X.right t).hom.app C
        (((prodCone R S I b).π.app X).hom.app C (hQ.lift (liftCone s) w)) =
        (finFreeProj R X.right t).hom.app C (s.π.app X w)
      rw [hproj_app, evalBasis_app]
      have hfac : ∀ i : I,
          (limit.π (Discrete.functor (fun _ : I => ptMod R)) ⟨i⟩).hom.app C
            (hQ.lift (liftCone s) w) = βOf s w (b i) :=
        fun i => ConcreteCategory.congr_hom (hQ.fac (liftCone s) ⟨i⟩) w
      simp_rw [hfac]
      have hlin :
          (b.repr (comapFinite S X.hom (indicator (R := R) X.right t))).sum
            (fun i r => r • βOf s w (b i)) =
          βOf s w (comapFinite S X.hom (indicator (R := R) X.right t)) := by
        rw [Finsupp.sum]
        have hrepr :
            ∑ i ∈ (b.repr (comapFinite S X.hom (indicator (R := R) X.right t))).support,
              (b.repr (comapFinite S X.hom (indicator (R := R) X.right t)) i) • b i =
            comapFinite S X.hom (indicator (R := R) X.right t) := by
          simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
            b.linearCombination_repr (comapFinite S X.hom (indicator (R := R) X.right t))
        conv_rhs => rw [← hrepr, map_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_smul]
      rw [hlin, hβOf]
      rw [Finset.sum_eq_single t]
      · simp [indicator_apply]
      · intro t' _ hne
        simp [indicator_apply, hne]
      · intro h
        exact absurd (Finset.mem_univ t) h
    · -- Prove `uniq`.
      classical
      apply hQ.uniq (liftCone s)
      intro ⟨i⟩
      ext w
      let x : (prodPt R I).obj.obj C := m w
      change (limit.π (Discrete.functor (fun _ : I => ptMod R)) ⟨i⟩).hom.app C x =
        βOf s w (b i)
      let β' : LocallyConstant S R →ₗ[R] (ptMod R).obj.obj C :=
        { toFun := fun φ => (evalBasis R S I b φ).hom.app C x
          map_add' := fun φ₁ φ₂ => by
            rw [evalBasis_add]; rfl
          map_smul' := fun r φ => by
            rw [evalBasis_smul]; rfl }
      have hβ'_eq : β' = βOf s w := by
        apply hβUniq s w
        intro X ψ
        let _ : Fintype X.right := FintypeCat.fintype
        have := hasBiproduct_finFree R X.right
        have hψ : comapFinite S X.hom ψ =
            ∑ t : X.right, ψ t • comapFinite S X.hom (indicator (R := R) X.right t) := by
          ext s'
          rw [lc_sum_apply]
          simp only [LocallyConstant.coe_smul, Pi.smul_apply, smul_eq_mul, comapFinite_apply]
          let x0 : X.right := X.hom s'
          change ψ x0 = ∑ t : X.right, ψ t * indicator (R := R) X.right t x0
          rw [Finset.sum_eq_single x0]
          · simp [indicator_apply]
          · intro t _ hne
            simp [indicator_apply, Ne.symm hne]
          · intro h
            exact absurd (Finset.mem_univ _) h
        rw [hψ, map_sum]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [map_smul]
        congr 1
        have hproj :
            ((prodCone R S I b).π.app X) ≫ finFreeProj R X.right t =
              evalBasis R S I b (comapFinite S X.hom (indicator (R := R) X.right t)) :=
          prodConeApp_comp_proj R S I b X t
        have h1 : (evalBasis R S I b (comapFinite S X.hom (indicator (R := R) X.right t))).hom.app C
            x =
            (finFreeProj R X.right t).hom.app C (((prodCone R S I b).π.app X).hom.app C x) := by
          rw [← hproj]; rfl
        have h2 : ((prodCone R S I b).π.app X).hom.app C x = s.π.app X w :=
          ConcreteCategory.congr_hom (hm X) w
        exact h1.trans (congrArg _ h2)
      have hbi : β' (b i) =
          (limit.π (Discrete.functor (fun _ : I => ptMod R)) ⟨i⟩).hom.app C x := by
        dsimp [β']
        rw [evalBasis_app, b.repr_self, Finsupp.sum_single_index (by simp)]
        simp
      rw [← hbi, hβ'_eq]
  -- Reflect `hpre` along the fully faithful functor `Fsh`.
  let ff := fullyFaithfulSheafToPresheaf (coherentTopology CompHaus.{0}) (ModuleCat.{1} R)
  refine IsLimit.mk
    (fun s => ff.preimage (hpre.lift (Fsh.mapCone s)))
    (fun s X => ff.map_injective (by
      change Fsh.map (ff.preimage (hpre.lift (Fsh.mapCone s))) ≫
        Fsh.map ((prodCone R S I b).π.app X) = Fsh.map (s.π.app X)
      rw [ff.map_preimage]
      exact hpre.fac (Fsh.mapCone s) X))
    (fun s m hm => ff.map_injective (by
      change Fsh.map m = Fsh.map (ff.preimage (hpre.lift (Fsh.mapCone s)))
      rw [ff.map_preimage]
      apply hpre.uniq (Fsh.mapCone s) (Fsh.map m)
      intro X
      exact congrArg Fsh.map (hm X)))

end MainProof

end SolidZProductModel

end

section

open scoped BigOperators
namespace SolidZCube

private theorem finite_neighborhood {I : Type*} (g : (I → Bool) → ℤ)
    (hg : Continuous g) (b : I → Bool) :
    ∃ K : Finset I, ∀ b' : I → Bool, (∀ i ∈ K, b' i = b i) → g b' = g b := by
  have ho : IsOpen (g ⁻¹' ({g b} : Set ℤ)) :=
    hg.isOpen_preimage _ (isOpen_discrete _)
  obtain ⟨K, U, hU, hs⟩ := isOpen_pi_iff.1 ho b (Set.mem_singleton _)
  refine ⟨K, fun b' hb => hs ?_⟩
  intro i hi
  rw [hb i hi]
  exact (hU i hi).2

private def mask {I : Type*} (a : I → ℤ) (b : I → Bool) : I → ℤ :=
  fun i => if b i = true then a i else 0

theorem finite_support {I : Type*} [DecidableEq I] (φ : (I → ℤ) →+ ℤ)
    (h : ∀ a : I → ℤ, Continuous (fun b : I → Bool =>
      φ (fun i => if b i = true then a i else 0))) :
    ∃ K : Finset I, ∀ a : I → ℤ, φ a = ∑ i ∈ K, φ (Pi.single i (a i)) := by
  obtain ⟨K, hK⟩ := finite_neighborhood (fun b => φ (mask (fun _ => 1) b))
    (h (fun _ => 1)) (fun _ => false)
  have hunit (i : I) (hi : i ∉ K) : φ (Pi.single i (1 : ℤ)) = 0 := by
    let b : I → Bool := fun j => decide (j = i)
    have hb : ∀ j ∈ K, b j = false := by
      intro j hj
      have hne : j ≠ i := by rintro rfl; exact hi hj
      simp [b, hne]
    have hsingle : mask (fun _ => 1) b = (Pi.single i (1 : ℤ) : I → ℤ) := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [mask, b]
      · simp [mask, b, hji]
    have hz : mask (fun _ : I => 1) (fun _ => false) = 0 := by rfl
    have he := hK b hb
    change φ (mask (fun _ => 1) b) = φ (mask (fun _ => 1) (fun _ => false)) at he
    simpa only [hsingle, hz, map_zero] using he
  have hoff (i : I) (hi : i ∉ K) (z : ℤ) : φ (Pi.single i z) = 0 := by
    have hmul : (Pi.single i z : I → ℤ) = z • (Pi.single i (1 : ℤ)) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [Pi.smul_apply]
      · simp [Pi.smul_apply, Pi.single_eq_of_ne hj]
    rw [hmul, map_zsmul, hunit i hi, Int.zsmul_eq_mul, Int.mul_zero]
  refine ⟨K, fun a => ?_⟩
  obtain ⟨J, hJ⟩ := finite_neighborhood (fun b => φ (mask a b)) (h a) (fun _ => true)
  let T := K ∪ J
  let b : I → Bool := fun j => decide (j ∈ T)
  have hb : ∀ j ∈ J, b j = true := by
    intro j hj
    exact decide_eq_true (Finset.mem_union_right K hj)
  have hm : mask a b = ∑ i ∈ T, Pi.single i (a i) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_pi_single]
    simp only [mask, b, decide_eq_true_eq]
  have hfull : mask a (fun _ => true) = a := by rfl
  calc
    φ a = φ (mask a b) := by simpa only [hfull] using (hJ b hb).symm
    _ = ∑ i ∈ T, φ (Pi.single i (a i)) := by rw [hm, map_sum]
    _ = ∑ i ∈ K, φ (Pi.single i (a i)) :=
      (Finset.sum_subset Finset.subset_union_left (fun i _ hi => hoff i hi _)).symm

end SolidZCube

end

section

namespace SolidZBasis

abbrev Ix (S : Profinite.{0}) : Type :=
  Module.Free.ChooseBasisIndex ℤ (LocallyConstant S ℤ)

noncomputable def basis (S : Profinite.{0}) :
    Module.Basis (Ix S) (ULift.{1} ℤ) (LocallyConstant S (ULift.{1} ℤ)) := by
  let e : ℤ ≃+* ULift.{1} ℤ := ULift.ringEquiv.symm
  let v : LocallyConstant S ℤ ≃+* LocallyConstant S (ULift.{1} ℤ) :=
    LocallyConstant.congrRightRingEquiv e
  let b : Module.Basis (Ix S) ℤ (LocallyConstant S (ULift.{1} ℤ)) :=
    (Module.Free.chooseBasis ℤ (LocallyConstant S ℤ)).map v.toAddEquiv.toIntLinearEquiv
  refine b.mapCoeffs e (fun c f => ?_)
  exact LocallyConstant.ext (fun s => rfl)

end SolidZBasis

end

section

open CategoryTheory CategoryTheory.Limits Opposite

namespace SolidZBase

noncomputable section

abbrev R := ULift.{1} ℤ
abbrev A := (Condensed.profiniteFree R).obj (Profinite.of PUnit)
abbrev LC := (CondensedMod.LocallyConstant.functor R).obj (ModuleCat.of R R)

private def pointDiscrete :
    (Profinite.of PUnit.{1}).toCondensed ≅ (Condensed.discrete (Type 1)).obj PUnit.{2} := by
  let P := profiniteToCompHaus.obj (Profinite.of PUnit.{1})
  let _ : Subsingleton P := inferInstanceAs (Subsingleton PUnit.{1})
  let e (T : CompHaus.{0}ᵒᵖ) : ULift.{1} (T.unop ⟶ P) ≃ LocallyConstant T.unop PUnit.{2} :=
    { toFun := fun _ => LocallyConstant.const _ PUnit.unit
      invFun := fun _ => ⟨CompHausLike.ofHom (Y := P) _ ⟨fun _ => PUnit.unit, continuous_const⟩⟩
      left_inv := fun f => ULift.ext (ConcreteCategory.hom_ext _ _ (fun _ => Subsingleton.elim _ _))
      right_inv := fun f => LocallyConstant.ext (fun _ => Subsingleton.elim _ _) }
  let j : (Profinite.of PUnit.{1}).toCondensed.obj ≅ (CondensedSet.LocallyConstant.functor.obj PUnit.{2}).obj :=
    NatIso.ofComponents (fun T => (e T).toIso) (fun _ => rfl)
  let j' : (Profinite.of PUnit.{1}).toCondensed ≅ CondensedSet.LocallyConstant.functor.obj PUnit.{2} :=
    (fullyFaithfulSheafToPresheaf _ _).preimageIso j
  exact j' ≪≫ CondensedSet.LocallyConstant.iso.app _

def ptIso : A ≅ LC := by
  let adj₁ := (Condensed.discreteUnderlyingAdj (Type 1)).comp (Condensed.freeForgetAdjunction R)
  let adj₂ := (ModuleCat.adj R).comp (Condensed.discreteUnderlyingAdj (ModuleCat R))
  let j : Condensed.discrete (Type 1) ⋙ Condensed.free R ≅ ModuleCat.free R ⋙ Condensed.discrete (ModuleCat R) :=
    adj₁.leftAdjointUniq adj₂
  let rankOne : (ModuleCat.free R).obj PUnit.{2} ≅ ModuleCat.of R R :=
    (Finsupp.uniqueLinearEquiv R R (PUnit.unit : PUnit.{2})).toModuleIso
  exact (Condensed.free R).mapIso pointDiscrete ≪≫ j.app PUnit.{2} ≪≫
    (Condensed.discrete (ModuleCat R)).mapIso rankOne ≪≫
    ((CondensedMod.LocallyConstant.functorIsoDiscrete R).app (ModuleCat.of R R)).symm

private def freePoints (S : Profinite.{0}) (M : CondensedMod.{0} R) :
    ((Condensed.profiniteFree R).obj S ⟶ M) ≃ M.obj.obj (op (profiniteToCompHaus.obj S)) :=
  ((Condensed.freeForgetAdjunction R).homEquiv S.toCondensed M).trans
    (coherentTopology CompHaus).uliftYonedaEquiv

private def lcPoints (S : Profinite.{0}) :
    ((Condensed.profiniteFree R).obj S ⟶ A) ≃ LocallyConstant S R :=
  (Iso.homCongr (Iso.refl _) ptIso).trans (freePoints S LC)

private theorem lcPoints_pre {S T : Profinite.{0}} (q : S ⟶ T) (h : (Condensed.profiniteFree R).obj T ⟶ A) :
    lcPoints S ((Condensed.profiniteFree R).map q ≫ h) = (lcPoints T h).comap q.hom.hom := by
  let adj := Condensed.freeForgetAdjunction R
  let m := h ≫ ptIso.hom
  have h₁ := adj.homEquiv_naturality_left (X' := S.toCondensed) (X := T.toCondensed)
    (Y := LC) (profiniteToCondensed.map q) m
  have h₂ := congrArg (fun z : S.toCondensed ⟶ (Condensed.forget R).obj LC =>
    (coherentTopology CompHaus).uliftYonedaEquiv z) h₁
  have h₃ := (coherentTopology CompHaus).uliftYonedaEquiv_naturality
    (adj.homEquiv T.toCondensed LC m) (profiniteToCompHaus.map q)
  change freePoints S LC (𝟙 _ ≫ (((Condensed.profiniteFree R).map q ≫ h) ≫ ptIso.hom)) = _
  simp only [Category.id_comp, Category.assoc]
  exact h₂.trans h₃.symm

def stage {S : Profinite.{0}} {T : FintypeCat.{0}} (q : S ⟶ FintypeCat.toProfinite.obj T) :
    (Condensed.profiniteSolid R).obj S ⟶ (Condensed.finFree R).obj T :=
  (Condensed.profiniteSolid R).map q ≫ (Condensed.profiniteSolidCounit R).app T

theorem solid_comp_stage {S : Profinite.{0}} {T : FintypeCat.{0}} (q : S ⟶ FintypeCat.toProfinite.obj T) :
    (Condensed.profiniteSolidification R).app S ≫ stage q = (Condensed.profiniteFree R).map q := by
  unfold stage
  rw [← Category.assoc, ← (Condensed.profiniteSolidification R).naturality q, Category.assoc]
  simp [Condensed.profiniteSolidification]

theorem surj (S : Profinite.{0}) :
    Function.Surjective (fun h : (Condensed.profiniteSolid R).obj S ⟶ A =>
      (Condensed.profiniteSolidification R).app S ≫ h) := by
  intro g
  obtain ⟨j, f, hf⟩ := Profinite.exists_locallyConstant S.asLimitCone S.asLimit (lcPoints S g)
  let T := S.fintypeDiagram.obj j
  let q : S ⟶ FintypeCat.toProfinite.obj T := S.asLimitCone.π.app j
  let h : (Condensed.finFree R).obj T ⟶ A := (lcPoints (FintypeCat.toProfinite.obj T)).symm f
  refine ⟨stage q ≫ h, ?_⟩
  change (Condensed.profiniteSolidification R).app S ≫ stage q ≫ h = g
  rw [← Category.assoc, solid_comp_stage q]
  apply (lcPoints S).injective
  rw [lcPoints_pre]
  exact (congrArg (LocallyConstant.comap q.hom.hom)
    ((lcPoints (FintypeCat.toProfinite.obj T)).apply_symm_apply f)).trans hf.symm

theorem free_epi {S : Profinite.{0}} {T : FintypeCat.{0}} (q : S ⟶ FintypeCat.toProfinite.obj T)
    (hq : Function.Surjective q) : Epi ((Condensed.profiniteFree R).map q) := by
  let Y := FintypeCat.toProfinite.obj T
  let _ : DiscreteTopology Y := ⟨rfl⟩
  let back : Y ⟶ S := CompHausLike.ofHom (X := Y) (Y := S) _
    ⟨Function.surjInv hq, continuous_of_discreteTopology⟩
  have hb : back ≫ q = 𝟙 Y := by
    apply ConcreteCategory.hom_ext
    intro y
    exact Function.surjInv_eq hq y
  have hb' : (Condensed.profiniteFree R).map back ≫ (Condensed.profiniteFree R).map q = 𝟙 _ :=
    (Functor.map_comp _ _ _).symm.trans ((congrArg (Condensed.profiniteFree R).map hb).trans
      ((Condensed.profiniteFree R).map_id _))
  exact ⟨fun {Z} u v huv => by
    simpa only [← Category.assoc, hb', Category.id_comp] using
      congrArg (fun k => (Condensed.profiniteFree R).map back ≫ k) huv⟩

end
end SolidZBase

end

section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped BigOperators

noncomputable section
namespace SolidZDual

abbrev R := ULift.{1} ℤ
abbrev LC : CondensedMod.{0} R :=
  (CondensedMod.LocallyConstant.functor R).obj (ModuleCat.of R R)
abbrev D (A : CondensedMod.{0} R) (I : Type) := Discrete.functor (fun _ : I => A)
abbrev P (A : CondensedMod.{0} R) (I : Type) := limit (D A I)
abbrev proj {A : CondensedMod.{0} R} {I : Type} (i : I) : P A I ⟶ A :=
  limit.π (D A I) ⟨i⟩
abbrev sect (B : CondensedMod.{0} R) (S : CompHaus.{0}) := B.obj.obj (op S)
abbrev ev (S : CompHaus.{0}) : CondensedMod.{0} R ⥤ ModuleCat.{1} R :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op S)
abbrev app {B C : CondensedMod.{0} R} (f : B ⟶ C) (S : CompHaus.{0}) :
    sect B S ⟶ sect C S := f.hom.app (op S)

variable {A : CondensedMod.{0} R} {I : Type}

def rawCoords (S : CompHaus.{0}) (x : sect (P A I) S) (i : I) : sect A S :=
  app (proj i) S x

theorem raw_bijective (S : CompHaus.{0}) :
    Function.Bijective (rawCoords (A := A) (I := I) S) := by
  let E := ev S ⋙ forget (ModuleCat R)
  let t := isLimitOfPreserves E (limit.isLimit (D A I))
  let w := Types.isLimitEquivSections t
  constructor
  · intro x y h
    apply w.injective
    apply Subtype.ext
    funext j
    exact congrFun h j.as
  · intro a
    let v : ((D A I) ⋙ E).sections := ⟨fun j => a j.as, by
      intro j k f
      obtain rfl : j = k := Discrete.ext (Discrete.eq_of_hom f)
      have hf : f = 𝟙 j := Subsingleton.elim _ _
      simp [hf]⟩
    refine ⟨w.symm v, ?_⟩
    funext i
    exact Types.isLimitEquivSections_symm_apply t v ⟨i⟩

def coords (e : A ≅ LC) (S : CompHaus.{0}) (x : sect (P A I) S) (i : I) :
    LocallyConstant S R := app e.hom S (rawCoords S x i)

theorem coords_surj (e : A ≅ LC) (S : CompHaus.{0}) :
    Function.Surjective (coords (I := I) e S) := by
  intro a
  obtain ⟨x, hx⟩ := (raw_bijective (A := A) (I := I) S).surjective
    (fun i => app e.inv S (a i))
  refine ⟨x, ?_⟩
  funext i
  dsimp only [coords]
  rw [congrFun hx i]
  exact ConcreteCategory.congr_hom ((ev S).mapIso e).inv_hom_id (a i)

abbrev One := CompHaus.of PUnit.{1}

def readLC {B : CondensedMod.{0} R} (f : B ⟶ LC) (S : CompHaus.{0}) (x : sect B S) :
    LocallyConstant S R := app f S x

def intEval (B : CondensedMod.{0} R) (f : B ⟶ LC) (x : sect B One) : ℤ :=
  ((readLC f One x) PUnit.unit).down

def intEvalHom {B : CondensedMod.{0} R} (f : B ⟶ LC) : sect B One →+ ℤ where
  toFun := intEval B f
  map_zero' := congrArg (fun t : LocallyConstant One R => (t PUnit.unit).down) (app f One).hom.map_zero
  map_add' x y := congrArg (fun t : LocallyConstant One R => (t PUnit.unit).down) ((app f One).hom.map_add x y)

def pointCoords (e : A ≅ LC) : sect (P A I) One →+ (I → ℤ) :=
  AddMonoidHom.pi (fun i => intEvalHom (proj i ≫ e.hom))

theorem point_bijective (e : A ≅ LC) : Function.Bijective (pointCoords (I := I) e) := by
  constructor
  · intro x y h
    apply (raw_bijective One).injective
    funext i
    apply ((ev One).mapIso e).toLinearEquiv.injective
    apply LocallyConstant.ext
    intro s
    cases s
    apply ULift.ext
    exact congrFun h i
  · intro a
    obtain ⟨x, hx⟩ := coords_surj e One (fun i => LocallyConstant.const One (ULift.up (a i)))
    refine ⟨x, ?_⟩
    funext i
    exact congrArg (fun f : LocallyConstant One R => (f PUnit.unit).down) (congrFun hx i)

def pEquiv (e : A ≅ LC) : sect (P A I) One ≃+ (I → ℤ) :=
  AddEquiv.ofBijective (pointCoords e) (point_bijective e)

def phi (e : A ≅ LC) (u : P A I ⟶ A) : (I → ℤ) →+ ℤ :=
  (intEvalHom (u ≫ e.hom)).comp (pEquiv e).symm.toAddMonoidHom

theorem phi_point (e : A ≅ LC) (u : P A I ⟶ A) (x : sect (P A I) One) :
    phi e u (pointCoords e x) = intEval _ (u ≫ e.hom) x := by
  change intEval _ (u ≫ e.hom) ((pEquiv e).symm ((pEquiv e) x)) = _
  rw [AddEquiv.symm_apply_apply]


def restrict (B : CondensedMod.{0} R) {S : CompHaus.{0}} (s : S) (x : sect B S) :
    sect B One := B.obj.map (CompHausLike.const One s).op x

theorem intEval_restrict {B : CondensedMod.{0} R} (f : B ⟶ LC) {S : CompHaus.{0}}
    (s : S) (x : sect B S) :
    intEval B f (restrict B s x) = (readLC f S x s).down := by
  have h := ConcreteCategory.congr_hom (f.hom.naturality (CompHausLike.const One s).op) x
  exact congrArg (fun t : LocallyConstant One R => (t PUnit.unit).down) h

theorem phi_section (e : A ≅ LC) (u : P A I ⟶ A) (S : CompHaus.{0})
    (x : sect (P A I) S) (s : S) :
    phi e u (fun i => ((coords e S x i) s).down) =
      (readLC (u ≫ e.hom) S x s).down := by
  let z := restrict (P A I) s x
  have hz : pointCoords e z = fun i => ((coords e S x i) s).down := by
    funext i
    exact intEval_restrict (proj i ≫ e.hom) s x
  rw [← hz, phi_point]
  exact intEval_restrict (u ≫ e.hom) s x

def masks (a : I → ℤ) (i : I) : LocallyConstant (I → Bool) R :=
  (⟨fun b => b i, (IsLocallyConstant.iff_continuous _).mpr (continuous_apply i)⟩ :
    LocallyConstant (I → Bool) Bool).map (fun b => ULift.up (if b = true then a i else 0))

theorem phi_continuous (e : A ≅ LC) (u : P A I ⟶ A) (a : I → ℤ) :
    Continuous (fun b : I → Bool => phi e u (fun i => if b i = true then a i else 0)) := by
  let S := CompHaus.of (I → Bool)
  obtain ⟨x, hx⟩ := coords_surj e S (masks a)
  let f : LocallyConstant S R := app (u ≫ e.hom) S x
  have hf : Continuous (fun b : I → Bool => (f b).down) :=
    (f.map ULift.down).continuous
  apply hf.congr
  intro b
  have hh := phi_section e u S x b
  rw [hx] at hh
  exact hh.symm

theorem lc_hom_ext {B : CondensedMod.{0} R} {f g : B ⟶ LC}
    (h : ∀ x : sect B One, intEval B f x = intEval B g x) : f = g := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext S
  apply ConcreteCategory.hom_ext
  intro x
  apply LocallyConstant.ext
  intro s
  apply ULift.ext
  exact (intEval_restrict f s x).symm.trans
    ((h (restrict B s x)).trans (intEval_restrict g s x))

def inc [DecidableEq I] (i : I) : A ⟶ P A I :=
  Limits.Pi.lift (f := fun _ : I => A) (fun j => if j = i then 𝟙 A else 0)

theorem inc_proj [DecidableEq I] (i j : I) :
    inc (A := A) i ≫ proj j = if j = i then 𝟙 A else 0 :=
  Limits.Pi.lift_comp_π _ _

theorem point_inc [DecidableEq I] (e : A ≅ LC) (i : I) (x : sect (P A I) One) :
    pointCoords e (app (proj i ≫ inc i) One x) = Pi.single i (pointCoords e x i) := by
  funext j
  change intEval _ ((proj i ≫ inc i) ≫ proj j ≫ e.hom) x = _
  by_cases hj : j = i
  · subst j
    simp [← Category.assoc, Category.assoc (proj i) (inc i), inc_proj]
    rfl
  · simp [← Category.assoc, Category.assoc (proj i) (inc i), inc_proj, hj, intEval]
    rfl

def atPointHom {B : CondensedMod.{0} R} (e : A ≅ LC) (x : sect B One) :
    (B ⟶ A) →+ ℤ where
  toFun f := intEval B (f ≫ e.hom) x
  map_zero' := by
    simp [intEval]
    rfl
  map_add' f g := by
    change intEvalHom e.hom ((ev One).map (f + g) x) = _ + _
    rw [Functor.map_add]
    change intEvalHom e.hom (app f One x + app g One x) = _
    rw [map_add]
    rfl

theorem finiteCoordinates (A : CondensedMod.{0} R) (e : A ≅ LC) (I : Type)
    (u : P A I ⟶ A) :
    ∃ K : Finset I, ∃ v : I → (A ⟶ A), u = ∑ i ∈ K, proj i ≫ v i := by
  classical
  obtain ⟨K, hK⟩ := SolidZCube.finite_support (phi e u) (phi_continuous e u)
  refine ⟨K, fun i => inc i ≫ u, ?_⟩
  apply (cancel_mono e.hom).1
  apply lc_hom_ext
  intro x
  change atPointHom e x u = atPointHom e x (∑ i ∈ K, proj i ≫ inc i ≫ u)
  rw [map_sum]
  change intEval _ (u ≫ e.hom) x = _
  rw [← phi_point, hK]
  apply Finset.sum_congr rfl
  intro i _
  rw [← point_inc, phi_point]
  rfl

end SolidZDual

end

section

open CategoryTheory CategoryTheory.Limits

namespace SolidCapture

theorem localFactor {R : Type 1} (S : Profinite.{0}) {I : Type}
    (φ : I → LocallyConstant S R) (K : Finset I) :
    ∃ (T : FintypeCat.{0}) (q : S ⟶ FintypeCat.toProfinite.obj T),
      Function.Surjective q ∧ ∀ i ∈ K, ∃ v : T → R, ∀ s : S, v (q s) = φ i s := by
  classical
  let Q : DiscreteQuotient S := K.inf (fun i => (φ i).discreteQuotient)
  let T := S.fintypeDiagram.obj Q
  let q : S ⟶ FintypeCat.toProfinite.obj T := S.asLimitCone.π.app Q
  refine ⟨T, q, Q.proj_surjective, ?_⟩
  intro i hi
  have hle : Q ≤ (φ i).discreteQuotient := Finset.inf_le hi
  refine ⟨fun t => (φ i).lift (DiscreteQuotient.ofLE hle t), ?_⟩
  intro s
  change (φ i).lift (DiscreteQuotient.ofLE hle (Q.proj s)) = φ i s
  rw [DiscreteQuotient.ofLE_proj]
  rfl



open SolidZProductModel

variable (R : Type 1) [CommRing R] (S : Profinite.{0}) (I : Type)
  (b : Module.Basis I R (LocallyConstant S R))

private theorem compSmul {A B C : CondensedMod.{0} R}
    (f : A ⟶ B) (r : R) (g : B ⟶ C) :
    f ≫ smulHom R r g = smulHom R r (f ≫ g) := by
  ext V x
  rfl

private theorem evalCoordinate (i : I) :
    evalBasis R S I b (b i) =
      limit.π (Discrete.functor (fun _ : I => ptMod R)) ⟨i⟩ := by
  ext V x
  rw [evalBasis_app, b.repr_self, Finsupp.sum_single_index (by simp)]
  simp

private theorem expandAt (X : StructuredArrow S FintypeCat.toProfinite) (v : X.right → R) :
    letI : Fintype X.right := FintypeCat.fintype
    evalBasis R S I b (comapFinite S X.hom v) =
      prodConeApp R S I b X ≫ ∑ t : X.right, smulHom R (v t) (finFreeProj R X.right t) := by
  classical
  let _ : Fintype X.right := FintypeCat.fintype
  have hexp : comapFinite S X.hom v =
      ∑ t : X.right, v t • comapFinite S X.hom (indicator (R := R) X.right t) := by
    ext s
    rw [lc_sum_apply]
    simp only [LocallyConstant.coe_smul, Pi.smul_apply, smul_eq_mul, comapFinite_apply]
    let z : X.right := X.hom s
    change v z = ∑ t : X.right, v t * indicator (R := R) X.right t z
    rw [Finset.sum_eq_single z]
    · simp [indicator_apply]
    · intro t _ hne
      simp [indicator_apply, Ne.symm hne]
    · exact fun h => (h (Finset.mem_univ z)).elim
  rw [hexp, evalBasis_sum, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [evalBasis_smul, compSmul, prodConeApp_comp_proj]

theorem capture (K : Finset I) :
    ∃ (T : FintypeCat.{0}) (q : S ⟶ FintypeCat.toProfinite.obj T),
      Function.Surjective q ∧ ∀ i ∈ K, ∃ v : (Condensed.finFree R).obj T ⟶ ptMod R,
        prodConeApp R S I b (StructuredArrow.mk q) ≫ v =
          limit.π (Discrete.functor (fun _ : I => ptMod R)) ⟨i⟩ := by
  classical
  obtain ⟨T, q, hq, h⟩ := localFactor S b K
  refine ⟨T, q, hq, ?_⟩
  intro i hi
  obtain ⟨v, hv⟩ := h i hi
  have hp : comapFinite S q v = b i := by
    ext s
    exact hv s
  let _ : Fintype T := FintypeCat.fintype
  refine ⟨∑ t : T, smulHom R (v t) (finFreeProj R T t), ?_⟩
  exact (expandAt R S I b (StructuredArrow.mk q) v).symm.trans
    ((congrArg (evalBasis R S I b) hp).trans (evalCoordinate R S I b i))

theorem captureSum {B : CondensedMod.{0} R} (K : Finset I) (v : I → (ptMod R ⟶ B)) :
    ∃ (T : FintypeCat.{0}) (q : S ⟶ FintypeCat.toProfinite.obj T),
      Function.Surjective q ∧ ∃ w : (Condensed.finFree R).obj T ⟶ B,
        prodConeApp R S I b (StructuredArrow.mk q) ≫ w =
          ∑ i ∈ K, limit.π (Discrete.functor (fun _ : I => ptMod R)) ⟨i⟩ ≫ v i := by
  classical
  obtain ⟨T, q, hq, h⟩ := capture R S I b K
  let w (i : I) : (Condensed.finFree R).obj T ⟶ B :=
    if hi : i ∈ K then (h i hi).choose ≫ v i else 0
  refine ⟨T, q, hq, ∑ i ∈ K, w i, ?_⟩
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  simp only [w, dite_eq_left hi]
  rw [← Category.assoc, (h i hi).choose_spec]

end SolidCapture

end

section

open CategoryTheory CategoryTheory.Limits
open SolidZProductModel

namespace SolidZConclusion

open SolidZBase

theorem zero_of_restriction (S : Profinite.{0}) (d : (Condensed.profiniteSolid R).obj S ⟶ A)
    (hd : (Condensed.profiniteSolidification R).app S ≫ d = 0) : d = 0 := by
  classical
  let I := SolidZBasis.Ix S
  let b := SolidZBasis.basis S
  let h₁ := Condensed.profiniteSolidIsPointwiseRightKanExtension R S
  let h₂ := prodConeIsLimit R S I b
  let j : (Condensed.profiniteSolid R).obj S ≅ prodPt R I := h₁.conePointUniqueUpToIso h₂
  let u := j.inv ≫ d
  obtain ⟨K, v, hu⟩ := SolidZDual.finiteCoordinates A ptIso I u
  obtain ⟨T, q, hq, w, hw⟩ := SolidCapture.captureSum R S I b K v
  have hproj : j.hom ≫ prodConeApp R S I b (StructuredArrow.mk q) = stage q :=
    h₁.conePointUniqueUpToIso_hom_comp h₂ (StructuredArrow.mk q)
  have hd' : stage q ≫ w = d := by
    calc
      stage q ≫ w = j.hom ≫ prodConeApp R S I b (StructuredArrow.mk q) ≫ w := by
        rw [← Category.assoc, hproj]
      _ = j.hom ≫ u := congrArg (fun k => j.hom ≫ k) (hw.trans hu.symm)
      _ = d := j.hom_inv_id_assoc d
  have hv : (Condensed.profiniteFree R).map q ≫ w = 0 := by
    rw [← solid_comp_stage q, Category.assoc, hd', hd]
  let _ : Epi ((Condensed.profiniteFree R).map q) := free_epi q hq
  have hz : w = 0 := by
    apply (cancel_epi ((Condensed.profiniteFree R).map q)).1
    rw [hv, comp_zero]
  rw [← hd', hz, comp_zero]

end SolidZConclusion

theorem Conjectures.Goldbach.GasMathlibSolidIntBase : (CondensedMod.IsSolid (ULift.{1} ℤ) ((Condensed.profiniteFree (ULift.{1} ℤ)).obj (Profinite.of PUnit))) := by
  constructor
  intro S
  apply (isIso_iff_bijective _).mpr
  refine ⟨?_, SolidZBase.surj S⟩
  change Function.Injective (fun f : (Condensed.profiniteSolid SolidZBase.R).obj S ⟶ SolidZBase.A =>
    (Condensed.profiniteSolidification SolidZBase.R).app S ≫ f)
  intro a b hab
  change (Condensed.profiniteSolidification SolidZBase.R).app S ≫ a =
    (Condensed.profiniteSolidification SolidZBase.R).app S ≫ b at hab
  apply sub_eq_zero.mp
  apply SolidZConclusion.zero_of_restriction
  rw [Preadditive.comp_sub, hab, sub_self]

end
