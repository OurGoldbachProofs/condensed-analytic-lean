import Mathlib

open CategoryTheory Limits

namespace GasProfiniteSolidIsProdAux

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

end GasProfiniteSolidIsProdAux

theorem Conjectures.Goldbach.GasProfiniteSolidIsProd : (∀ (R : Type 1) [CommRing R] (S : Profinite.{0}) (I : Type), Module.Basis I R (LocallyConstant S R) → Nonempty (CategoryTheory.Iso ((Condensed.profiniteSolid R).obj S) (CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor (fun _ : I => (Condensed.profiniteFree R).obj (Profinite.of PUnit)))))) := by
  intro R _ S I b
  exact ⟨IsLimit.conePointUniqueUpToIso
    (Condensed.profiniteSolidIsPointwiseRightKanExtension R S)
    (GasProfiniteSolidIsProdAux.prodConeIsLimit R S I b)⟩
