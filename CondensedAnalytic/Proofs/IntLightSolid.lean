import CondensedAnalytic.LightSolid
import CondensedAnalytic.Wave2Interfaces
import Mathlib.Condensed.Discrete.Module
import Mathlib.Condensed.Light.InternallyProjective
import Mathlib.Topology.Compactness.Compact

/-!
# Self-Conquered Boss 1: Discrete `ℤ` is Light Solid (`CondensedAnalytic.Proofs.IntLightSolid`)

Direct, zero-`sorry`, pure-Mathlib Lean 4.36.0 proof of Clausen–Scholze *Analytic Stacks*
Lecture 5's fundamental theorem:
> The discrete integers `ℤ = 𝟙_ LightCondAb` form a light solid abelian group, i.e.,
> `(MonoidalClosed.pre (1 - shiftP)).app (𝟙_ LightCondAb)` is an isomorphism in `LightCondAb`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace CondensedAnalytic.Proofs

open CategoryTheory Limits MonoidalCategory MonoidalClosed Functor Functor.Monoidal Opposite

section UniformTailAndBijection

/-- Compactness tube lemma on `S × (ℕ∪{∞})`: any locally constant map `S × (ℕ∪{∞}) → ℤ`
vanishing on `S × {∞}` vanishes uniformly for all `n ≥ N` and all `s : S`. -/
theorem locallyConstant_natUnionInfty_uniform_tail
    {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (f : LocallyConstant (S × LightProfinite.NatUnionInfty) ℤ)
    (hinf : ∀ s : S, f (s, OnePoint.infty) = 0) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ s : S, f (s, OnePoint.some n) = 0 := by
  have hopen : IsOpen (f ⁻¹' ({0} : Set ℤ)) := f.isLocallyConstant.isOpen_fiber 0
  have hsub : (Set.univ : Set S) ×ˢ ({OnePoint.infty} : Set LightProfinite.NatUnionInfty) ⊆
      f ⁻¹' ({0} : Set ℤ) := by
    rintro ⟨s, x⟩ ⟨_, hx⟩
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    simpa using hinf s
  obtain ⟨V, U, _, hUopen, hVsub, hUsub, hVU⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hopen hsub
  have hUmem : U ∈ nhds (OnePoint.infty : LightProfinite.NatUnionInfty) :=
    hUopen.mem_nhds (hUsub (Set.mem_singleton _))
  rw [OnePoint.nhds_infty_eq] at hUmem
  have hmap : OnePoint.some ⁻¹' U ∈ Filter.coclosedCompact ℕ :=
    Filter.mem_map.mp (Filter.mem_sup.mp hUmem).1
  rw [Filter.coclosedCompact_eq_cocompact] at hmap
  obtain ⟨K, hKcomp, hKsub⟩ := Filter.mem_cocompact.mp hmap
  have hKfin : K.Finite := hKcomp.finite_of_discrete
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ∈ K, n < N := by
    refine ⟨hKfin.toFinset.sup id + 1, fun n hn => ?_⟩
    have hle : n ≤ hKfin.toFinset.sup id :=
      Finset.le_sup (f := id) (hKfin.mem_toFinset.mpr hn)
    omega
  refine ⟨N, fun n hn s => ?_⟩
  have hnotK : n ∉ K := fun hmem => by
    have := hN n hmem
    omega
  have hnU : (OnePoint.some n : LightProfinite.NatUnionInfty) ∈ U := hKsub hnotK
  have hsV : s ∈ V := hVsub (Set.mem_univ s)
  have hmem0 : (s, OnePoint.some n) ∈ f ⁻¹' ({0} : Set ℤ) := hVU ⟨hsV, hnU⟩
  simpa using hmem0

/-- Explicit finite-tail-sum inverse to `f ↦ f - f ∘ (id × shift)` on `S × (ℕ∪{∞})`. -/
noncomputable def tailSumLocallyConstant
    {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (g : LocallyConstant (S × LightProfinite.NatUnionInfty) ℤ)
    (hinf : ∀ s : S, g (s, OnePoint.infty) = 0) :
    LocallyConstant (S × LightProfinite.NatUnionInfty) ℤ := by
  classical
  let N : ℕ := (locallyConstant_natUnionInfty_uniform_tail g hinf).choose
  let F : S × LightProfinite.NatUnionInfty → ℤ := fun p =>
    match p.2 with
    | OnePoint.infty => 0
    | OnePoint.some n => ∑ k ∈ Finset.Ico n N, g (p.1, OnePoint.some k)
  refine ⟨F, ?_⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨s, x⟩
  induction x using OnePoint.rec with
  | infty =>
    let U : Set LightProfinite.NatUnionInfty := OnePoint.some '' {n : ℕ | n < N}
    have hUclosed : IsClosed U := ((Set.finite_lt_nat N).image OnePoint.some).isClosed
    have hopen : IsOpen ((Set.univ : Set S) ×ˢ Uᶜ) := isOpen_univ.prod hUclosed.isOpen_compl
    have hmem : (s, OnePoint.infty) ∈ (Set.univ : Set S) ×ˢ Uᶜ := by
      refine ⟨Set.mem_univ s, ?_⟩
      rintro ⟨n, _, hEq⟩
      cases hEq
    refine Filter.eventually_of_mem (hopen.mem_nhds hmem) ?_
    rintro ⟨t, y⟩ ⟨_, hy⟩
    induction y using OnePoint.rec with
    | infty => rfl
    | coe m =>
      have hm : N ≤ m := by
        by_contra hlt
        push Not at hlt
        exact hy ⟨m, hlt, rfl⟩
      simp [F, Finset.Ico_eq_empty (not_lt.mpr hm)]
  | coe n =>
    have hslice : ∀ k : ℕ, IsLocallyConstant (fun t : S => g (t, OnePoint.some k)) := by
      intro k
      exact g.isLocallyConstant.comp_continuous (continuous_id.prodMk continuous_const)
    have hfin_ev : ∀ᶠ t in nhds s,
        ∀ k ∈ Finset.Ico n N, g (t, OnePoint.some k) = g (s, OnePoint.some k) := by
      rw [Filter.eventually_all_finset]
      intro k _
      have hk := hslice k
      rw [IsLocallyConstant.iff_eventually_eq] at hk
      exact hk s
    obtain ⟨W, hWmem, hWeq⟩ := Filter.eventually_iff_exists_mem.mp hfin_ev
    have hsing : IsOpen ({OnePoint.some n} : Set LightProfinite.NatUnionInfty) := by
      simpa [Set.image_singleton] using
        OnePoint.isOpenEmbedding_coe.isOpenMap {n} (isOpen_discrete _)
    have hprodmem : W ×ˢ ({OnePoint.some n} : Set LightProfinite.NatUnionInfty) ∈
        nhds (s, OnePoint.some n) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod hWmem (hsing.mem_nhds rfl)
    refine Filter.eventually_of_mem hprodmem ?_
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    simp only [Set.mem_singleton_iff] at hy
    subst hy
    simp only [F]
    exact Finset.sum_congr rfl fun k hk => hWeq t ht k hk

/-- Continuous product shift `(s, x) ↦ (s, shift x)` on `S × (ℕ∪{∞})`. -/
def shiftProdContMap (S : Type*) [TopologicalSpace S] :
    C(S × LightProfinite.NatUnionInfty, S × LightProfinite.NatUnionInfty) :=
  ⟨fun p => (p.1, natUnionInftyShiftFun p.2),
   continuous_fst.prodMk (continuous_natUnionInftyShiftFun.comp continuous_snd)⟩

/-- Concrete core of Clausen–Scholze Lecture 5: on locally constant maps `S × (ℕ∪{∞}) → ℤ`
vanishing on `S × {∞}`, `f ↦ f - f ∘ (id × shift)` is bijective. -/
theorem locallyConstant_shift_diff_bijective
    {S : Type*} [TopologicalSpace S] [CompactSpace S] :
    let V := { f : LocallyConstant (S × LightProfinite.NatUnionInfty) ℤ //
      ∀ s : S, f (s, OnePoint.infty) = 0 }
    let Δ : V → V := fun f =>
      ⟨f.1 - LocallyConstant.comap (shiftProdContMap S) f.1, fun s => by
        change f.1 (s, OnePoint.infty) - f.1 (s, natUnionInftyShiftFun OnePoint.infty) = 0
        change f.1 (s, OnePoint.infty) - f.1 (s, OnePoint.infty) = 0
        exact sub_self _⟩
    Function.Bijective Δ := by
  intro V Δ
  constructor
  · intro f₁ f₂ hEq
    have hdiff_zero : ∀ p, (f₁.1 - f₂.1) p = (f₁.1 - f₂.1) (shiftProdContMap S p) := by
      intro p
      have hp := congrArg (fun v : V => v.1 p) hEq
      simp only [Δ, LocallyConstant.coe_sub, Pi.sub_apply, LocallyConstant.coe_comap,
        Function.comp_apply] at hp
      change f₁.1 p - f₂.1 p = f₁.1 (shiftProdContMap S p) - f₂.1 (shiftProdContMap S p)
      linarith
    obtain ⟨N, hN⟩ := locallyConstant_natUnionInfty_uniform_tail (f₁.1 - f₂.1) (fun s => by
      change f₁.1 (s, OnePoint.infty) - f₂.1 (s, OnePoint.infty) = 0
      rw [f₁.2 s, f₂.2 s, sub_self])
    apply Subtype.ext
    ext ⟨s, x⟩
    induction x using OnePoint.rec with
    | infty => rw [f₁.2 s, f₂.2 s]
    | coe n =>
      have hconst : ∀ k : ℕ, (f₁.1 - f₂.1) (s, OnePoint.some n) =
          (f₁.1 - f₂.1) (s, OnePoint.some (n + k)) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [ih, hdiff_zero (s, OnePoint.some (n + k))]
          rfl
      have hzero : (f₁.1 - f₂.1) (s, OnePoint.some n) = 0 := by
        rw [hconst N]
        exact hN (n + N) (Nat.le_add_left N n) s
      change f₁.1 (s, OnePoint.some n) - f₂.1 (s, OnePoint.some n) = 0 at hzero
      linarith
  · intro g
    let f₀ := tailSumLocallyConstant g.1 g.2
    have hf₀_inf : ∀ s : S, f₀ (s, OnePoint.infty) = 0 := fun _ => rfl
    refine ⟨⟨f₀, hf₀_inf⟩, ?_⟩
    apply Subtype.ext
    ext ⟨s, x⟩
    simp only [Δ, LocallyConstant.coe_sub, Pi.sub_apply, LocallyConstant.coe_comap,
      Function.comp_apply]
    let N : ℕ := (locallyConstant_natUnionInfty_uniform_tail g.1 g.2).choose
    have hN : ∀ n : ℕ, N ≤ n → ∀ t : S, g.1 (t, OnePoint.some n) = 0 :=
      (locallyConstant_natUnionInfty_uniform_tail g.1 g.2).choose_spec
    induction x using OnePoint.rec with
    | infty =>
      change (0 : ℤ) - 0 = g.1 (s, OnePoint.infty)
      rw [g.2 s, sub_self]
    | coe n =>
      change (∑ k ∈ Finset.Ico n N, g.1 (s, OnePoint.some k)) -
        (∑ k ∈ Finset.Ico (n + 1) N, g.1 (s, OnePoint.some k)) = g.1 (s, OnePoint.some n)
      by_cases hlt : n < N
      · rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
        ring
      · push Not at hlt
        rw [Finset.Ico_eq_empty (not_lt.mpr hlt),
          Finset.Ico_eq_empty (not_lt.mpr (Nat.le_succ_of_le hlt))]
        simp [hN n hlt s]

end UniformTailAndBijection

section CategoricalBridge

/-- The monoidal unit `𝟙_ LightCondAb` is isomorphic to the locally-constant sheaf `T ↦ C(T, ℤ)`. -/
noncomputable def tensorUnitIsoLocallyConstantInt :
    MonoidalCategory.tensorUnit LightCondAb ≅
      (LightCondMod.LocallyConstant.functor ℤ).obj (ModuleCat.of ℤ ℤ) :=
  let hunit : 𝟙_ (LightProfinite.{0}ᵒᵖ ⥤ ModuleCat.{0} ℤ) ≅
      (Functor.const LightProfinite.{0}ᵒᵖ).obj (ModuleCat.of ℤ ℤ) :=
    Iso.refl _
  (Functor.Monoidal.εIso (presheafToSheaf (coherentTopology LightProfinite.{0}) (ModuleCat.{0} ℤ))) ≪≫
    ((presheafToSheaf (coherentTopology LightProfinite.{0}) (ModuleCat.{0} ℤ)).mapIso hunit) ≪≫
    ((LightCondMod.LocallyConstant.functorIsoDiscrete ℤ).symm.app (ModuleCat.of ℤ ℤ))

/-- Right-adjoint additivity of `ihom X` on `LightCondAb` gives `curry`/`uncurry` linearity. -/
lemma uncurry_zero_light (X Y Z : LightCondAb) :
    MonoidalClosed.uncurry (0 : Y ⟶ (ihom X).obj Z) = 0 := by
  have : (ihom X).Additive := Functor.additive_of_preserves_binary_products (ihom X)
  apply MonoidalClosed.curry_injective
  rw [MonoidalClosed.curry_uncurry, MonoidalClosed.curry_eq, Functor.map_zero, comp_zero]

lemma uncurry_sub_light (X Y Z : LightCondAb) (u v : Y ⟶ (ihom X).obj Z) :
    MonoidalClosed.uncurry (u - v) = MonoidalClosed.uncurry u - MonoidalClosed.uncurry v := by
  have : (ihom X).Additive := Functor.additive_of_preserves_binary_products (ihom X)
  apply MonoidalClosed.curry_injective
  rw [MonoidalClosed.curry_uncurry, MonoidalClosed.curry_eq, Functor.map_sub, Preadditive.comp_sub,
    ← MonoidalClosed.curry_eq, ← MonoidalClosed.curry_eq,
    MonoidalClosed.curry_uncurry, MonoidalClosed.curry_uncurry]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `LightCondensed.ihomPoints` with respect to `MonoidalClosed.pre φ`. -/
lemma ihomPoints_pre_app
    (A B C : LightCondAb) (φ : A ⟶ B) (S : LightProfinite.{0})
    (x : ((ihom B).obj C).obj.obj ⟨S⟩) :
    LightCondensed.ihomPoints ℤ A C S (((MonoidalClosed.pre φ).app C).hom.app ⟨S⟩ x) =
      (φ ▷ (LightCondensed.free ℤ).obj S.toCondensed) ≫ LightCondensed.ihomPoints ℤ B C S x := by
  dsimp only [LightCondensed.ihomPoints_apply]
  have h1 : ((coherentTopology LightProfinite.{0}).yonedaEquiv.symm
      (((MonoidalClosed.pre φ).app C).hom.app ⟨S⟩ x)) =
      ((coherentTopology LightProfinite.{0}).yonedaEquiv.symm x) ≫
        (LightCondensed.forget ℤ).map ((MonoidalClosed.pre φ).app C) := by
    apply (coherentTopology LightProfinite.{0}).yonedaEquiv.injective
    simp [dsimp% GrothendieckTopology.yonedaEquiv_comp]
  rw [h1, Adjunction.homEquiv_naturality_right_symm]
  let u : (LightCondensed.free ℤ).obj S.toCondensed ⟶ (ihom B).obj C :=
    ((LightCondensed.freeForgetAdjunction ℤ).homEquiv _ _).symm
      ((coherentTopology LightProfinite.{0}).yonedaEquiv.symm x)
  change MonoidalClosed.uncurry (u ≫ (MonoidalClosed.pre φ).app C) =
    (φ ▷ (LightCondensed.free ℤ).obj S.toCondensed) ≫ MonoidalClosed.uncurry u
  apply MonoidalClosed.curry_injective
  rw [MonoidalClosed.curry_uncurry]
  have h := MonoidalClosed.curry_pre_app φ (MonoidalClosed.uncurry u)
  rw [MonoidalClosed.curry_uncurry] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Concrete evaluation equivalence `(ℤ[T] ⟶ Z_LC) ≃ LocallyConstant T ℤ` for `T : LightProfinite`. -/
noncomputable def freeHomLocallyConstantIntEquiv (T : LightProfinite.{0}) :
    ((LightCondensed.free ℤ).obj T.toCondensed ⟶
      (LightCondMod.LocallyConstant.functor ℤ).obj (ModuleCat.of ℤ ℤ)) ≃
    LocallyConstant T ℤ :=
  ((LightCondensed.freeForgetAdjunction ℤ).homEquiv _ _).trans
    (coherentTopology LightProfinite.{0}).yonedaEquiv

set_option backward.isDefEq.respectTransparency false in
lemma freeHomLocallyConstantIntEquiv_comp
    {T₁ T₂ : LightProfinite.{0}} (g : T₁ ⟶ T₂)
    (f : (LightCondensed.free ℤ).obj T₂.toCondensed ⟶
      (LightCondMod.LocallyConstant.functor ℤ).obj (ModuleCat.of ℤ ℤ)) :
    freeHomLocallyConstantIntEquiv T₁
        ((LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map g) ≫ f) =
      LocallyConstant.comap g.hom.hom (freeHomLocallyConstantIntEquiv T₂ f) := by
  dsimp only [freeHomLocallyConstantIntEquiv, Equiv.trans_apply]
  rw [Adjunction.homEquiv_naturality_left]
  exact (GrothendieckTopology.yonedaEquiv_naturality _ _ _).symm

/-- Monoidal product isomorphism `ℤ[A] ⊗ ℤ[B] ≅ ℤ[A ⊗ B]` in `LightCondAb` for `A B : LightProfinite`. -/
noncomputable def freeTensorIso (A B : LightProfinite.{0}) :
    (LightCondensed.free ℤ).obj A.toCondensed ⊗ (LightCondensed.free ℤ).obj B.toCondensed ≅
      (LightCondensed.free ℤ).obj (A ⊗ B).toCondensed :=
  (μIso (LightCondensed.free ℤ) A.toCondensed B.toCondensed) ≪≫
    ((LightCondensed.free ℤ).mapIso (μIso lightProfiniteToLightCondSet A B))

lemma freeTensorIso_natural_right
    (A : LightProfinite.{0}) {B₁ B₂ : LightProfinite.{0}} (g : B₁ ⟶ B₂) :
    ((LightCondensed.free ℤ).obj A.toCondensed ◁
        (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map g)) ≫ (freeTensorIso A B₂).hom =
      (freeTensorIso A B₁).hom ≫
        (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map (A ◁ g)) := by
  dsimp only [freeTensorIso, Iso.trans_hom, Functor.mapIso_hom, μIso_hom]
  rw [Functor.LaxMonoidal.μ_natural_right_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  exact Functor.LaxMonoidal.μ_natural_right lightProfiniteToLightCondSet A g

set_option backward.isDefEq.respectTransparency false in
/-- **BOSS 1 (Clausen–Scholze Analytic Stacks Lecture 5)**:
Discrete integers `ℤ = 𝟙_ LightCondAb` form a light solid abelian group! -/
theorem int_isLightSolid : IsLightSolid (MonoidalCategory.tensorUnit LightCondAb) := by
  refine isLightSolid_of_iso (M := (LightCondMod.LocallyConstant.functor ℤ).obj (ModuleCat.of ℤ ℤ))
    ?_ tensorUnitIsoLocallyConstantInt.symm
  set Z_LC := (LightCondMod.LocallyConstant.functor ℤ).obj (ModuleCat.of ℤ ℤ)
  change IsIso ((MonoidalClosed.pre (nullSeqSolidOp ℤ)).app Z_LC)
  suffices hval : IsIso ((sheafToPresheaf _ _).map ((MonoidalClosed.pre (nullSeqSolidOp ℤ)).app Z_LC)) by
    exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨S⟩
  rw [ConcreteCategory.isIso_iff_bijective]
  let P := nullSeqQuotientMod ℤ
  let i := freePtToNullSeq ℤ
  let ZS := (LightCondensed.free ℤ).obj S.toCondensed
  let M := (ihom ZS).obj Z_LC
  -- Step 1: `((ihom P).obj Z_LC)(S) ≃ (P ⟶ (ihom ℤ[S]).obj Z_LC)` via braiding + curry
  let e1 : ((ihom P).obj Z_LC).obj.obj ⟨S⟩ ≃ (P ⟶ M) :=
    (LightCondensed.ihomPoints ℤ P Z_LC S).trans
      ({ toFun := fun h => MonoidalClosed.curry ((β_ ZS P).hom ≫ h)
         invFun := fun k => (β_ P ZS).hom ≫ MonoidalClosed.uncurry k
         left_inv := fun h => by
           dsimp only
           rw [MonoidalClosed.uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry,
             Category.id_comp]
         right_inv := fun k => by
           dsimp only
           rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp,
             MonoidalClosed.curry_uncurry] })
  -- Step 2: Direct cokernel universal property `(P ⟶ M) ≃ { g : ℤ[ℕ∪{∞}] ⟶ M // i ≫ g = 0 }`
  let e2 : (P ⟶ M) ≃ { g : freeNullSeqMod ℤ ⟶ M // i ≫ g = 0 } :=
    { toFun := fun h => ⟨cokernel.π i ≫ h, by rw [← Category.assoc, cokernel.condition, zero_comp]⟩
      invFun := fun g => cokernel.desc i g.1 g.2
      left_inv := fun h => by apply coequalizer.hom_ext; simp
      right_inv := fun g => by apply Subtype.ext; simp }
  -- Step 3: `uncurry` + `freeTensorIso S (ℕ∪{∞})` + `freeHomLocallyConstantIntEquiv`
  let prodIso := freeTensorIso S LightProfinite.NatUnionInfty
  have heval_formula : ∀ (T : LightProfinite.{0})
      (u : (LightCondensed.free ℤ).obj T.toCondensed ⟶ Z_LC),
      freeHomLocallyConstantIntEquiv T u =
        u.hom.app ⟨T⟩ ((coherentTopology LightProfinite.{0}).yonedaEquiv
          ((LightCondensed.freeForgetAdjunction ℤ).unit.app T.toCondensed)) := by
    intro T u
    dsimp only [freeHomLocallyConstantIntEquiv, Equiv.trans_apply]
    rw [Adjunction.homEquiv_unit]
    exact (coherentTopology LightProfinite.{0}).yonedaEquiv_comp _ _
  have hzero_equiv : ∀ (T : LightProfinite.{0}),
      freeHomLocallyConstantIntEquiv T (0 : _ ⟶ Z_LC) = 0 := fun T => by
    rw [heval_formula]
    rfl
  have hsub_equiv : ∀ (T : LightProfinite.{0}) (u v : (LightCondensed.free ℤ).obj T.toCondensed ⟶ Z_LC),
      freeHomLocallyConstantIntEquiv T (u - v) =
        freeHomLocallyConstantIntEquiv T u - freeHomLocallyConstantIntEquiv T v := fun T u v => by
    rw [heval_formula, heval_formula, heval_formula]
    rfl
  have hinfty_iff : ∀ (g : freeNullSeqMod ℤ ⟶ M),
      (i ≫ g = 0) ↔
      (∀ s : S, freeHomLocallyConstantIntEquiv (S ⊗ LightProfinite.NatUnionInfty)
        (prodIso.inv ≫ MonoidalClosed.uncurry g) (s, OnePoint.infty) = 0) := by
    intro g
    have h1 : (i ≫ g = 0) ↔ (MonoidalClosed.uncurry (i ≫ g) = 0) :=
      ⟨fun h => by rw [h, uncurry_zero_light],
       fun h => MonoidalClosed.uncurry_injective (h.trans (uncurry_zero_light _ _ _).symm)⟩
    rw [h1, MonoidalClosed.uncurry_natural_left]
    have h2 : (ZS ◁ i) ≫ MonoidalClosed.uncurry g =
        (freeTensorIso S (LightProfinite.of PUnit)).hom ≫
          ((LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map (S ◁ ptToNatUnionInfty)) ≫
            (prodIso.inv ≫ MonoidalClosed.uncurry g)) := by
      have hnat := freeTensorIso_natural_right S ptToNatUnionInfty
      rw [← Category.assoc, ← Category.assoc, ← hnat, Category.assoc, Category.assoc,
        Iso.hom_inv_id_assoc]
      rfl
    rw [h2]
    have h3 : ((freeTensorIso S (LightProfinite.of PUnit)).hom ≫
        ((LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map (S ◁ ptToNatUnionInfty)) ≫
          (prodIso.inv ≫ MonoidalClosed.uncurry g)) = 0) ↔
        ((LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map (S ◁ ptToNatUnionInfty)) ≫
          (prodIso.inv ≫ MonoidalClosed.uncurry g) = 0) :=
      ⟨fun h => by
        have := congrArg (fun u => (freeTensorIso S (LightProfinite.of PUnit)).inv ≫ u) h
        simpa [Category.assoc] using this,
       fun h => by rw [h, comp_zero]⟩
    rw [h3]
    have h4 : ((LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map (S ◁ ptToNatUnionInfty)) ≫
        (prodIso.inv ≫ MonoidalClosed.uncurry g) = 0) ↔
        freeHomLocallyConstantIntEquiv (S ⊗ LightProfinite.of PUnit)
          ((LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map (S ◁ ptToNatUnionInfty)) ≫
            (prodIso.inv ≫ MonoidalClosed.uncurry g)) = 0 :=
      ⟨fun h => by rw [h, hzero_equiv],
       fun h => (freeHomLocallyConstantIntEquiv _).injective (h.trans (hzero_equiv _).symm)⟩
    rw [h4, freeHomLocallyConstantIntEquiv_comp]
    constructor
    · intro h s
      have hs := congrArg (fun lc : LocallyConstant _ ℤ => lc (s, PUnit.unit)) h
      exact hs
    · intro h
      ext ⟨s, u⟩
      exact h s
  let V := { f : LocallyConstant (S × LightProfinite.NatUnionInfty) ℤ //
    ∀ s : S, f (s, OnePoint.infty) = 0 }
  let e3 : { g : freeNullSeqMod ℤ ⟶ M // i ≫ g = 0 } ≃ V :=
    { toFun := fun g =>
        ⟨freeHomLocallyConstantIntEquiv (S ⊗ LightProfinite.NatUnionInfty)
          (prodIso.inv ≫ MonoidalClosed.uncurry g.1),
         (hinfty_iff g.1).mp g.2⟩
      invFun := fun f =>
        let g : freeNullSeqMod ℤ ⟶ M :=
          MonoidalClosed.curry (prodIso.hom ≫ (freeHomLocallyConstantIntEquiv _).symm f.1)
        ⟨g, (hinfty_iff g).mpr (fun s => by
          change freeHomLocallyConstantIntEquiv (S ⊗ LightProfinite.NatUnionInfty)
            (prodIso.inv ≫ MonoidalClosed.uncurry
              (MonoidalClosed.curry (prodIso.hom ≫ (freeHomLocallyConstantIntEquiv _).symm f.1)))
            (s, OnePoint.infty) = 0
          rw [MonoidalClosed.uncurry_curry, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
          exact f.2 s)⟩
      left_inv := fun g => by
        apply Subtype.ext
        simp [MonoidalClosed.curry_uncurry]
      right_inv := fun f => by
        apply Subtype.ext
        simp [MonoidalClosed.uncurry_curry] }
  let eFull : ((ihom P).obj Z_LC).obj.obj ⟨S⟩ ≃ V := e1.trans (e2.trans e3)
  let Δ : V → V := fun f =>
    ⟨f.1 - LocallyConstant.comap (shiftProdContMap S) f.1, fun s => by
      change f.1 (s, OnePoint.infty) - f.1 (s, natUnionInftyShiftFun OnePoint.infty) = 0
      change f.1 (s, OnePoint.infty) - f.1 (s, OnePoint.infty) = 0
      exact sub_self _⟩
  have hcomm : ∀ x : ((ihom P).obj Z_LC).obj.obj ⟨S⟩,
      eFull (((MonoidalClosed.pre (nullSeqSolidOp ℤ)).app Z_LC).hom.app ⟨S⟩ x) = Δ (eFull x) := by
    intro x
    have he1 : e1 (((MonoidalClosed.pre (nullSeqSolidOp ℤ)).app Z_LC).hom.app ⟨S⟩ x) =
        nullSeqSolidOp ℤ ≫ e1 x := by
      change MonoidalClosed.curry ((β_ ZS P).hom ≫
          LightCondensed.ihomPoints ℤ P Z_LC S
            (((MonoidalClosed.pre (nullSeqSolidOp ℤ)).app Z_LC).hom.app ⟨S⟩ x)) =
        nullSeqSolidOp ℤ ≫ MonoidalClosed.curry ((β_ ZS P).hom ≫
          LightCondensed.ihomPoints ℤ P Z_LC S x)
      rw [ihomPoints_pre_app, ← Category.assoc, ← BraidedCategory.braiding_naturality_right,
        Category.assoc, MonoidalClosed.curry_natural_left]
    have he2 : (e2 (e1 (((MonoidalClosed.pre (nullSeqSolidOp ℤ)).app Z_LC).hom.app ⟨S⟩ x))).1 =
        (e2 (e1 x)).1 - freeNullSeqShift ℤ ≫ (e2 (e1 x)).1 := by
      rw [he1]
      change cokernel.π i ≫ (nullSeqSolidOp ℤ ≫ e1 x) =
        cokernel.π i ≫ e1 x - freeNullSeqShift ℤ ≫ (cokernel.π i ≫ e1 x)
      dsimp only [nullSeqSolidOp, nullSeqQuotientShift]
      rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, ← Category.assoc,
        cokernel.π_desc, Category.assoc]
    apply Subtype.ext
    have hshift : prodIso.inv ≫ (ZS ◁ freeNullSeqShift ℤ) ≫ MonoidalClosed.uncurry (e2 (e1 x)).1 =
        (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map (S ◁ natUnionInftyShift)) ≫
          (prodIso.inv ≫ MonoidalClosed.uncurry (e2 (e1 x)).1) := by
      have hnat := freeTensorIso_natural_right S natUnionInftyShift
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    have hgoal :
        freeHomLocallyConstantIntEquiv (S ⊗ LightProfinite.NatUnionInfty)
          (prodIso.inv ≫ MonoidalClosed.uncurry
            (e2 (e1 (((MonoidalClosed.pre (nullSeqSolidOp ℤ)).app Z_LC).hom.app ⟨S⟩ x))).1) =
        freeHomLocallyConstantIntEquiv (S ⊗ LightProfinite.NatUnionInfty)
            (prodIso.inv ≫ MonoidalClosed.uncurry (e2 (e1 x)).1) -
          LocallyConstant.comap (S ◁ natUnionInftyShift).hom.hom
            (freeHomLocallyConstantIntEquiv (S ⊗ LightProfinite.NatUnionInfty)
              (prodIso.inv ≫ MonoidalClosed.uncurry (e2 (e1 x)).1)) := by
      rw [he2, uncurry_sub_light, MonoidalClosed.uncurry_natural_left, Preadditive.comp_sub,
        hsub_equiv, hshift, freeHomLocallyConstantIntEquiv_comp]
    exact hgoal
  have hΔ_bij : Function.Bijective Δ := locallyConstant_shift_diff_bijective
  have hcomp_bij : Function.Bijective (eFull ∘ (((MonoidalClosed.pre (nullSeqSolidOp ℤ)).app Z_LC).hom.app ⟨S⟩)) := by
    have heq : (eFull ∘ (((MonoidalClosed.pre (nullSeqSolidOp ℤ)).app Z_LC).hom.app ⟨S⟩)) = Δ ∘ eFull :=
      funext hcomm
    rw [heq]
    exact hΔ_bij.comp eFull.bijective
  exact (Function.Bijective.of_comp_iff' eFull.bijective _).mp hcomp_bij

/-- Discharges `IntLightSolidInput` (Wave-2 Task 2, Layer-1 Flagship) unconditionally! -/
theorem intLightSolid_proved : IntLightSolidInput :=
  ⟨int_isLightSolid⟩

end CategoricalBridge

end CondensedAnalytic.Proofs
