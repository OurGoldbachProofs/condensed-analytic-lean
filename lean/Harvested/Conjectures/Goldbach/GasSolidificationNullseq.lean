import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Condensed.Discrete.Module
import Mathlib.Condensed.Light.InternallyProjective
import Mathlib.Topology.Category.CompHausLike.Cartesian
import Mathlib.Topology.Category.LightProfinite.Sequence
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.LocallyConstant.Basic

section Precomposition

open CategoryTheory CategoryTheory.MonoidalCategory Opposite

namespace GoldbachNullseq

noncomputable section

abbrev freeProfinite : LightProfinite.{0} ⥤ LightCondAb :=
  lightProfiniteToLightCondSet ⋙ LightCondensed.free ℤ

abbrev Free (S : LightProfinite.{0}) : LightCondAb := freeProfinite.obj S

theorem pre_points {A B M : LightCondAb} (f : A ⟶ B) (S : LightProfinite.{0})
    (g : B ⊗ Free S ⟶ M) :
    ((MonoidalClosed.pre f).app M).hom.app (op S)
        ((LightCondensed.ihomPoints ℤ B M S).symm g) =
      (LightCondensed.ihomPoints ℤ A M S).symm ((f ▷ Free S) ≫ g) := by
  rw [LightCondensed.ihomPoints_symm_apply, LightCondensed.ihomPoints_symm_apply]
  erw [← MonoidalClosed.curry_pre_app f g, Adjunction.homEquiv_naturality_right,
    GrothendieckTopology.yonedaEquiv_comp]
  rfl

theorem iso_pre_of_points {A B M : LightCondAb} (f : A ⟶ B)
    (h : ∀ S : LightProfinite.{0}, Function.Bijective
      (fun g : B ⊗ Free S ⟶ M => (f ▷ Free S) ≫ g)) :
    IsIso ((MonoidalClosed.pre f).app M) := by
  let α := (MonoidalClosed.pre f).app M
  have appIso (S : LightProfinite.{0}) : IsIso (α.hom.app (op S)) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    let e := LightCondensed.ihomPoints ℤ B M S
    let d := LightCondensed.ihomPoints ℤ A M S
    constructor
    · intro x y he
      obtain ⟨a, rfl⟩ := e.symm.surjective x
      obtain ⟨b, rfl⟩ := e.symm.surjective y
      change ((MonoidalClosed.pre f).app M).hom.app (op S) (e.symm a) =
        ((MonoidalClosed.pre f).app M).hom.app (op S) (e.symm b) at he
      rw [pre_points, pre_points] at he
      exact congrArg e.symm ((h S).injective (d.symm.injective he))
    · intro y
      obtain ⟨b, rfl⟩ := d.symm.surjective y
      obtain ⟨a, ha⟩ := (h S).surjective b
      exact ⟨e.symm a, (pre_points f S a).trans (congrArg d.symm ha)⟩
  have : IsIso ((sheafToPresheaf (coherentTopology LightProfinite) (ModuleCat ℤ)).map α) := by
    change IsIso α.hom
    exact (NatTrans.isIso_iff_isIso_app _).mpr fun S => appIso S.unop
  exact isIso_of_reflects_iso α (sheafToPresheaf _ _)

theorem pre_bijective_of_iso {A B M : LightCondAb} (f : A ⟶ B) (S : LightProfinite.{0})
    (hf : IsIso ((MonoidalClosed.pre f).app M)) :
    Function.Bijective (fun g : B ⊗ Free S ⟶ M => (f ▷ Free S) ≫ g) := by
  let α := (MonoidalClosed.pre f).app M
  let F := sheafToPresheaf (coherentTopology LightProfinite) (ModuleCat ℤ)
  let : IsIso α := hf
  have hNat : IsIso α.hom := inferInstanceAs (IsIso (F.map α))
  have hApp : IsIso (α.hom.app (op S)) := (NatTrans.isIso_iff_isIso_app _).mp hNat (op S)
  have h := (ConcreteCategory.isIso_iff_bijective (α.hom.app (op S))).mp hApp
  let e := LightCondensed.ihomPoints ℤ B M S
  let d := LightCondensed.ihomPoints ℤ A M S
  constructor
  · intro a b hab
    apply e.symm.injective
    apply h.injective
    exact (pre_points f S a).trans ((congrArg d.symm hab).trans (pre_points f S b).symm)
  · intro b
    obtain ⟨a, ha⟩ := h.surjective (d.symm b)
    obtain ⟨a, rfl⟩ := e.symm.surjective a
    exact ⟨a, d.symm.injective ((pre_points f S a).symm.trans ha)⟩

end

end GoldbachNullseq

end Precomposition

section ClosedCover

open CategoryTheory CategoryTheory.Limits Opposite

namespace GoldbachNullseq

noncomputable section

theorem epi_freeMap {X Y : LightProfinite.{0}} (f : X ⟶ Y)
    (hf : Function.Surjective f) : Epi (freeProfinite.map f) := by
  have : EffectiveEpi f := (LightProfinite.effectiveEpi_iff_surjective f).mpr hf
  have : Epi (lightProfiniteToLightCondSet.map f) := by
    rw [LightCondSet.epi_iff_locallySurjective_on_lightProfinite]
    intro S y
    let g : S ⟶ Y := y
    obtain ⟨W, p, hp, t, ht⟩ := Preregular.exists_fac g f
    refine ⟨W, p, (LightProfinite.effectiveEpi_iff_surjective p).mp hp, t, ?_⟩
    exact ht
  let := (LightCondensed.freeForgetAdjunction ℤ).isLeftAdjoint
  exact (LightCondensed.free ℤ).map_epi _

theorem sub_freeMap_eq {X Y : LightProfinite.{0}} (f g h k : X ⟶ Y)
    (cases : ∀ x : X, (f x = h x ∧ g x = k x) ∨ (f x = g x ∧ h x = k x)) :
    freeProfinite.map f - freeProfinite.map g = freeProfinite.map h - freeProfinite.map k := by
  let A : Set X := {x | f x = h x ∧ g x = k x}
  let B : Set X := {x | f x = g x ∧ h x = k x}
  have hcA : IsClosed A :=
    (isClosed_eq (ConcreteCategory.hom f).continuous (ConcreteCategory.hom h).continuous).inter
      (isClosed_eq (ConcreteCategory.hom g).continuous (ConcreteCategory.hom k).continuous)
  have hcB : IsClosed B :=
    (isClosed_eq (ConcreteCategory.hom f).continuous (ConcreteCategory.hom g).continuous).inter
      (isClosed_eq (ConcreteCategory.hom h).continuous (ConcreteCategory.hom k).continuous)
  let : CompactSpace A := isCompact_iff_compactSpace.mp hcA.isCompact
  let : CompactSpace B := isCompact_iff_compactSpace.mp hcB.isCompact
  let X₁ := LightProfinite.of A
  let X₂ := LightProfinite.of B
  let σ₁ : X₁ ⟶ X := CompHausLike.ofHom _ ⟨Subtype.val, continuous_subtype_val⟩
  let σ₂ : X₂ ⟶ X := CompHausLike.ofHom _ ⟨Subtype.val, continuous_subtype_val⟩
  let c := CompHausLike.coproductCocone X₁ X₂
  let hc := CompHausLike.coproductIsColimit X₁ X₂
  let p : c.pt ⟶ X := hc.desc (BinaryCofan.mk σ₁ σ₂)
  have hp₁ : c.inl ≫ p = σ₁ := hc.fac _ ⟨WalkingPair.left⟩
  have hp₂ : c.inr ≫ p = σ₂ := hc.fac _ ⟨WalkingPair.right⟩
  have hsurj : Function.Surjective p := by
    intro x
    rcases cases x with ha | hb
    · refine ⟨c.inl ⟨x, ha⟩, ?_⟩
      exact congrArg (fun u : X₁ ⟶ X => u ⟨x, ha⟩) hp₁
    · refine ⟨c.inr ⟨x, hb⟩, ?_⟩
      exact congrArg (fun u : X₂ ⟶ X => u ⟨x, hb⟩) hp₂
  have : Epi (freeProfinite.map p) := epi_freeMap p hsurj
  let := (LightCondensed.freeForgetAdjunction ℤ).isLeftAdjoint
  have hm := BinaryCofan.isColimitMapCoconeEquiv (F := freeProfinite)
    (isColimitOfPreserves freeProfinite hc)
  apply (cancel_epi (freeProfinite.map p)).mp
  apply BinaryCofan.IsColimit.hom_ext hm
  · have e₁ : σ₁ ≫ f = σ₁ ≫ h := ConcreteCategory.hom_ext _ _ fun x => x.property.1
    have e₂ : σ₁ ≫ g = σ₁ ≫ k := ConcreteCategory.hom_ext _ _ fun x => x.property.2
    change freeProfinite.map c.inl ≫ freeProfinite.map p ≫
        (freeProfinite.map f - freeProfinite.map g) =
      freeProfinite.map c.inl ≫ freeProfinite.map p ≫
        (freeProfinite.map h - freeProfinite.map k)
    rw [← Category.assoc, ← Category.assoc, ← freeProfinite.map_comp, hp₁]
    simp only [Preadditive.comp_sub, ← Functor.map_comp, e₁, e₂]
  · have e₁ : σ₂ ≫ f = σ₂ ≫ g := ConcreteCategory.hom_ext _ _ fun x => x.property.1
    have e₂ : σ₂ ≫ h = σ₂ ≫ k := ConcreteCategory.hom_ext _ _ fun x => x.property.2
    change freeProfinite.map c.inr ≫ freeProfinite.map p ≫
        (freeProfinite.map f - freeProfinite.map g) =
      freeProfinite.map c.inr ≫ freeProfinite.map p ≫
        (freeProfinite.map h - freeProfinite.map k)
    rw [← Category.assoc, ← Category.assoc, ← freeProfinite.map_comp, hp₂]
    simp only [Preadditive.comp_sub, ← Functor.map_comp, e₁, e₂, sub_self]

end

end GoldbachNullseq

end ClosedCover

section Reindex

open CategoryTheory CategoryTheory.MonoidalCategory Filter
open scoped Topology

namespace GoldbachNullseq

abbrev Seq := LightProfinite.NatUnionInfty

def seqFun {T Y : Type*} (f : ℕ → T → Y) (y : Y) : OnePoint ℕ × T → Y
  | (OnePoint.infty, _) => y
  | (OnePoint.some n, t) => f n t

theorem continuous_seqFun {T Y : Type*} [TopologicalSpace T] [TopologicalSpace Y]
    (f : ℕ → T → Y) (y : Y) (hf : ∀ n, Continuous (f n))
    (hy : ∀ U ∈ 𝓝 y, ∃ N : ℕ, ∀ n ≥ N, ∀ t, f n t ∈ U) :
    Continuous (seqFun f y) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x, t⟩
  induction x using OnePoint.rec with
  | infty =>
      change Tendsto (seqFun f y) (𝓝 (OnePoint.infty, t)) (𝓝 y)
      apply tendsto_def.mpr
      intro U hU
      obtain ⟨N, hN⟩ := hy U hU
      let s : Set (OnePoint ℕ) := ((↑) '' Set.Iio N)ᶜ
      have hs : IsOpen s := OnePoint.isOpen_compl_image_coe.mpr
        ⟨isClosed_discrete _, (Set.finite_lt_nat N).isCompact⟩
      have hinfty : OnePoint.infty ∈ s := OnePoint.infty_notMem_image_coe
      filter_upwards [continuous_fst.continuousAt.tendsto.eventually (hs.mem_nhds hinfty)] with z hz
      rcases z with ⟨n, w⟩
      induction n using OnePoint.rec with
      | infty =>
          change y ∈ U
          exact mem_of_mem_nhds hU
      | coe n =>
          have hn : N ≤ n := by
            by_contra hn
            exact hz ⟨n, Nat.lt_of_not_ge hn, rfl⟩
          exact hN n hn w
  | coe n =>
      let s : Set (OnePoint ℕ) := {(↑n : OnePoint ℕ)}
      have hs : IsOpen s := by
        simpa [s] using (OnePoint.isOpenMap_coe {n} (isOpen_discrete {n}))
      have hmem : (↑n : OnePoint ℕ) ∈ s := rfl
      have ev : seqFun f y =ᶠ[𝓝 ((↑n : OnePoint ℕ), t)] fun z => f n z.2 := by
        filter_upwards [continuous_fst.continuousAt.tendsto.eventually (hs.mem_nhds hmem)] with z hz
        rcases z with ⟨x, w⟩
        change x = (↑n : OnePoint ℕ) at hz
        subst x
        rfl
      exact (continuousAt_congr ev).mpr ((hf n).comp continuous_snd).continuousAt

theorem continuous_seqFun_infty {T : Type*} [TopologicalSpace T]
    (f : ℕ → T → OnePoint ℕ) (hf : ∀ n, Continuous (f n))
    (h : ∀ b : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ t, ∀ k : ℕ,
      f n t = (↑k : OnePoint ℕ) → b ≤ k) :
    Continuous (seqFun f OnePoint.infty) := by
  apply continuous_seqFun f OnePoint.infty hf
  intro U hU
  have hcoe : Tendsto (fun n : ℕ => (↑n : OnePoint ℕ)) atTop (𝓝 OnePoint.infty) :=
    (OnePoint.continuous_iff_from_nat id).mp continuous_id
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hcoe.eventually hU)
  obtain ⟨N, hN⟩ := h b
  refine ⟨N, fun n hn t => ?_⟩
  induction hval : f n t using OnePoint.rec with
  | infty => exact mem_of_mem_nhds hU
  | coe k => exact hb k (hN n hn t k hval)

end GoldbachNullseq

end Reindex

section Summation

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Topology

namespace GoldbachNullseq

noncomputable section

abbrev Point := LightProfinite.of (PUnit : Type)

def point (x : Seq) : Point ⟶ Seq :=
  CompHausLike.ofHom _ ⟨fun _ => x, continuous_const⟩

def succFun : Seq → Seq
  | OnePoint.infty => OnePoint.infty
  | OnePoint.some n => OnePoint.some (n + 1)

theorem continuous_succFun : Continuous succFun :=
  (LightProfinite.continuous_iff_convergent succFun).mpr
    (((LightProfinite.continuous_iff_convergent (id : Seq → Seq)).mp continuous_id).comp
      (Filter.tendsto_add_atTop_nat 1))

def step : Seq ⟶ Seq := CompHausLike.ofHom _ ⟨succFun, continuous_succFun⟩

theorem infty_step : point OnePoint.infty ≫ step = point OnePoint.infty :=
  ConcreteCategory.hom_ext _ _ fun _ => rfl

abbrev base := freeProfinite.map (point OnePoint.infty)

abbrev P := cokernel base

theorem step_kills : base ≫ (freeProfinite.map step ≫ cokernel.π base) = 0 := by
  rw [← Category.assoc, ← freeProfinite.map_comp, infty_step, cokernel.condition]

def shift : P ⟶ P := cokernel.desc base (freeProfinite.map step ≫ cokernel.π base) step_kills

abbrev difference : P ⟶ P := 𝟙 P - shift

abbrev NullSection (T : LightProfinite.{0}) (M : LightCondAb) :=
  {g : Free (Seq ⊗ T) ⟶ M // freeProfinite.map (point OnePoint.infty ▷ T) ≫ g = 0}

def sectionProjection (T : LightProfinite.{0}) : Free (Seq ⊗ T) ⟶ P ⊗ Free T :=
  Functor.OplaxMonoidal.δ freeProfinite Seq T ≫ (cokernel.π base ▷ Free T)

theorem tensorFreeAdditive (T : LightProfinite.{0}) : (tensorRight (Free T)).Additive := by
  let : PreservesBinaryBiproducts (tensorRight (Free T)) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts (tensorRight (Free T))
  exact Functor.additive_of_preservesBinaryBiproducts (tensorRight (Free T))

theorem projection_zero (T : LightProfinite.{0}) :
    freeProfinite.map (point OnePoint.infty ▷ T) ≫ sectionProjection T = 0 := by
  unfold sectionProjection
  let := tensorFreeAdditive T
  have hz : ((0 : Free Point ⟶ P) ▷ Free T) = 0 := (tensorRight (Free T)).map_zero _ _
  rw [← Category.assoc, ← Functor.OplaxMonoidal.δ_natural_left freeProfinite (point OnePoint.infty) T,
    Category.assoc, ← comp_whiskerRight, cokernel.condition, hz, comp_zero]

theorem projection_shift (T : LightProfinite.{0}) :
    sectionProjection T ≫ (shift ▷ Free T) =
      freeProfinite.map (step ▷ T) ≫ sectionProjection T := by
  unfold sectionProjection
  rw [Category.assoc, ← comp_whiskerRight, shift, cokernel.π_desc, comp_whiskerRight,
    ← Category.assoc, Functor.OplaxMonoidal.δ_natural_left freeProfinite step T,
    Category.assoc]

theorem projection_difference (T : LightProfinite.{0}) :
    sectionProjection T ≫ (difference ▷ Free T) =
      sectionProjection T - freeProfinite.map (step ▷ T) ≫ sectionProjection T := by
  let F := tensorRight (Free T)
  let : F.Additive := tensorFreeAdditive T
  change sectionProjection T ≫ F.map (𝟙 P - shift) = _
  rw [F.map_sub, F.map_id, Preadditive.comp_sub]
  change sectionProjection T ≫ 𝟙 (P ⊗ Free T) -
    sectionProjection T ≫ (shift ▷ Free T) = _
  rw [Category.comp_id, projection_shift]

def tensorCokernelIso (T : LightProfinite.{0}) : P ⊗ Free T ≅ cokernel (base ▷ Free T) := by
  let F := tensorRight (Free T)
  let : F.Additive := tensorFreeAdditive T
  exact PreservesCokernel.iso F base

theorem tensorCokernel_π (T : LightProfinite.{0}) :
    (cokernel.π base ▷ Free T) ≫ (tensorCokernelIso T).hom = cokernel.π (base ▷ Free T) := by
  let F := tensorRight (Free T)
  let : F.Additive := tensorFreeAdditive T
  exact PreservesCokernel.π_iso_hom F base

instance epi_projection (T : LightProfinite.{0}) : Epi (sectionProjection T) := by
  have h : (cokernel.π base ▷ Free T) =
      cokernel.π (base ▷ Free T) ≫ (tensorCokernelIso T).inv := by
    rw [← tensorCokernel_π, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change Epi ((Functor.Monoidal.μIso freeProfinite Seq T).inv ≫ (cokernel.π base ▷ Free T))
  rw [h]
  infer_instance

theorem sectionFactor_vanish (T : LightProfinite.{0}) {M : LightCondAb} (v : NullSection T M) :
    (base ▷ Free T) ≫ (Functor.LaxMonoidal.μ freeProfinite Seq T ≫ v.val) = 0 := by
  rw [← Category.assoc, Functor.LaxMonoidal.μ_natural_left freeProfinite
    (point OnePoint.infty) T, Category.assoc, v.property, comp_zero]

def sectionFactor (T : LightProfinite.{0}) {M : LightCondAb} (v : NullSection T M) :
    P ⊗ Free T ⟶ M :=
  (tensorCokernelIso T).hom ≫ cokernel.desc (base ▷ Free T)
    (Functor.LaxMonoidal.μ freeProfinite Seq T ≫ v.val) (sectionFactor_vanish T v)

theorem projection_factor (T : LightProfinite.{0}) {M : LightCondAb} (v : NullSection T M) :
    sectionProjection T ≫ sectionFactor T v = v.val := by
  unfold sectionProjection sectionFactor
  rw [Category.assoc, ← Category.assoc (cokernel.π base ▷ Free T), tensorCokernel_π,
    cokernel.π_desc]
  exact (Functor.Monoidal.μIso freeProfinite Seq T).inv_hom_id_assoc v.val

def sectionEquiv (T : LightProfinite.{0}) (M : LightCondAb) :
    (P ⊗ Free T ⟶ M) ≃ NullSection T M where
  toFun g := ⟨sectionProjection T ≫ g, by rw [← Category.assoc, projection_zero, zero_comp]⟩
  invFun := sectionFactor T
  left_inv g := (cancel_epi (sectionProjection T)).mp (projection_factor T _)
  right_inv v := Subtype.ext (projection_factor T v)

def deltaSection (T : LightProfinite.{0}) {M : LightCondAb}
    (v : NullSection T M) : NullSection T M := by
  refine ⟨v.val - (freeProfinite.map (step ▷ T)) ≫ v.val, ?_⟩
  rw [Preadditive.comp_sub, ← Category.assoc, ← freeProfinite.map_comp, ← comp_whiskerRight,
    infty_step, v.property, sub_self]

theorem sectionEquiv_difference (T : LightProfinite.{0}) (M : LightCondAb)
    (g : P ⊗ Free T ⟶ M) :
    sectionEquiv T M ((difference ▷ Free T) ≫ g) = deltaSection T (sectionEquiv T M g) := by
  apply Subtype.ext
  change sectionProjection T ≫ (difference ▷ Free T) ≫ g =
    (sectionProjection T ≫ g) - freeProfinite.map (step ▷ T) ≫ sectionProjection T ≫ g
  rw [← Category.assoc, projection_difference, Preadditive.sub_comp, Category.assoc]

theorem deltaSection_bijective (T : LightProfinite.{0}) {M : LightCondAb}
    (h : IsIso ((MonoidalClosed.pre difference).app M)) :
    Function.Bijective (deltaSection T (M := M)) := by
  let e := sectionEquiv T M
  have hb := pre_bijective_of_iso difference T h
  constructor
  · intro v w hEq
    obtain ⟨a, rfl⟩ := e.surjective v
    obtain ⟨b, rfl⟩ := e.surjective w
    rw [← sectionEquiv_difference, ← sectionEquiv_difference] at hEq
    exact congrArg e (hb.injective (e.injective hEq))
  · intro v
    obtain ⟨g, rfl⟩ := e.surjective v
    obtain ⟨a, ha⟩ := hb.surjective g
    exact ⟨e a, (sectionEquiv_difference T M a).symm.trans (congrArg e ha)⟩

def tailSum (T : LightProfinite.{0}) {M : LightCondAb}
    (h : IsIso ((MonoidalClosed.pre difference).app M)) :
    NullSection T M ≃ NullSection T M :=
  (Equiv.ofBijective (deltaSection T) (deltaSection_bijective T h)).symm

end

end GoldbachNullseq

end Summation

section Insertion

open CategoryTheory CategoryTheory.MonoidalCategory Filter
open scoped Topology

namespace GoldbachNullseq

noncomputable section

def reindex {T : LightProfinite.{0}} (f : Seq × T → Seq) (hf : Continuous f) :
    Seq ⊗ T ⟶ Seq ⊗ T :=
  CompHausLike.ofHom _ ⟨fun z => (f z, z.2), hf.prodMk continuous_snd⟩

theorem reindex_point {T : LightProfinite.{0}} (r : Seq ⊗ T ⟶ Seq ⊗ T)
    {x y : Seq} (h : ∀ t : T, r (x, t) = (y, t)) :
    (point x ▷ T) ≫ r = point y ▷ T :=
  ConcreteCategory.hom_ext _ _ (fun z => h z.2)

def pullNull {T : LightProfinite.{0}} {M : LightCondAb}
    (r : Seq ⊗ T ⟶ Seq ⊗ T) (hr : (point OnePoint.infty ▷ T) ≫ r = point OnePoint.infty ▷ T)
    (g : NullSection T M) : NullSection T M :=
  ⟨freeProfinite.map r ≫ g.val, by
    rw [← Category.assoc, ← freeProfinite.map_comp, hr, g.property]⟩

def evaluateZero {T : LightProfinite.{0}} {M : LightCondAb}
    (g : NullSection T M) : Free (Point ⊗ T) ⟶ M :=
  freeProfinite.map (point (OnePoint.some 0) ▷ T) ≫ g.val

def total {T : LightProfinite.{0}} {M : LightCondAb}
    (h : IsIso ((MonoidalClosed.pre difference).app M))
    (g : NullSection T M) : Free (Point ⊗ T) ⟶ M :=
  evaluateZero (tailSum T h g)

theorem total_pull {T : LightProfinite.{0}} {M : LightCondAb}
    (h : IsIso ((MonoidalClosed.pre difference).app M))
    (u i : Seq ⊗ T ⟶ Seq ⊗ T)
    (hu : (point OnePoint.infty ▷ T) ≫ u = point OnePoint.infty ▷ T)
    (hi : (point OnePoint.infty ▷ T) ≫ i = point OnePoint.infty ▷ T)
    (h0 : (point (OnePoint.some 0) ▷ T) ≫ u = point (OnePoint.some 0) ▷ T)
    (hd : freeProfinite.map u - freeProfinite.map ((step ▷ T) ≫ u) =
      freeProfinite.map i - freeProfinite.map (i ≫ (step ▷ T)))
    (g : NullSection T M) :
    total h (pullNull i hi g) = total h g := by
  let w := tailSum T h g
  have hw : deltaSection T w = g := by
    exact (tailSum T h).symm_apply_apply g
  have he : tailSum T h (pullNull i hi g) = pullNull u hu w := by
    apply (deltaSection_bijective T h).injective
    rw [show deltaSection T (tailSum T h (pullNull i hi g)) = pullNull i hi g from
      (tailSum T h).symm_apply_apply _]
    rw [← hw]
    apply Subtype.ext
    change freeProfinite.map i ≫
        (w.val - freeProfinite.map (step ▷ T) ≫ w.val) =
      (freeProfinite.map u ≫ w.val) -
        freeProfinite.map (step ▷ T) ≫ freeProfinite.map u ≫ w.val
    rw [Preadditive.comp_sub, ← Category.assoc (freeProfinite.map i),
      ← Category.assoc (freeProfinite.map (step ▷ T)),
      ← freeProfinite.map_comp, ← freeProfinite.map_comp,
      ← Preadditive.sub_comp, ← Preadditive.sub_comp, hd]
  unfold total
  rw [he]
  change freeProfinite.map (point (OnePoint.some 0) ▷ T) ≫ freeProfinite.map u ≫ w.val =
    freeProfinite.map (point (OnePoint.some 0) ▷ T) ≫ w.val
  rw [← Category.assoc, ← freeProfinite.map_comp, h0]

variable {T : LightProfinite.{0}} (ν : ℕ → LocallyConstant T ℕ)
  (hs : ∀ t : T, StrictMono fun n => ν n t)

include hs in
theorem index_le (t : T) (n : ℕ) : n ≤ ν n t := by
  induction n with
  | zero => omega
  | succ n ih =>
      have h := hs t (Nat.lt_succ_self n)
      change ν n t < ν (n+1) t at h
      omega

def cut (m : ℕ) (t : T) : ℕ :=
  Nat.find (⟨m, index_le ν hs t m⟩ : ∃ n, m ≤ ν n t)

theorem cut_spec (m : ℕ) (t : T) : m ≤ ν (cut ν hs m t) t :=
  Nat.find_spec (show ∃ n, m ≤ ν n t from ⟨m, index_le ν hs t m⟩)

theorem cut_le {m n : ℕ} {t : T} (h : m ≤ ν n t) : cut ν hs m t ≤ n :=
  Nat.find_min' _ h

theorem cut_eq {m n : ℕ} {t : T} (h : m ≤ ν n t)
    (hprev : ∀ k < n, ν k t < m) : cut ν hs m t = n := by
  apply le_antisymm (cut_le ν hs h)
  by_contra hn
  exact (not_lt_of_ge (cut_spec ν hs m t)) (hprev _ (Nat.lt_of_not_ge hn))

theorem cut_locallyConstant (m : ℕ) : IsLocallyConstant (cut ν hs m) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  let n := cut ν hs m t
  have hn := cut_spec ν hs m t
  cases he : n with
  | zero =>
      filter_upwards [(ν 0).isLocallyConstant.eventually_eq t] with t' h
      change ν 0 t' = ν 0 t at h
      have hn' : m ≤ ν 0 t' := by rw [h]; simpa [n, he] using hn
      exact (cut_eq ν hs hn' (by omega)).trans he.symm
  | succ k =>
      filter_upwards [(ν k).isLocallyConstant.eventually_eq t,
        (ν (k+1)).isLocallyConstant.eventually_eq t] with t' h₁ h₂
      change ν k t' = ν k t at h₁
      change ν (k+1) t' = ν (k+1) t at h₂
      have hn' : m ≤ ν (k+1) t' := by rw [h₂]; simpa [n, he] using hn
      have hk : ν k t < m := by
        exact lt_of_not_ge (fun hh => by
          have hle := cut_le ν hs hh
          change n ≤ k at hle
          omega)
      apply Eq.trans (cut_eq ν hs hn' (fun j hj => ?_)) he.symm
      have hle : j ≤ k := by omega
      exact ((hs t').monotone hle).trans_lt (h₁.trans_lt hk)

def insertedIndex (m : ℕ) (t : T) : OnePoint ℕ :=
  if ν (cut ν hs m t) t = m then OnePoint.some (cut ν hs m t) else OnePoint.infty

theorem insertedIndex_some_iff {m k : ℕ} {t : T} :
    insertedIndex ν hs m t = OnePoint.some k ↔ ν k t = m := by
  constructor
  · intro h
    unfold insertedIndex at h
    split at h
    · rename_i he
      have hk : cut ν hs m t = k := OnePoint.coe_injective h
      exact hk ▸ he
    · exact False.elim (OnePoint.coe_ne_infty k h.symm)
  · intro hn
    have hc : cut ν hs m t = k := cut_eq ν hs hn.ge (fun j hj => by
      rw [← hn]
      exact hs t hj)
    simp [insertedIndex, hc, hn]

theorem insertedIndex_locallyConstant (m : ℕ) : IsLocallyConstant (insertedIndex ν hs m) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  filter_upwards [(cut_locallyConstant ν hs m).eventually_eq t,
    (ν (cut ν hs m t)).isLocallyConstant.eventually_eq t] with t' h₁ h₂
  change ν (cut ν hs m t) t' = ν (cut ν hs m t) t at h₂
  simp only [insertedIndex, h₁, h₂]

theorem cut_escapes (b : ℕ) : ∃ N : ℕ, ∀ m ≥ N, ∀ t : T, b ≤ cut ν hs m t := by
  obtain ⟨n, hn⟩ := (ν b).range_finite.bddAbove
  refine ⟨n+1, fun m hm t => ?_⟩
  have hb : ν b t ≤ n := hn ⟨t, rfl⟩
  have hc := cut_spec ν hs m t
  by_contra h
  have hle : cut ν hs m t ≤ b := by omega
  have hr := (hs t).monotone hle
  omega

def cutFun : Seq × T → Seq :=
  seqFun (fun m t => OnePoint.some (cut ν hs m t)) OnePoint.infty

def insertFun : Seq × T → Seq := seqFun (insertedIndex ν hs) OnePoint.infty

theorem continuous_cutFun : Continuous (cutFun ν hs) := by
  apply continuous_seqFun_infty
  · intro n
    exact OnePoint.continuous_coe.comp (cut_locallyConstant ν hs n).continuous
  · intro b
    obtain ⟨N, hN⟩ := cut_escapes ν hs b
    exact ⟨N, fun m hm t k he => (OnePoint.coe_injective he) ▸ hN m hm t⟩

theorem continuous_insertFun : Continuous (insertFun ν hs) := by
  apply continuous_seqFun_infty
  · exact fun n => (insertedIndex_locallyConstant ν hs n).continuous
  · intro b
    obtain ⟨N, hN⟩ := cut_escapes ν hs b
    refine ⟨N, fun m hm t k he => ?_⟩
    unfold insertedIndex at he
    split at he
    · exact (OnePoint.coe_injective he) ▸ hN m hm t
    · exact False.elim (OnePoint.coe_ne_infty k he.symm)

def insertMap : Seq ⊗ T ⟶ Seq ⊗ T :=
  reindex (insertFun ν hs) (continuous_insertFun ν hs)

theorem insertMap_infty :
    (point OnePoint.infty ▷ T) ≫ insertMap ν hs = point OnePoint.infty ▷ T :=
  reindex_point _ fun _ => rfl

theorem total_insert {M : LightCondAb}
    (h : IsIso ((MonoidalClosed.pre difference).app M)) (g : NullSection T M) :
    total h (pullNull (insertMap ν hs) (insertMap_infty ν hs) g) = total h g := by
  let u := reindex (cutFun ν hs) (continuous_cutFun ν hs)
  let i := insertMap ν hs
  refine total_pull h u i (reindex_point _ fun _ => rfl) (insertMap_infty ν hs) ?_ ?_ g
  · apply reindex_point
    intro t
    have hzero : cut ν hs 0 t = 0 := Nat.eq_zero_of_le_zero (cut_le ν hs (Nat.zero_le _))
    change (OnePoint.some (cut ν hs 0 t), t) = (OnePoint.some 0, t)
    rw [hzero]
  · apply sub_freeMap_eq
    rintro ⟨x, t⟩
    induction x using OnePoint.rec with
    | infty => exact Or.inl ⟨rfl, rfl⟩
    | coe m =>
        let n := cut ν hs m t
        have hmn : m ≤ ν n t := cut_spec ν hs m t
        have hprev (k : ℕ) (hk : k < n) : ν k t < m := by
          exact lt_of_not_ge (fun hh => (not_le_of_gt hk) (cut_le ν hs hh))
        by_cases he : ν n t = m
        · have hnsteps : cut ν hs (m+1) t = n+1 := by
            apply cut_eq ν hs
            · have hlt := hs t (Nat.lt_succ_self n)
              change ν n t < ν (n+1) t at hlt
              omega
            · intro k hk
              have hkn : k ≤ n := by omega
              have hle := (hs t).monotone hkn
              omega
          left
          constructor
          · change (OnePoint.some n, t) = (insertedIndex ν hs m t, t)
            simp [insertedIndex, n, show ν (cut ν hs m t) t = m from he]
          · change (OnePoint.some (cut ν hs (m+1) t), t) =
              (succFun (insertedIndex ν hs m t), t)
            simp [hnsteps, insertedIndex, show ν (cut ν hs m t) t = m from he, succFun, n]
        · have hnsteps : cut ν hs (m+1) t = n := by
            apply cut_eq ν hs (by omega)
            exact fun k hk => (hprev k hk).trans (Nat.lt_succ_self m)
          right
          constructor
          · change (OnePoint.some n, t) = (OnePoint.some (cut ν hs (m+1) t), t)
            rw [hnsteps]
          · change (insertedIndex ν hs m t, t) = (succFun (insertedIndex ν hs m t), t)
            simp [insertedIndex, show ν (cut ν hs m t) t ≠ m from he, succFun]

end

end GoldbachNullseq

end Insertion

section Blocks

open CategoryTheory CategoryTheory.MonoidalCategory Filter
open scoped Topology

namespace GoldbachNullseq

noncomputable section

def blockStart (B : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => blockStart B n + B n

theorem blockStart_strict (B : ℕ → ℕ) (hB : ∀ n, 0 < B n) :
    StrictMono (blockStart B) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [blockStart]
  have := hB n
  omega

theorem le_blockStart (B : ℕ → ℕ) (hB : ∀ n, 0 < B n) (n : ℕ) :
    n ≤ blockStart B n := by
  induction n with
  | zero => simp [blockStart]
  | succ n ih =>
      simp only [blockStart]
      have := hB n
      omega

theorem blockEnd_exists (B : ℕ → ℕ) (hB : ∀ n, 0 < B n) (m : ℕ) :
    ∃ n, m < blockStart B (n + 1) :=
  ⟨m, (Nat.lt_succ_self m).trans_le (le_blockStart B hB (m + 1))⟩

def blockAt (B : ℕ → ℕ) (hB : ∀ n, 0 < B n) (m : ℕ) : ℕ :=
  Nat.find (blockEnd_exists B hB m)

theorem blockAt_spec (B : ℕ → ℕ) (hB : ∀ n, 0 < B n) (m : ℕ) :
    blockStart B (blockAt B hB m) ≤ m ∧ m < blockStart B (blockAt B hB m + 1) := by
  refine ⟨?_, Nat.find_spec (blockEnd_exists B hB m)⟩
  cases h : blockAt B hB m with
  | zero => simp [blockStart]
  | succ n =>
      by_contra hn
      have hl : m < blockStart B (n + 1) := by omega
      have hmin : blockAt B hB m ≤ n := Nat.find_min' (blockEnd_exists B hB m) hl
      omega

theorem blockAt_eq_iff (B : ℕ → ℕ) (hB : ∀ n, 0 < B n) (m n : ℕ) :
    blockAt B hB m = n ↔ blockStart B n ≤ m ∧ m < blockStart B (n + 1) := by
  constructor
  · intro h
    simpa only [h] using blockAt_spec B hB m
  · rintro ⟨hl, hr⟩
    have hmin : blockAt B hB m ≤ n := Nat.find_min' (blockEnd_exists B hB m) hr
    apply le_antisymm hmin
    by_contra hh
    have hnext : blockAt B hB m + 1 ≤ n := by omega
    have hmono := (blockStart_strict B hB).monotone hnext
    have hright := (blockAt_spec B hB m).2
    omega

def insertIndex (B C O : ℕ → ℕ) (hB : ∀ n, 0 < B n) (m : ℕ) : ℕ :=
  let n := blockAt B hB m
  blockStart C n + O n + (m - blockStart B n)

theorem insertIndex_box (B C O : ℕ → ℕ)
    (hB : ∀ n, 0 < B n) (m : ℕ) :
    let n := blockAt B hB m
    blockStart C n + O n ≤ insertIndex B C O hB m ∧
      insertIndex B C O hB m < blockStart C n + O n + B n := by
  let n := blockAt B hB m
  have hl : blockStart B n ≤ m := (blockAt_spec B hB m).1
  have hr : m < blockStart B n + B n := (blockAt_spec B hB m).2
  change blockStart C n + O n ≤ blockStart C n + O n + (m - blockStart B n) ∧
    blockStart C n + O n + (m - blockStart B n) < blockStart C n + O n + B n
  omega

theorem blockAt_insertIndex (B C O : ℕ → ℕ)
    (hB : ∀ n, 0 < B n) (hC : ∀ n, 0 < C n) (hfit : ∀ n, O n + B n ≤ C n) (m : ℕ) :
    blockAt C hC (insertIndex B C O hB m) = blockAt B hB m := by
  let n := blockAt B hB m
  obtain ⟨hl, hr⟩ := insertIndex_box B C O hB m
  have hf := hfit n
  apply (blockAt_eq_iff C hC _ n).mpr
  change blockStart C n ≤ insertIndex B C O hB m ∧
    insertIndex B C O hB m < blockStart C n + C n
  change blockStart C n + O n ≤ insertIndex B C O hB m at hl
  change insertIndex B C O hB m < blockStart C n + O n + B n at hr
  omega

theorem insertIndex_strict (B C O : ℕ → ℕ)
    (hB : ∀ n, 0 < B n) (hC : ∀ n, 0 < C n) (hfit : ∀ n, O n + B n ≤ C n) :
    StrictMono (insertIndex B C O hB) := by
  intro m m' hmm'
  let n := blockAt B hB m
  let n' := blockAt B hB m'
  have hm : blockStart B n ≤ m ∧ m < blockStart B (n + 1) := blockAt_spec B hB m
  have hm' : blockStart B n' ≤ m' ∧ m' < blockStart B (n' + 1) := blockAt_spec B hB m'
  have hn : n ≤ n' := by
    by_contra hh
    have hb := (blockStart_strict B hB).monotone (show n' + 1 ≤ n by omega)
    omega
  change blockStart C n + O n + (m - blockStart B n) <
    blockStart C n' + O n' + (m' - blockStart B n')
  rcases Nat.eq_or_lt_of_le hn with he | ht
  · rw [he] at hm ⊢
    omega
  · have hright : m < blockStart B n + B n := hm.2
    have hnext : blockStart C n + C n ≤ blockStart C n' :=
      (blockStart_strict C hC).monotone (show n + 1 ≤ n' by omega)
    have hf := hfit n
    omega

variable {T : LightProfinite.{0}}

def blockRepeatIndex (B : ℕ → ℕ) (hB : ∀ n, 0 < B n)
    (a : ℕ → LocallyConstant T ℕ) (m : ℕ) (t : T) : Seq :=
  let n := blockAt B hB m
  if m < blockStart B n + a n t then OnePoint.some n else OnePoint.infty

theorem continuous_blockRepeat (B : ℕ → ℕ) (hB : ∀ n, 0 < B n)
    (a : ℕ → LocallyConstant T ℕ) :
    Continuous (seqFun (blockRepeatIndex B hB a) OnePoint.infty) := by
  apply continuous_seqFun_infty
  · intro m
    let n := blockAt B hB m
    exact ((a n).map (fun c =>
      if m < blockStart B n + c then OnePoint.some n else OnePoint.infty)).continuous
  · intro b
    refine ⟨blockStart B b, fun m hm t k he => ?_⟩
    dsimp only [blockRepeatIndex] at he
    split at he
    · have h := (blockAt_spec B hB m).2
      have hEq : blockAt B hB m = k := OnePoint.coe_injective he
      by_contra hh
      have hle : k + 1 ≤ b := by omega
      have hkb := (blockStart_strict B hB).monotone hle
      rw [hEq] at h
      omega
    · exact False.elim (OnePoint.coe_ne_infty k he.symm)

def repeatMap (B : ℕ → ℕ) (hB : ∀ n, 0 < B n)
    (a : ℕ → LocallyConstant T ℕ) : Seq ⊗ T ⟶ Seq ⊗ T :=
  reindex (seqFun (blockRepeatIndex B hB a) OnePoint.infty) (continuous_blockRepeat B hB a)

theorem repeatMap_infty (B : ℕ → ℕ) (hB : ∀ n, 0 < B n)
    (a : ℕ → LocallyConstant T ℕ) :
    (point OnePoint.infty ▷ T) ≫ repeatMap B hB a = point OnePoint.infty ▷ T :=
  reindex_point _ fun _ => rfl

def blockEmbedding (B C : ℕ → ℕ) (O : ℕ → LocallyConstant T ℕ)
    (hB : ∀ n, 0 < B n) (m : ℕ) : LocallyConstant T ℕ :=
  let n := blockAt B hB m
  (O n).map (fun z => blockStart C n + z + (m-blockStart B n))

theorem blockEmbedding_strict (B C : ℕ → ℕ) (O : ℕ → LocallyConstant T ℕ)
    (hB : ∀ n, 0 < B n) (hC : ∀ n, 0 < C n) (hfit : ∀ n t, O n t + B n ≤ C n)
    (t : T) : StrictMono fun n => blockEmbedding B C O hB n t :=
  insertIndex_strict B C (fun n => O n t) hB hC (fun n => hfit n t)

theorem embed_repeat_index (B C : ℕ → ℕ) (O a : ℕ → LocallyConstant T ℕ)
    (hB : ∀ n, 0 < B n) (hC : ∀ n, 0 < C n) (hfit : ∀ n t, O n t + B n ≤ C n)
    (ha : ∀ n t, a n t ≤ B n) (m : ℕ) (t : T) :
    let n := blockAt C hC m
    let left := blockStart C n + O n t
    seqFun (blockRepeatIndex B hB a) OnePoint.infty
        (insertedIndex (blockEmbedding B C O hB) (blockEmbedding_strict B C O hB hC hfit) m t, t) =
      if left ≤ m ∧ m < left + a n t then OnePoint.some n else OnePoint.infty := by
  let ν := blockEmbedding B C O hB
  let hs := blockEmbedding_strict B C O hB hC hfit
  let n := blockAt C hC m
  let left := blockStart C n + O n t
  change seqFun (blockRepeatIndex B hB a) OnePoint.infty (insertedIndex ν hs m t, t) =
    if left ≤ m ∧ m < left + a n t then OnePoint.some n else OnePoint.infty
  cases he : insertedIndex ν hs m t using OnePoint.rec with
  | infty =>
      have hinactive : ¬(left ≤ m ∧ m < left + a n t) := by
        rintro ⟨hlo, hhi⟩
        let k := blockStart B n + (m-left)
        have hap := ha n t
        have hk : blockAt B hB k = n := by
          apply (blockAt_eq_iff B hB k n).mpr
          change blockStart B n ≤ blockStart B n + (m-left) ∧
            blockStart B n + (m-left) < blockStart B n + B n
          omega
        have hν : ν k t = m := by
          change insertIndex B C (fun j => O j t) hB k = m
          simp only [insertIndex, hk]
          change left + (blockStart B n + (m-left) - blockStart B n) = m
          omega
        have hh := (insertedIndex_some_iff ν hs).mpr hν
        rw [he] at hh
        exact (OnePoint.coe_ne_infty k) hh.symm
      simp [he, hinactive, seqFun]
  | coe k =>
      have hν := (insertedIndex_some_iff ν hs).mp he
      have hk := blockAt_insertIndex B C (fun j => O j t) hB hC (fun j => hfit j t) k
      change blockAt C hC (ν k t) = blockAt B hB k at hk
      rw [hν] at hk
      have hkn : blockAt B hB k = n := hk.symm
      have hkle : blockStart B n ≤ k := by
        simpa only [hkn] using (blockAt_spec B hB k).1
      change insertIndex B C (fun j => O j t) hB k = m at hν
      simp only [insertIndex, hkn] at hν
      change left + (k-blockStart B n) = m at hν
      change blockRepeatIndex B hB a k t =
        if left ≤ m ∧ m < left + a n t then OnePoint.some n else OnePoint.infty
      have hiff : k < blockStart B n + a n t ↔ left ≤ m ∧ m < left + a n t := by omega
      simp only [blockRepeatIndex, hkn, hiff]

end

end GoldbachNullseq

end Blocks

section Weighted

open CategoryTheory CategoryTheory.MonoidalCategory

namespace GoldbachNullseq

noncomputable section

variable {T : LightProfinite.{0}} {M : LightCondAb}

def addNull (u v : NullSection T M) : NullSection T M :=
  ⟨u.val + v.val, by rw [Preadditive.comp_add, u.property, v.property, add_zero]⟩

theorem delta_add (u v : NullSection T M) :
    deltaSection T (addNull u v) = addNull (deltaSection T u) (deltaSection T v) := by
  apply Subtype.ext
  change u.val + v.val - freeProfinite.map (step ▷ T) ≫ (u.val + v.val) =
    (u.val - freeProfinite.map (step ▷ T) ≫ u.val) +
      (v.val - freeProfinite.map (step ▷ T) ≫ v.val)
  rw [Preadditive.comp_add]
  abel

theorem total_add (h : IsIso ((MonoidalClosed.pre difference).app M))
    (u v : NullSection T M) : total h (addNull u v) = total h u + total h v := by
  have he : tailSum T h (addNull u v) = addNull (tailSum T h u) (tailSum T h v) := by
    apply (deltaSection_bijective T h).injective
    rw [delta_add, show deltaSection T (tailSum T h (addNull u v)) = addNull u v from
      (tailSum T h).symm_apply_apply _, show deltaSection T (tailSum T h u) = u from
      (tailSum T h).symm_apply_apply _, show deltaSection T (tailSum T h v) = v from
      (tailSum T h).symm_apply_apply _]
  unfold total
  rw [he]
  simp only [evaluateZero, addNull, Preadditive.comp_add]

def repeatSection (B : ℕ → ℕ) (hB : ∀ n, 0 < B n)
    (a : ℕ → LocallyConstant T ℕ) (g : NullSection T M) : NullSection T M :=
  pullNull (repeatMap B hB a) (repeatMap_infty B hB a) g

theorem total_repeat_padding (h : IsIso ((MonoidalClosed.pre difference).app M))
    (g : NullSection T M) (a : ℕ → LocallyConstant T ℕ)
    (B C : ℕ → ℕ) (hB : ∀ n, 0 < B n) (hC : ∀ n, 0 < C n)
    (hBC : ∀ n, B n ≤ C n) (ha : ∀ n t, a n t ≤ B n) :
    total h (repeatSection C hC a g) = total h (repeatSection B hB a g) := by
  let O : ℕ → LocallyConstant T ℕ := fun _ => 0
  have hfit : ∀ n t, O n t + B n ≤ C n := by simpa [O] using fun n (_ : T) => hBC n
  let ν := blockEmbedding B C O hB
  let hs := blockEmbedding_strict B C O hB hC hfit
  have hmap : insertMap ν hs ≫ repeatMap B hB a = repeatMap C hC a := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, t⟩
    induction x using OnePoint.rec with
    | infty => rfl
    | coe m =>
        have he := embed_repeat_index B C O a hB hC hfit ha m t
        have hm := (blockAt_spec C hC m).1
        apply Prod.ext
        · change seqFun (blockRepeatIndex B hB a) OnePoint.infty
              (insertedIndex ν hs m t, t) = blockRepeatIndex C hC a m t
          simpa [blockRepeatIndex, O, hm] using he
        · rfl
  have he : pullNull (insertMap ν hs) (insertMap_infty ν hs) (repeatSection B hB a g) =
      repeatSection C hC a g := by
    apply Subtype.ext
    change freeProfinite.map (insertMap ν hs) ≫ freeProfinite.map (repeatMap B hB a) ≫ g.val =
      freeProfinite.map (repeatMap C hC a) ≫ g.val
    rw [← Category.assoc, ← freeProfinite.map_comp, hmap]
  rw [← he, total_insert]

def constInfty : Seq ⊗ T ⟶ Seq ⊗ T :=
  ((CompHausLike.ofHom _ ⟨fun _ => PUnit.unit, continuous_const⟩ : Seq ⟶ Point) ≫
    point OnePoint.infty) ▷ T

theorem constInfty_zero (g : NullSection T M) :
    freeProfinite.map constInfty ≫ g.val = 0 := by
  unfold constInfty
  rw [comp_whiskerRight, freeProfinite.map_comp, Category.assoc, g.property, Limits.comp_zero]

theorem total_repeat_add (h : IsIso ((MonoidalClosed.pre difference).app M))
    (g : NullSection T M) (a b : ℕ → LocallyConstant T ℕ)
    (B C : ℕ → ℕ) (hB : ∀ n, 0 < B n) (hC : ∀ n, 0 < C n)
    (ha : ∀ n t, a n t ≤ B n) (hb : ∀ n t, b n t ≤ C n) :
    let D := fun n => B n + C n
    let hD : ∀ n, 0 < D n := fun n => Nat.add_pos_left (hB n) (C n)
    total h (repeatSection D hD (a+b) g) =
      total h (repeatSection B hB a g) + total h (repeatSection C hC b g) := by
  let D := fun n => B n + C n
  have hD : ∀ n, 0 < D n := fun n => Nat.add_pos_left (hB n) (C n)
  let ν := blockEmbedding C D a hC
  have hfit : ∀ n t, a n t + C n ≤ D n := fun n t => Nat.add_le_add_right (ha n t) _
  let hs := blockEmbedding_strict C D a hC hD hfit
  let i := insertMap ν hs
  let r := i ≫ repeatMap C hC b
  have hmap :
      freeProfinite.map (repeatMap D hD (a+b)) - freeProfinite.map (repeatMap D hD a) =
        freeProfinite.map r - freeProfinite.map constInfty := by
    apply sub_freeMap_eq
    rintro ⟨x, t⟩
    induction x using OnePoint.rec with
    | infty => exact Or.inl ⟨rfl, rfl⟩
    | coe m =>
        let n := blockAt D hD m
        let K := blockStart D n
        have hK : K ≤ m := (blockAt_spec D hD m).1
        have hr : r ((↑m : Seq), t) =
            ((if K + a n t ≤ m ∧ m < K + a n t + b n t
              then OnePoint.some n else OnePoint.infty), t) := by
          apply Prod.ext
          · exact embed_repeat_index C D a b hC hD hfit hb m t
          · rfl
        have ha' : repeatMap D hD a ((↑m : Seq), t) =
            ((if m < K + a n t then OnePoint.some n else OnePoint.infty), t) := rfl
        have hab : repeatMap D hD (a+b) ((↑m : Seq), t) =
            ((if m < K + (a n t + b n t) then OnePoint.some n else OnePoint.infty), t) := rfl
        have hz : (constInfty : Seq ⊗ T ⟶ Seq ⊗ T) ((↑m : Seq), t) =
            (OnePoint.infty, t) := rfl
        rw [hr, ha', hab, hz]
        by_cases hl : m < K + a n t
        · have hs : m < K + (a n t + b n t) := by omega
          have hw : ¬(K + a n t ≤ m ∧ m < K + a n t + b n t) := by omega
          simp only [if_pos hl, if_pos hs, if_neg hw]
          exact Or.inr ⟨rfl, rfl⟩
        · by_cases hr : m < K + (a n t + b n t)
          · have hw : K + a n t ≤ m ∧ m < K + a n t + b n t := by omega
            simp only [if_neg hl, if_pos hr, if_pos hw]
            exact Or.inl ⟨rfl, rfl⟩
          · have hw : ¬(K + a n t ≤ m ∧ m < K + a n t + b n t) := by omega
            simp only [if_neg hl, if_neg hr, if_neg hw]
            exact Or.inl ⟨rfl, rfl⟩
  have hsums : repeatSection D hD (a+b) g =
      addNull (repeatSection D hD a g)
        (pullNull i (insertMap_infty ν hs) (repeatSection C hC b g)) := by
    have he := congrArg (fun hom => hom ≫ g.val) hmap
    rw [Preadditive.sub_comp, Preadditive.sub_comp, constInfty_zero g, sub_zero] at he
    have hsum := sub_eq_iff_eq_add.mp he
    apply Subtype.ext
    change freeProfinite.map (repeatMap D hD (a+b)) ≫ g.val =
      (freeProfinite.map (repeatMap D hD a) ≫ g.val) +
        freeProfinite.map i ≫ freeProfinite.map (repeatMap C hC b) ≫ g.val
    rw [← Category.assoc (freeProfinite.map i), ← freeProfinite.map_comp]
    exact hsum.trans (add_comm _ _)
  change total h (repeatSection D hD (a+b) g) = _
  rw [hsums, total_add, total_insert]
  rw [total_repeat_padding h g a B D hB hD (fun n => Nat.le_add_right _ _) ha]

def blockCapacity (a : ℕ → LocallyConstant T ℕ) (n : ℕ) :
    {k : ℕ // 0 < k ∧ ∀ t, a n t ≤ k} := by
  have h := (a n).range_finite.bddAbove
  let k := Classical.choose h
  exact ⟨k+1, Nat.zero_lt_succ _, fun t =>
    (Classical.choose_spec h ⟨t, rfl⟩).trans (Nat.le_succ _)⟩

def nonnegTotal (h : IsIso ((MonoidalClosed.pre difference).app M))
    (g : NullSection T M) (a : ℕ → LocallyConstant T ℕ) : Free (Point ⊗ T) ⟶ M :=
  total h (repeatSection (fun n => (blockCapacity a n).val)
    (fun n => (blockCapacity a n).property.1) a g)

theorem nonnegTotal_eq (h : IsIso ((MonoidalClosed.pre difference).app M))
    (g : NullSection T M) (a : ℕ → LocallyConstant T ℕ)
    (B : ℕ → ℕ) (hB : ∀ n, 0 < B n) (ha : ∀ n t, a n t ≤ B n) :
    nonnegTotal h g a = total h (repeatSection B hB a g) := by
  let C := fun n => (blockCapacity a n).val
  let D := fun n => max (B n) (C n)
  have hC : ∀ n, 0 < C n := fun n => (blockCapacity a n).property.1
  have hD : ∀ n, 0 < D n := fun n => (hB n).trans_le (le_max_left _ _)
  have hleft := total_repeat_padding h g a C D hC hD
    (fun n => le_max_right _ _) (fun n t => (blockCapacity a n).property.2 t)
  have hright := total_repeat_padding h g a B D hB hD (fun n => le_max_left _ _) ha
  exact hleft.symm.trans hright

theorem nonnegTotal_add (h : IsIso ((MonoidalClosed.pre difference).app M))
    (g : NullSection T M) (a b : ℕ → LocallyConstant T ℕ) :
    nonnegTotal h g (a+b) = nonnegTotal h g a + nonnegTotal h g b := by
  let B := fun n => (blockCapacity a n).val
  let C := fun n => (blockCapacity b n).val
  have hB : ∀ n, 0 < B n := fun n => (blockCapacity a n).property.1
  have hC : ∀ n, 0 < C n := fun n => (blockCapacity b n).property.1
  have ha : ∀ n t, a n t ≤ B n := fun n t => (blockCapacity a n).property.2 t
  have hb : ∀ n t, b n t ≤ C n := fun n t => (blockCapacity b n).property.2 t
  have hab : ∀ n t, (a+b) n t ≤ B n+C n := fun n t => Nat.add_le_add (ha n t) (hb n t)
  rw [nonnegTotal_eq h g (a+b) (fun n => B n+C n) (fun n => by have := hB n; omega) hab]
  exact total_repeat_add h g a b B C hB hC ha hb

def positive (a : ℕ → LocallyConstant T ℤ) (n : ℕ) : LocallyConstant T ℕ :=
  (a n).map Int.toNat

def negative (a : ℕ → LocallyConstant T ℤ) (n : ℕ) : LocallyConstant T ℕ :=
  (a n).map fun z => (-z).toNat

def weightedTotal (h : IsIso ((MonoidalClosed.pre difference).app M))
    (g : NullSection T M) (a : ℕ → LocallyConstant T ℤ) : Free (Point ⊗ T) ⟶ M :=
  nonnegTotal h g (positive a) - nonnegTotal h g (negative a)

theorem weightedTotal_add (h : IsIso ((MonoidalClosed.pre difference).app M))
    (g : NullSection T M) (a b : ℕ → LocallyConstant T ℤ) :
    weightedTotal h g (a+b) = weightedTotal h g a + weightedTotal h g b := by
  have he : positive (a+b) + negative a + negative b =
      negative (a+b) + positive a + positive b := by
    funext n
    apply LocallyConstant.ext
    intro t
    change (a n t + b n t).toNat + (-a n t).toNat + (-b n t).toNat =
      (-(a n t + b n t)).toNat + (a n t).toNat + (b n t).toNat
    omega
  have htotal := congrArg (nonnegTotal h g) he
  simp only [nonnegTotal_add] at htotal
  unfold weightedTotal
  rw [← sub_eq_zero] at htotal ⊢
  convert htotal using 1 <;> abel

theorem nonnegTotal_zero (h : IsIso ((MonoidalClosed.pre difference).app M))
    (g : NullSection T M) : nonnegTotal h g 0 = 0 := by
  have he := (nonnegTotal_add h g 0 0).symm
  rw [zero_add] at he
  exact add_left_cancel (he.trans (add_zero _).symm)

theorem weightedTotal_of_nonneg (h : IsIso ((MonoidalClosed.pre difference).app M))
    (g : NullSection T M) (a : ℕ → LocallyConstant T ℤ)
    (ha : ∀ n t, 0 ≤ a n t) :
    weightedTotal h g a = nonnegTotal h g (positive a) := by
  have hn : negative a = 0 := by
    funext n
    apply LocallyConstant.ext
    intro t
    change (-a n t).toNat = 0
    have := ha n t
    omega
  simp only [weightedTotal, hn, nonnegTotal_zero, sub_zero]

end

end GoldbachNullseq

end Weighted

section Naturality

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace GoldbachNullseq

noncomputable section

variable {T U : LightProfinite.{0}} {M : LightCondAb}

def pullParam (f : U ⟶ T) (g : NullSection T M) : NullSection U M :=
  ⟨freeProfinite.map (Seq ◁ f) ≫ g.val, by
    rw [← Category.assoc, ← freeProfinite.map_comp, ← whisker_exchange,
      freeProfinite.map_comp, Category.assoc, g.property, comp_zero]⟩

theorem delta_param (f : U ⟶ T) (g : NullSection T M) :
    deltaSection U (pullParam f g) = pullParam f (deltaSection T g) := by
  apply Subtype.ext
  change freeProfinite.map (Seq ◁ f) ≫ g.val -
      freeProfinite.map (step ▷ U) ≫ freeProfinite.map (Seq ◁ f) ≫ g.val =
    freeProfinite.map (Seq ◁ f) ≫ (g.val - freeProfinite.map (step ▷ T) ≫ g.val)
  rw [Preadditive.comp_sub, ← Category.assoc (freeProfinite.map (step ▷ U)),
    ← Category.assoc (freeProfinite.map (Seq ◁ f)), ← freeProfinite.map_comp,
    ← freeProfinite.map_comp, whisker_exchange]

theorem tailSum_param (h : IsIso ((MonoidalClosed.pre difference).app M))
    (f : U ⟶ T) (g : NullSection T M) :
    tailSum U h (pullParam f g) = pullParam f (tailSum T h g) := by
  apply (deltaSection_bijective U h).injective
  rw [delta_param,
    show deltaSection U (tailSum U h (pullParam f g)) = pullParam f g from
      (tailSum U h).symm_apply_apply _,
    show deltaSection T (tailSum T h g) = g from (tailSum T h).symm_apply_apply _]

theorem total_param (h : IsIso ((MonoidalClosed.pre difference).app M))
    (f : U ⟶ T) (g : NullSection T M) :
    total h (pullParam f g) = freeProfinite.map (Point ◁ f) ≫ total h g := by
  unfold total
  rw [tailSum_param]
  change freeProfinite.map (point (OnePoint.some 0) ▷ U) ≫
      freeProfinite.map (Seq ◁ f) ≫ (tailSum T h g).val =
    freeProfinite.map (Point ◁ f) ≫
      freeProfinite.map (point (OnePoint.some 0) ▷ T) ≫ (tailSum T h g).val
  rw [← Category.assoc, ← Category.assoc, ← freeProfinite.map_comp, ← freeProfinite.map_comp,
    whisker_exchange]

def pullCoeffs {A : Type} (f : U ⟶ T) (a : ℕ → LocallyConstant T A) :
    ℕ → LocallyConstant U A := fun n => (a n).comap f.hom.hom

theorem repeat_param (f : U ⟶ T) (g : NullSection T M) (a : ℕ → LocallyConstant T ℕ)
    (B : ℕ → ℕ) (hB : ∀ n, 0 < B n) :
    repeatSection B hB (pullCoeffs f a) (pullParam f g) =
      pullParam f (repeatSection B hB a g) := by
  have hmap : repeatMap B hB (pullCoeffs f a) ≫ (Seq ◁ f) =
      (Seq ◁ f) ≫ repeatMap B hB a := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, t⟩
    induction x using OnePoint.rec <;> rfl
  apply Subtype.ext
  change freeProfinite.map (repeatMap B hB (pullCoeffs f a)) ≫ freeProfinite.map (Seq ◁ f) ≫ g.val =
    freeProfinite.map (Seq ◁ f) ≫ freeProfinite.map (repeatMap B hB a) ≫ g.val
  rw [← Category.assoc, ← Category.assoc, ← freeProfinite.map_comp, ← freeProfinite.map_comp, hmap]

theorem nonnegTotal_param (h : IsIso ((MonoidalClosed.pre difference).app M))
    (f : U ⟶ T) (g : NullSection T M) (a : ℕ → LocallyConstant T ℕ) :
    nonnegTotal h (pullParam f g) (pullCoeffs f a) =
      freeProfinite.map (Point ◁ f) ≫ nonnegTotal h g a := by
  let B := fun n => (blockCapacity a n).val
  have hB : ∀ n, 0 < B n := fun n => (blockCapacity a n).property.1
  have ha : ∀ n t, (pullCoeffs f a) n t ≤ B n := fun n t =>
    (blockCapacity a n).property.2 (f t)
  rw [nonnegTotal_eq h (pullParam f g) (pullCoeffs f a) B hB ha,
    repeat_param, total_param]
  rfl

theorem weightedTotal_param (h : IsIso ((MonoidalClosed.pre difference).app M))
    (f : U ⟶ T) (g : NullSection T M) (a : ℕ → LocallyConstant T ℤ) :
    weightedTotal h (pullParam f g) (pullCoeffs f a) =
      freeProfinite.map (Point ◁ f) ≫ weightedTotal h g a := by
  unfold weightedTotal
  rw [show positive (pullCoeffs f a) = pullCoeffs f (positive a) from rfl,
    show negative (pullCoeffs f a) = pullCoeffs f (negative a) from rfl,
    nonnegTotal_param, nonnegTotal_param, Preadditive.comp_sub]

end

end GoldbachNullseq

end Naturality

section Sections

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory

namespace GoldbachNullseq

noncomputable section

theorem bijective_via {A B C D : Type*} (e : A ≃ C) (d : B ≃ D)
    {f : A → B} {g : C → D} (he : ∀ a, d (f a) = g (e a))
    (hg : Function.Bijective g) : Function.Bijective f := by
  constructor
  · intro a b hab
    apply e.injective
    apply hg.injective
    rw [← he, ← he, hab]
  · intro b
    obtain ⟨c, hc⟩ := hg.surjective (d b)
    obtain ⟨a, rfl⟩ := e.surjective c
    exact ⟨a, d.injective ((he a).trans hc)⟩

theorem pre_hom_of_iso {A B M : LightCondAb} (f : A ⟶ B) (X : LightCondAb)
    (hf : IsIso ((MonoidalClosed.pre f).app M)) :
    Function.Bijective (fun g : B ⊗ X ⟶ M => (f ▷ X) ≫ g) := by
  refine bijective_via ((ihom.adjunction B).homEquiv X M)
    ((ihom.adjunction A).homEquiv X M) ?_ ((asIso ((MonoidalClosed.pre f).app M)).homToEquiv.bijective)
  intro g
  exact (MonoidalClosed.curry_pre_app f g).symm

def braidedCurry {A X M : LightCondAb} : (A ⊗ X ⟶ M) ≃ (A ⟶ (ihom X).obj M) :=
  ((β_ A X).homCongr (Iso.refl M)).trans ((ihom.adjunction X).homEquiv A M)

theorem braidedCurry_pre {A B X M : LightCondAb} (f : A ⟶ B) (g : B ⊗ X ⟶ M) :
    braidedCurry ((f ▷ X) ≫ g) = f ≫ braidedCurry g := by
  change MonoidalClosed.curry ((β_ A X).inv ≫ ((f ▷ X) ≫ g) ≫ 𝟙 M) =
    f ≫ MonoidalClosed.curry ((β_ B X).inv ≫ g ≫ 𝟙 M)
  simp only [Category.comp_id]
  rw [← MonoidalClosed.curry_natural_left, braiding_inv_naturality_right_assoc]

def commuteFirstTwo (A X Y : LightCondAb) :
    A ⊗ (X ⊗ Y) ≅ X ⊗ (A ⊗ Y) :=
  (α_ A X Y).symm.trans ((whiskerRightIso (β_ A X) Y).trans (α_ X A Y))

theorem commuteFirstTwo_natural {A B X Y : LightCondAb} (f : A ⟶ B) :
    (f ▷ (X ⊗ Y)) ≫ (commuteFirstTwo B X Y).hom =
      (commuteFirstTwo A X Y).hom ≫ (X ◁ (f ▷ Y)) := by
  change (f ▷ (X ⊗ Y)) ≫ (α_ B X Y).inv ≫ ((β_ B X).hom ▷ Y) ≫ (α_ X B Y).hom =
    ((α_ A X Y).inv ≫ ((β_ A X).hom ▷ Y) ≫ (α_ X A Y).hom) ≫ (X ◁ (f ▷ Y))
  simp only [Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    braiding_naturality_left, comp_whiskerRight_assoc, associator_naturality_middle]

theorem iso_pre_ihom {A B M : LightCondAb} (f : A ⟶ B) (X : LightCondAb)
    (hf : IsIso ((MonoidalClosed.pre f).app M)) :
    IsIso ((MonoidalClosed.pre f).app ((ihom X).obj M)) := by
  apply iso_pre_of_points
  intro S
  let e (C : LightCondAb) : (C ⊗ Free S ⟶ (ihom X).obj M) ≃ (C ⊗ (X ⊗ Free S) ⟶ M) :=
    ((ihom.adjunction X).homEquiv _ _).symm.trans
      ((commuteFirstTwo C X (Free S)).symm.homCongr (Iso.refl M))
  refine bijective_via (e B) (e A) ?_ (pre_hom_of_iso f (X ⊗ Free S) hf)
  intro g
  change (commuteFirstTwo A X (Free S)).hom ≫
      MonoidalClosed.uncurry ((f ▷ Free S) ≫ g) ≫ 𝟙 M =
    (f ▷ (X ⊗ Free S)) ≫ (commuteFirstTwo B X (Free S)).hom ≫
      MonoidalClosed.uncurry g ≫ 𝟙 M
  rw [MonoidalClosed.uncurry_natural_left]
  simp only [Category.assoc, Category.comp_id]
  rw [← Category.assoc (commuteFirstTwo A X (Free S)).hom, ← commuteFirstTwo_natural,
    Category.assoc]

theorem iso_pre_of_hom {A B C : LightCondAb} (d : A ⟶ A) (f : B ⟶ C)
    (h : ∀ N : LightCondAb, IsIso ((MonoidalClosed.pre d).app N) →
      Function.Bijective (fun g : C ⟶ N => f ≫ g))
    {M : LightCondAb} (hM : IsIso ((MonoidalClosed.pre d).app M)) :
    IsIso ((MonoidalClosed.pre f).app M) := by
  apply iso_pre_of_points
  intro S
  refine bijective_via braidedCurry braidedCurry ?_ (h _ (iso_pre_ihom d (Free S) hM))
  exact braidedCurry_pre f

end

end GoldbachNullseq

end Sections

section TailCounts

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped Topology Classical

namespace GoldbachNullseq

noncomputable section

variable {T : LightProfinite.{0}}

def remainingCount (B : ℕ → ℕ) (a : ℕ → LocallyConstant T ℕ) (k m : ℕ) (t : T) : ℕ :=
  blockStart B k + a k t - max (blockStart B k) m

def remaining (B : ℕ → ℕ) (a : ℕ → LocallyConstant T ℕ)
    (ha : ∀ n t, a n t ≤ B n) (k : ℕ) : LocallyConstant ((Seq ⊗ T : LightProfinite.{0}) : Type) ℤ := by
  let f (m : ℕ) : LocallyConstant T ℤ := (a k).map
    (fun z => (↑(blockStart B k + z - max (blockStart B k) m) : ℤ))
  refine ⟨seqFun (fun m t => f m t) 0, ?_⟩
  apply (IsLocallyConstant.iff_continuous _).mpr
  change Continuous (seqFun (fun m t => f m t) 0)
  apply continuous_seqFun _ _ (fun m => (f m).continuous)
  intro U hU
  refine ⟨blockStart B k + B k, fun m hm t => ?_⟩
  have h := ha k t
  have hz : remainingCount B a k m t = 0 := by
    unfold remainingCount
    omega
  change (↑(remainingCount B a k m t) : ℤ) ∈ U
  rw [hz, Nat.cast_zero]
  exact mem_of_mem_nhds hU

theorem remaining_zero (B : ℕ → ℕ) (a : ℕ → LocallyConstant T ℕ)
    (ha : ∀ n t, a n t ≤ B n) (k : ℕ) (t : T) :
    remaining B a ha k ((↑(0 : ℕ) : Seq), t) = (a k t : ℤ) := by
  change (remainingCount B a k 0 t : ℤ) = _
  simp [remainingCount]

theorem remaining_diff (B : ℕ → ℕ) (a : ℕ → LocallyConstant T ℕ)
    (ha : ∀ n t, a n t ≤ B n) (hB : ∀ n, 0 < B n)
    (k m : ℕ) (t : T) :
    remaining B a ha k ((↑m : Seq), t) - remaining B a ha k ((↑(m+1) : Seq), t) =
      if blockRepeatIndex B hB a m t = (↑k : Seq) then 1 else 0 := by
  have hblock : blockStart B k ≤ m ∧ m < blockStart B k + a k t ↔
      blockRepeatIndex B hB a m t = (↑k : Seq) := by
    constructor
    · intro hm
      have h := ha k t
      have he := (blockAt_eq_iff B hB m k).mpr ⟨hm.1, by rw [blockStart]; omega⟩
      simp [blockRepeatIndex, he, hm.2]
    · dsimp only [blockRepeatIndex]
      split
      · intro he
        have he' := OnePoint.coe_injective he
        subst k
        exact ⟨(blockAt_spec B hB m).1, by assumption⟩
      · intro he
        exact False.elim (OnePoint.coe_ne_infty k he.symm)
  rw [← hblock]
  change ((remainingCount B a k m t : ℕ) : ℤ) -
      ((remainingCount B a k (m+1) t : ℕ) : ℤ) = _
  unfold remainingCount
  split <;> omega

end

end GoldbachNullseq

end TailCounts

section Coefficients

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite

namespace GoldbachNullseq

noncomputable section

abbrev prodZDiagram : Discrete ℕ ⥤ LightCondAb :=
  Discrete.functor (fun _ : ℕ => 𝟙_ LightCondAb)

abbrev ProdZ : LightCondAb := limit prodZDiagram

abbrev prodπ (n : ℕ) : ProdZ ⟶ 𝟙_ LightCondAb := limit.π prodZDiagram ⟨n⟩

-- The unit calculation is adapted from the public GasIntLightSolid proof in this repository.
private abbrev IntegerSections : LightCondAb :=
  (LightCondMod.LocallyConstant.functor ℤ).obj (ModuleCat.of ℤ ℤ)

private def unitIsoIntegerSections : (𝟙_ LightCondAb) ≅ IntegerSections :=
  (Functor.Monoidal.εIso (presheafToSheaf (coherentTopology LightProfinite.{0}) (ModuleCat ℤ))) ≪≫
    ((LightCondMod.LocallyConstant.functorIsoDiscrete ℤ).app (ModuleCat.of ℤ ℤ)).symm

private def freePoints (X : LightProfinite.{0}) (A : LightCondAb) :
    (Free X ⟶ A) ≃ A.obj.obj (op X) :=
  ((LightCondensed.freeForgetAdjunction ℤ).homEquiv X.toCondensed A).trans
    (coherentTopology LightProfinite).yonedaEquiv

private def freeGen (X : LightProfinite.{0}) : (Free X).obj.obj (op X) :=
  ((LightCondensed.freeForgetAdjunction ℤ).unit.app X.toCondensed).hom.app (op X) (𝟙 X)

private def postUnitIso (X : LightProfinite.{0}) :
    (Free X ⟶ 𝟙_ LightCondAb) ≃ (Free X ⟶ IntegerSections) where
  toFun f := f ≫ unitIsoIntegerSections.hom
  invFun f := f ≫ unitIsoIntegerSections.inv
  left_inv f := by simp
  right_inv f := by simp

def unitCoeffs (X : LightProfinite.{0}) : (Free X ⟶ 𝟙_ LightCondAb) ≃+ LocallyConstant X ℤ where
  toEquiv := (postUnitIso X).trans (freePoints X IntegerSections)
  map_add' f g := by
    change ((f + g) ≫ unitIsoIntegerSections.hom).hom.app (op X) (freeGen X) =
      (f ≫ unitIsoIntegerSections.hom).hom.app (op X) (freeGen X) +
      (g ≫ unitIsoIntegerSections.hom).hom.app (op X) (freeGen X)
    rw [Preadditive.add_comp]
    rfl

private theorem freePoints_natural {X Y : LightProfinite.{0}} (g : X ⟶ Y) {A : LightCondAb}
    (f : Free Y ⟶ A) :
    freePoints X A (freeProfinite.map g ≫ f) = A.obj.map g.op (freePoints Y A f) := by
  let adj := LightCondensed.freeForgetAdjunction ℤ
  have hn := adj.homEquiv_naturality_left
    (X' := X.toCondensed) (X := Y.toCondensed) (Y := A)
    (lightProfiniteToLightCondSet.map g) f
  have h₁ := congrArg (fun m : X.toCondensed ⟶ (LightCondensed.forget ℤ).obj A =>
    (coherentTopology LightProfinite).yonedaEquiv m) hn
  have h₂ := (coherentTopology LightProfinite).yonedaEquiv_naturality
    (adj.homEquiv Y.toCondensed A f) g
  exact h₁.trans h₂.symm

theorem unitCoeffs_natural {X Y : LightProfinite.{0}} (g : X ⟶ Y) (f : Free Y ⟶ 𝟙_ LightCondAb) :
    unitCoeffs X (freeProfinite.map g ≫ f) = (unitCoeffs Y f).comap g.hom.hom := by
  change freePoints X IntegerSections ((freeProfinite.map g ≫ f) ≫ unitIsoIntegerSections.hom) =
    IntegerSections.obj.map g.op (freePoints Y IntegerSections (f ≫ unitIsoIntegerSections.hom))
  rw [Category.assoc, freePoints_natural]

/-- The free and Yoneda adjunctions, respecting addition of sheaf sections. -/
def freeSectionEquiv (X : LightProfinite.{0}) (A : LightCondAb) :
    (Free X ⟶ A) ≃+ A.obj.obj (op X) where
  toEquiv := freePoints X A
  map_add' f g := by
    change (f + g).hom.app (op X) (freeGen X) =
      f.hom.app (op X) (freeGen X) + g.hom.app (op X) (freeGen X)
    rfl

theorem freeSectionEquiv_natural {X Y : LightProfinite.{0}} {A : LightCondAb}
    (g : X ⟶ Y) (f : Free Y ⟶ A) :
    freeSectionEquiv X A (freeProfinite.map g ≫ f) = A.obj.map g.op (freeSectionEquiv Y A f) :=
  freePoints_natural g f

theorem freeSectionEquiv_postcomp {X : LightProfinite.{0}} {A B : LightCondAb}
    (f : Free X ⟶ A) (g : A ⟶ B) :
    freeSectionEquiv X B (f ≫ g) = g.hom.app (op X) (freeSectionEquiv X A f) := by
  change (f ≫ g).hom.app (op X) (freeGen X) =
    g.hom.app (op X) (f.hom.app (op X) (freeGen X))
  rfl

private def familyAt {A B : LightCondAb}
    (Φ : ∀ X : LightProfinite.{0}, (Free X ⟶ A) →+ (Free X ⟶ B)) (X : LightProfinite.{0}) :
    (A.obj.obj (op X)) →+ (B.obj.obj (op X)) :=
  (freeSectionEquiv X B).toAddMonoidHom.comp ((Φ X).comp (freeSectionEquiv X A).symm.toAddMonoidHom)

private theorem familyAt_apply {A B : LightCondAb}
    (Φ : ∀ X : LightProfinite.{0}, (Free X ⟶ A) →+ (Free X ⟶ B))
    (X : LightProfinite.{0}) (f : Free X ⟶ A) :
    familyAt Φ X (freeSectionEquiv X A f) = freeSectionEquiv X B (Φ X f) := by
  change freeSectionEquiv X B (Φ X ((freeSectionEquiv X A).symm (freeSectionEquiv X A f))) = _
  rw [AddEquiv.symm_apply_apply]

/-- A natural additive operation on probes by free modules is a map of sheaves. -/
def homOfFreeSections {A B : LightCondAb}
    (Φ : ∀ X : LightProfinite.{0}, (Free X ⟶ A) →+ (Free X ⟶ B))
    (hΦ : ∀ {X Y : LightProfinite.{0}} (g : X ⟶ Y) (f : Free Y ⟶ A),
      Φ X (freeProfinite.map g ≫ f) = freeProfinite.map g ≫ Φ Y f) : A ⟶ B :=
  ⟨{ app := fun X => ModuleCat.ofHom
       { toFun := familyAt Φ X.unop
         map_add' := (familyAt Φ X.unop).map_add
         map_smul' := fun c a => map_intCast_smul (familyAt Φ X.unop) ℤ ℤ c a }
     naturality := by
       intro X Y g
       apply ConcreteCategory.hom_ext
       intro x
       obtain ⟨f, rfl⟩ := (freeSectionEquiv X.unop A).surjective x
       change familyAt Φ Y.unop (A.obj.map g (freeSectionEquiv X.unop A f)) =
         B.obj.map g (familyAt Φ X.unop (freeSectionEquiv X.unop A f))
       have hn := freeSectionEquiv_natural g.unop f
       simp only [Quiver.Hom.op_unop] at hn
       rw [← hn, familyAt_apply, hΦ, familyAt_apply]
       simpa only [Quiver.Hom.op_unop] using freeSectionEquiv_natural g.unop (Φ X.unop f) }⟩

theorem homOfFreeSections_spec {A B : LightCondAb}
    (Φ : ∀ X : LightProfinite.{0}, (Free X ⟶ A) →+ (Free X ⟶ B))
    (hΦ : ∀ {X Y : LightProfinite.{0}} (g : X ⟶ Y) (f : Free Y ⟶ A),
      Φ X (freeProfinite.map g ≫ f) = freeProfinite.map g ≫ Φ Y f)
    (X : LightProfinite.{0}) (f : Free X ⟶ A) :
    f ≫ homOfFreeSections Φ hΦ = Φ X f := by
  apply (freeSectionEquiv X B).injective
  rw [freeSectionEquiv_postcomp]
  exact familyAt_apply Φ X f

theorem hom_ext_freeSections {A B : LightCondAb} {f g : A ⟶ B}
    (h : ∀ (X : LightProfinite.{0}) (u : Free X ⟶ A), u ≫ f = u ≫ g) : f = g := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨u, rfl⟩ := (freeSectionEquiv X.unop A).surjective x
  rw [← freeSectionEquiv_postcomp, ← freeSectionEquiv_postcomp, h]

def prodCoeffs (X : LightProfinite.{0}) : (Free X ⟶ ProdZ) ≃+ (ℕ → LocallyConstant X ℤ) where
  toFun f n := unitCoeffs X (f ≫ prodπ n)
  invFun a := limit.lift prodZDiagram
    (Cone.mk (Free X) (Discrete.natTrans (fun n => (unitCoeffs X).symm (a n.as))))
  left_inv f := by
    apply limit.hom_ext
    rintro ⟨n⟩
    simp
  right_inv a := by
    funext n
    simp
  map_add' f g := by
    funext n
    change unitCoeffs X ((f + g) ≫ prodπ n) =
      unitCoeffs X (f ≫ prodπ n) + unitCoeffs X (g ≫ prodπ n)
    rw [Preadditive.add_comp, map_add]

theorem prodCoeffs_apply (X : LightProfinite.{0}) (f : Free X ⟶ ProdZ) (n : ℕ) :
    prodCoeffs X f n = unitCoeffs X (f ≫ prodπ n) := rfl

theorem prodCoeffs_natural {X Y : LightProfinite.{0}} (g : X ⟶ Y) (f : Free Y ⟶ ProdZ) :
    prodCoeffs X (freeProfinite.map g ≫ f) =
      fun n => (prodCoeffs Y f n).comap g.hom.hom := by
  funext n
  rw [prodCoeffs_apply, prodCoeffs_apply, Category.assoc, unitCoeffs_natural]

theorem prodCoeffs_natural_apply {X Y : LightProfinite.{0}} (g : X ⟶ Y) (f : Free Y ⟶ ProdZ)
    (n : ℕ) (x : X) : prodCoeffs X (freeProfinite.map g ≫ f) n x = prodCoeffs Y f n (g x) := by
  rw [prodCoeffs_natural]
  rfl

theorem prodCoeffs_symm_natural {X Y : LightProfinite.{0}} (g : X ⟶ Y)
    (a : ℕ → LocallyConstant Y ℤ) :
    freeProfinite.map g ≫ (prodCoeffs Y).symm a =
      (prodCoeffs X).symm (fun n => (a n).comap g.hom.hom) := by
  apply (prodCoeffs X).injective
  rw [prodCoeffs_natural, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end

end GoldbachNullseq

end Coefficients

section DiracGeometry

open CategoryTheory CategoryTheory.MonoidalCategory Filter
open scoped Topology Classical

namespace GoldbachNullseq

noncomputable section

variable {T : LightProfinite.{0}}

def clipFrom (m : ℕ) : Seq → Seq
  | OnePoint.infty => OnePoint.infty
  | OnePoint.some n => if m ≤ n then OnePoint.some n else OnePoint.infty

private theorem continuous_clipFrom (m : ℕ) : Continuous (clipFrom m) := by
  apply (OnePoint.continuous_iff_from_nat _).mpr
  have hbase : Tendsto (fun n : ℕ => (↑n : Seq)) atTop (𝓝 (OnePoint.infty : Seq)) :=
    (OnePoint.continuous_iff_from_nat id).mp continuous_id
  refine hbase.congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  change (↑n : Seq) = if m ≤ n then OnePoint.some n else OnePoint.infty
  simp [hn]

private def diracTailFun (f : T ⟶ Seq) : Seq × T → Seq :=
  seqFun (fun m t => clipFrom m (f t)) OnePoint.infty

private theorem continuous_diracTailFun (f : T ⟶ Seq) : Continuous (diracTailFun f) := by
  apply continuous_seqFun_infty
  · intro m
    exact (continuous_clipFrom m).comp (ConcreteCategory.hom f).continuous
  · refine fun b => ⟨b, fun m hm t k he => ?_⟩
    change clipFrom m (f t) = (↑k : Seq) at he
    induction hft : f t using OnePoint.rec with
    | infty =>
      rw [hft] at he
      exact False.elim (OnePoint.coe_ne_infty k he.symm)
    | coe n =>
      rw [hft] at he
      change (if m ≤ n then OnePoint.some n else OnePoint.infty) = OnePoint.some k at he
      split at he
      · have hk := OnePoint.coe_injective he
        omega
      · exact False.elim (OnePoint.coe_ne_infty k he.symm)

def diracTailMap (f : T ⟶ Seq) : Seq ⊗ T ⟶ Seq ⊗ T :=
  reindex (diracTailFun f) (continuous_diracTailFun f)

theorem diracTailMap_infty (f : T ⟶ Seq) :
    (point OnePoint.infty ▷ T) ≫ diracTailMap f = point OnePoint.infty ▷ T :=
  reindex_point _ fun _ => rfl

def diracGraph (f : T ⟶ Seq) : Point ⊗ T ⟶ Seq ⊗ T :=
  CompHausLike.ofHom _ ⟨fun z => (f z.2, z.2),
    ((ConcreteCategory.hom f).continuous.comp continuous_snd).prodMk continuous_snd⟩

theorem diracTailMap_zero (f : T ⟶ Seq) :
    (point (OnePoint.some 0) ▷ T) ≫ diracTailMap f = diracGraph f := by
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨⟩, t⟩
  apply Prod.ext
  · change clipFrom 0 (f t) = f t
    induction f t using OnePoint.rec <;> simp [clipFrom]
  · rfl

def diracCoeffs (f : T ⟶ Seq) (n : ℕ) : LocallyConstant T ℤ :=
  let U : Set T := f ⁻¹' ({(↑n : Seq)} : Set Seq)
  have ho : IsOpen ({(↑n : Seq)} : Set Seq) := by
    simpa using (OnePoint.isOpenMap_coe {n} (isOpen_discrete {n}))
  have hU : IsClopen U := ⟨isClosed_singleton.preimage (ConcreteCategory.hom f).continuous,
    ho.preimage (ConcreteCategory.hom f).continuous⟩
  (LocallyConstant.ofIsClopen hU).map (fun i => if i = 0 then 1 else 0)

@[simp] theorem diracCoeffs_apply (f : T ⟶ Seq) (n : ℕ) (t : T) :
    diracCoeffs f n t = if f t = (↑n : Seq) then 1 else 0 := by
  classical
  by_cases h : f t = (↑n : Seq) <;> simp [diracCoeffs, LocallyConstant.ofIsClopen, h]

end

end GoldbachNullseq

end DiracGeometry

section Eta

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace GoldbachNullseq

noncomputable section

abbrev coordDelta (n : ℕ) : LocallyConstant Seq ℤ := diracCoeffs (𝟙 Seq) n

open scoped Classical in
theorem coordDelta_apply (n : ℕ) (x : Seq) :
    coordDelta n x = if x = (↑n : Seq) then 1 else 0 := diracCoeffs_apply (𝟙 Seq) n x

theorem coordDelta_infty (n : ℕ) : coordDelta n OnePoint.infty = 0 := by
  classical
  rw [coordDelta_apply, ite_eq_right (OnePoint.infty_ne_coe n)]

def etaLift : Free Seq ⟶ ProdZ := (prodCoeffs Seq).symm coordDelta

theorem etaLift_coeffs : prodCoeffs Seq etaLift = coordDelta :=
  (prodCoeffs Seq).apply_symm_apply _

theorem etaLift_vanishes : base ≫ etaLift = 0 := by
  apply (prodCoeffs Point).injective
  rw [map_zero]
  funext n
  apply LocallyConstant.ext
  intro t
  change prodCoeffs Point (freeProfinite.map (point OnePoint.infty) ≫ etaLift) n t = 0
  rw [prodCoeffs_natural_apply]
  change prodCoeffs Seq etaLift n OnePoint.infty = 0
  rw [etaLift_coeffs, coordDelta_infty]

def eta : P ⟶ ProdZ := cokernel.desc base etaLift etaLift_vanishes

theorem eta_π : cokernel.π base ≫ eta = etaLift :=
  cokernel.π_desc _ _ _

theorem eta_base_coeffs : prodCoeffs Seq (cokernel.π base ≫ eta) = coordDelta := by
  rw [eta_π, etaLift_coeffs]

end

end GoldbachNullseq

end Eta

section Dirac

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped Classical

namespace GoldbachNullseq

noncomputable section

variable {T : LightProfinite.{0}} {M : LightCondAb}

private def oneBlock : ℕ → ℕ := fun _ => 1

private theorem oneBlock_pos (n : ℕ) : 0 < oneBlock n := Nat.one_pos

private theorem blockStart_oneBlock (n : ℕ) : blockStart oneBlock n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [blockStart, ih, oneBlock]

private theorem blockAt_oneBlock (m : ℕ) : blockAt oneBlock oneBlock_pos m = m := by
  apply (blockAt_eq_iff oneBlock oneBlock_pos m m).2
  simp only [blockStart_oneBlock, le_refl, Nat.lt_succ_self, and_self]

private def diracRepeatMap (f : T ⟶ Seq) : Seq ⊗ T ⟶ Seq ⊗ T :=
  repeatMap oneBlock oneBlock_pos (positive (diracCoeffs f))

private theorem diracRepeatMap_apply (f : T ⟶ Seq) (m : ℕ) (t : T) :
    diracRepeatMap f (OnePoint.some m, t) =
      (if f t = (↑m : Seq) then OnePoint.some m else OnePoint.infty, t) := by
  apply Prod.ext
  · change blockRepeatIndex oneBlock oneBlock_pos (positive (diracCoeffs f)) m t = _
    simp only [blockRepeatIndex, blockAt_oneBlock, blockStart_oneBlock, positive,
      LocallyConstant.map_apply, Function.comp_apply, diracCoeffs_apply]
    by_cases h : f t = (↑m : Seq) <;> simp [h]
  · rfl

private theorem diracTail_difference (f : T ⟶ Seq) :
    freeProfinite.map (diracTailMap f) - freeProfinite.map ((step ▷ T) ≫ diracTailMap f) =
      freeProfinite.map (diracRepeatMap f) - freeProfinite.map (constInfty : Seq ⊗ T ⟶ Seq ⊗ T) := by
  apply sub_freeMap_eq
  rintro ⟨x, t⟩
  induction x using OnePoint.rec with
  | infty => exact Or.inl ⟨rfl, rfl⟩
  | coe m =>
    have hr := diracRepeatMap_apply f m t
    change ((clipFrom m (f t), t) = diracRepeatMap f (OnePoint.some m, t) ∧
        (clipFrom (m+1) (f t), t) = (OnePoint.infty, t)) ∨
      ((clipFrom m (f t), t) = (clipFrom (m+1) (f t), t) ∧
        diracRepeatMap f (OnePoint.some m, t) = (OnePoint.infty, t))
    rw [hr]
    induction hft : f t using OnePoint.rec with
    | infty =>
      simp [clipFrom, (OnePoint.coe_ne_infty m).symm]
    | coe n =>
      by_cases he : n = m
      · subst n
        simp [clipFrom, show ¬ m + 1 ≤ m by omega]
      · have hnotpoint : (↑n : Seq) ≠ (↑m : Seq) := fun hx => he (OnePoint.coe_injective hx)
        have hsame : m ≤ n ↔ m + 1 ≤ n := by omega
        simp [clipFrom, hnotpoint, hsame]
        exact Or.inr rfl

theorem weightedTotal_dirac (h : IsIso ((MonoidalClosed.pre difference).app M))
    (g : NullSection T M) (f : T ⟶ Seq) :
    weightedTotal h g (diracCoeffs f) = freeProfinite.map (diracGraph f) ≫ g.val := by
  have hn : ∀ n t, 0 ≤ diracCoeffs f n t := by
    intro n t
    rw [diracCoeffs_apply]
    split <;> decide
  have hb : ∀ n t, positive (diracCoeffs f) n t ≤ oneBlock n := by
    intro n t
    simp only [positive, LocallyConstant.map_apply, Function.comp_apply, diracCoeffs_apply, oneBlock]
    split <;> decide
  rw [weightedTotal_of_nonneg h g _ hn, nonnegTotal_eq h g _ oneBlock oneBlock_pos hb]
  let w := pullNull (diracTailMap f) (diracTailMap_infty f) g
  have hw : deltaSection T w = repeatSection oneBlock oneBlock_pos (positive (diracCoeffs f)) g := by
    apply Subtype.ext
    change freeProfinite.map (diracTailMap f) ≫ g.val -
        freeProfinite.map (step ▷ T) ≫ (freeProfinite.map (diracTailMap f) ≫ g.val) =
      freeProfinite.map (diracRepeatMap f) ≫ g.val
    rw [← Category.assoc (freeProfinite.map (step ▷ T)), ← freeProfinite.map_comp,
      ← Preadditive.sub_comp, diracTail_difference, Preadditive.sub_comp, constInfty_zero g,
      sub_zero]
  have htail : tailSum T h (repeatSection oneBlock oneBlock_pos (positive (diracCoeffs f)) g) = w := by
    apply (deltaSection_bijective T h).injective
    rw [show deltaSection T (tailSum T h _) = _ from (tailSum T h).symm_apply_apply _, hw]
  unfold total
  rw [htail]
  change freeProfinite.map (point (OnePoint.some 0) ▷ T) ≫
      freeProfinite.map (diracTailMap f) ≫ g.val = _
  rw [← Category.assoc, ← freeProfinite.map_comp, diracTailMap_zero]

end

end GoldbachNullseq

end Dirac

section Parametric

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace GoldbachNullseq

noncomputable section

def seqFst (S : LightProfinite.{0}) : Seq ⊗ S ⟶ Seq :=
  CompHausLike.ofHom _ ⟨Prod.fst, continuous_fst⟩

def pointSnd (S : LightProfinite.{0}) : Point ⊗ S ⟶ S :=
  CompHausLike.ofHom _ ⟨Prod.snd, continuous_snd⟩

def pointPair (S : LightProfinite.{0}) : S ⟶ Point ⊗ S :=
  CompHausLike.ofHom _ ⟨fun s => (PUnit.unit, s), continuous_const.prodMk continuous_id⟩

theorem pointPair_natural {S T : LightProfinite.{0}} (f : S ⟶ T) :
    f ≫ pointPair T = pointPair S ≫ (Point ◁ f) :=
  ConcreteCategory.hom_ext _ _ fun _ => rfl

def paramNull {M : LightCondAb} (S : LightProfinite.{0}) (g : P ⟶ M) : NullSection S M :=
  ⟨freeProfinite.map (seqFst S) ≫ cokernel.π base ≫ g, by
    let p : Point ⊗ S ⟶ Point := CompHausLike.ofHom _ ⟨fun _ => PUnit.unit, continuous_const⟩
    have he : (point OnePoint.infty ▷ S) ≫ seqFst S = p ≫ point OnePoint.infty :=
      ConcreteCategory.hom_ext _ _ fun _ => rfl
    rw [← Category.assoc, ← freeProfinite.map_comp, he, freeProfinite.map_comp p,
      Category.assoc, cokernel.condition_assoc, zero_comp, comp_zero]⟩

theorem paramNull_param {M : LightCondAb} {S T : LightProfinite.{0}}
    (f : S ⟶ T) (g : P ⟶ M) : pullParam f (paramNull T g) = paramNull S g := by
  apply Subtype.ext
  change freeProfinite.map (Seq ◁ f) ≫ freeProfinite.map (seqFst T) ≫
      cokernel.π base ≫ g = freeProfinite.map (seqFst S) ≫ cokernel.π base ≫ g
  have he : (Seq ◁ f) ≫ seqFst T = seqFst S := ConcreteCategory.hom_ext _ _ fun _ => rfl
  rw [← Category.assoc, ← freeProfinite.map_comp, he]

def parameterSum {M : LightCondAb} (h : IsIso ((MonoidalClosed.pre difference).app M))
    (g : P ⟶ M) (S : LightProfinite.{0}) (a : ℕ → LocallyConstant S ℤ) : Free S ⟶ M :=
  freeProfinite.map (pointPair S) ≫ weightedTotal h (paramNull S g) a

theorem parameterSum_add {M : LightCondAb} (h : IsIso ((MonoidalClosed.pre difference).app M))
    (g : P ⟶ M) (S : LightProfinite.{0}) (a b : ℕ → LocallyConstant S ℤ) :
    parameterSum h g S (a+b) = parameterSum h g S a + parameterSum h g S b := by
  unfold parameterSum
  rw [weightedTotal_add, Preadditive.comp_add]

theorem parameterSum_natural {M : LightCondAb} (h : IsIso ((MonoidalClosed.pre difference).app M))
    (g : P ⟶ M) {S T : LightProfinite.{0}} (f : S ⟶ T) (a : ℕ → LocallyConstant T ℤ) :
    parameterSum h g S (pullCoeffs f a) = freeProfinite.map f ≫ parameterSum h g T a := by
  unfold parameterSum
  rw [← paramNull_param f g, weightedTotal_param, ← Category.assoc, ← freeProfinite.map_comp,
    ← pointPair_natural, freeProfinite.map_comp, Category.assoc]

end

end GoldbachNullseq

end Parametric

section Universal

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace GoldbachNullseq

noncomputable section

def sectionSum {M : LightCondAb} (h : IsIso ((MonoidalClosed.pre difference).app M))
    (g : P ⟶ M) (S : LightProfinite.{0}) : (Free S ⟶ ProdZ) →+ (Free S ⟶ M) where
  toFun x := parameterSum h g S (prodCoeffs S x)
  map_zero' := by
    change parameterSum h g S (prodCoeffs S 0) = 0
    rw [map_zero]
    have he := parameterSum_add h g S 0 0
    rw [zero_add] at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  map_add' x y := by
    change parameterSum h g S (prodCoeffs S (x+y)) =
      parameterSum h g S (prodCoeffs S x) + parameterSum h g S (prodCoeffs S y)
    rw [map_add, parameterSum_add]

theorem sectionSum_natural {M : LightCondAb} (h : IsIso ((MonoidalClosed.pre difference).app M))
    (g : P ⟶ M) {S T : LightProfinite.{0}} (f : S ⟶ T) (x : Free T ⟶ ProdZ) :
    sectionSum h g S (freeProfinite.map f ≫ x) = freeProfinite.map f ≫ sectionSum h g T x := by
  change parameterSum h g S (prodCoeffs S (freeProfinite.map f ≫ x)) = _
  rw [prodCoeffs_natural]
  exact parameterSum_natural h g f (prodCoeffs T x)

def sumMap {M : LightCondAb} (h : IsIso ((MonoidalClosed.pre difference).app M))
    (g : P ⟶ M) : ProdZ ⟶ M := homOfFreeSections (sectionSum h g) (sectionSum_natural h g)

theorem sumMap_spec {M : LightCondAb} (h : IsIso ((MonoidalClosed.pre difference).app M))
    (g : P ⟶ M) (S : LightProfinite.{0}) (a : Free S ⟶ ProdZ) :
    a ≫ sumMap h g = parameterSum h g S (prodCoeffs S a) :=
  homOfFreeSections_spec _ _ S a

theorem eta_sumMap {M : LightCondAb} (h : IsIso ((MonoidalClosed.pre difference).app M))
    (g : P ⟶ M) : eta ≫ sumMap h g = g := by
  apply (cancel_epi (cokernel.π base)).mp
  rw [← Category.assoc, sumMap_spec, eta_base_coeffs]
  unfold parameterSum
  change freeProfinite.map (pointPair Seq) ≫
    weightedTotal h (paramNull Seq g) (diracCoeffs (𝟙 Seq)) = _
  rw [weightedTotal_dirac]
  change freeProfinite.map (pointPair Seq) ≫ freeProfinite.map (diracGraph (𝟙 Seq)) ≫
    freeProfinite.map (seqFst Seq) ≫ cokernel.π base ≫ g = _
  have hgraph : pointPair Seq ≫ diracGraph (𝟙 Seq) ≫ seqFst Seq = 𝟙 Seq :=
    ConcreteCategory.hom_ext _ _ fun _ => rfl
  rw [← Category.assoc (freeProfinite.map (diracGraph (𝟙 Seq))),
    ← freeProfinite.map_comp, ← Category.assoc (freeProfinite.map (pointPair Seq)),
    ← freeProfinite.map_comp, hgraph, freeProfinite.map_id, Category.id_comp]

variable {T : LightProfinite.{0}}

def castCoeffs (a : ℕ → LocallyConstant T ℕ) : ℕ → LocallyConstant T ℤ :=
  fun n => (a n).map Int.ofNat

def remainingProbe (B : ℕ → ℕ) (a : ℕ → LocallyConstant T ℕ)
    (ha : ∀ n t, a n t ≤ B n) : NullSection T ProdZ :=
  ⟨(prodCoeffs (Seq ⊗ T)).symm (remaining B a ha), by
    apply (prodCoeffs (Point ⊗ T)).injective
    rw [map_zero]
    funext n
    apply LocallyConstant.ext
    intro x
    rw [prodCoeffs_natural_apply, AddEquiv.apply_symm_apply]
    rfl⟩

theorem remainingProbe_zero (B : ℕ → ℕ) (a : ℕ → LocallyConstant T ℕ)
    (ha : ∀ n t, a n t ≤ B n) :
    freeProfinite.map (point (OnePoint.some 0) ▷ T) ≫ (remainingProbe B a ha).val =
      (prodCoeffs (Point ⊗ T)).symm (castCoeffs (pullCoeffs (pointSnd T) a)) := by
  apply (prodCoeffs (Point ⊗ T)).injective
  funext n
  apply LocallyConstant.ext
  intro x
  rw [prodCoeffs_natural_apply]
  change prodCoeffs (Seq ⊗ T) ((prodCoeffs (Seq ⊗ T)).symm (remaining B a ha)) n
      ((↑(0 : ℕ) : Seq), x.2) = _
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, remaining_zero]
  rfl

theorem remainingProbe_delta (B : ℕ → ℕ) (a : ℕ → LocallyConstant T ℕ)
    (ha : ∀ n t, a n t ≤ B n) (hB : ∀ n, 0 < B n) :
    deltaSection T (remainingProbe B a ha) = repeatSection B hB a (paramNull T eta) := by
  classical
  apply Subtype.ext
  let e := (prodCoeffs (Seq ⊗ T)).symm (remaining B a ha)
  let r := repeatMap B hB a
  change e - freeProfinite.map (step ▷ T) ≫ e = freeProfinite.map r ≫
    freeProfinite.map (seqFst T) ≫ cokernel.π base ≫ eta
  rw [← Category.assoc (freeProfinite.map r), ← freeProfinite.map_comp]
  apply (prodCoeffs (Seq ⊗ T)).injective
  rw [map_sub]
  funext n
  apply LocallyConstant.ext
  intro z
  change prodCoeffs (Seq ⊗ T) e n z -
      prodCoeffs (Seq ⊗ T) (freeProfinite.map (step ▷ T) ≫ e) n z = _
  rw [prodCoeffs_natural_apply (step ▷ T), prodCoeffs_natural_apply (r ≫ seqFst T),
    eta_base_coeffs]
  dsimp only [e]
  rw [AddEquiv.apply_symm_apply]
  rcases z with ⟨x, t⟩
  induction x using OnePoint.rec with
  | infty =>
    change (0 : ℤ) - 0 = coordDelta n OnePoint.infty
    exact (sub_self (0 : ℤ)).trans (coordDelta_infty n).symm
  | coe m =>
    change remaining B a ha n ((↑m : Seq), t) -
      remaining B a ha n ((↑(m+1) : Seq), t) = coordDelta n (blockRepeatIndex B hB a m t)
    rw [remaining_diff B a ha hB, coordDelta_apply]

def postNull {M N : LightCondAb} (k : M ⟶ N) (s : NullSection T M) : NullSection T N :=
  ⟨s.val ≫ k, by rw [← Category.assoc, s.property, zero_comp]⟩

theorem eta_injective_aux {M : LightCondAb}
    (h : IsIso ((MonoidalClosed.pre difference).app M)) (k : ProdZ ⟶ M)
    (hk : eta ≫ k = 0) (a : ℕ → LocallyConstant T ℕ) :
    (prodCoeffs T).symm (castCoeffs a) ≫ k = 0 := by
  let B := fun n => (blockCapacity a n).val
  have hB : ∀ n, 0 < B n := fun n => (blockCapacity a n).property.1
  have ha : ∀ n t, a n t ≤ B n := fun n => (blockCapacity a n).property.2
  let u := remainingProbe B a ha
  have hd : (deltaSection T (postNull k u)).val = 0 := by
    change u.val ≫ k - freeProfinite.map (step ▷ T) ≫ u.val ≫ k = 0
    rw [← Category.assoc (freeProfinite.map (step ▷ T)), ← Preadditive.sub_comp]
    change (deltaSection T u).val ≫ k = 0
    rw [remainingProbe_delta B a ha hB]
    change (freeProfinite.map (repeatMap B hB a) ≫ freeProfinite.map (seqFst T) ≫
      cokernel.π base ≫ eta) ≫ k = 0
    simp only [Category.assoc, hk, comp_zero]
  let z : NullSection T M := ⟨0, comp_zero⟩
  have hz : deltaSection T (postNull k u) = deltaSection T z := by
    apply Subtype.ext
    rw [hd]
    change (0 : Free (Seq ⊗ T) ⟶ M) = 0 - (freeProfinite.map (step ▷ T) ≫ 0)
    simp
  have hu : u.val ≫ k = 0 := congrArg Subtype.val ((deltaSection_bijective T h).injective hz)
  apply_fun (fun f => freeProfinite.map (pointPair T) ≫
    freeProfinite.map (point (OnePoint.some 0) ▷ T) ≫ f) at hu
  rw [← Category.assoc (freeProfinite.map (point (OnePoint.some 0) ▷ T))] at hu
  change freeProfinite.map (pointPair T) ≫
    (freeProfinite.map (point (OnePoint.some 0) ▷ T) ≫ (remainingProbe B a ha).val) ≫ k = _ at hu
  rw [remainingProbe_zero, ← Category.assoc (freeProfinite.map (pointPair T)),
    prodCoeffs_symm_natural] at hu
  have hcoeff : (fun n => (castCoeffs (pullCoeffs (pointSnd T) a) n).comap
      (pointPair T).hom.hom) = castCoeffs a := by
    funext n
    apply LocallyConstant.ext
    intro t
    rfl
  simpa only [hcoeff, comp_zero] using hu

theorem eta_injective {M : LightCondAb} (h : IsIso ((MonoidalClosed.pre difference).app M)) :
    Function.Injective (fun k : ProdZ ⟶ M => eta ≫ k) := by
  intro k l he
  change eta ≫ k = eta ≫ l at he
  apply sub_eq_zero.mp
  have hk : eta ≫ (k-l) = 0 := by rw [Preadditive.comp_sub, he, sub_self]
  apply hom_ext_freeSections
  intro T x
  obtain ⟨a, rfl⟩ := (prodCoeffs T).symm.surjective x
  have ha : a = castCoeffs (positive a) - castCoeffs (negative a) := by
    funext n
    apply LocallyConstant.ext
    intro t
    change a n t = ((a n t).toNat : ℤ) - ((-a n t).toNat : ℤ)
    omega
  nth_rw 1 [ha]
  rw [map_sub, Preadditive.sub_comp, eta_injective_aux h (k-l) hk,
    eta_injective_aux h (k-l) hk, sub_zero, comp_zero]

theorem isIso_eta {M : LightCondAb} (h : IsIso ((MonoidalClosed.pre difference).app M)) :
    IsIso ((MonoidalClosed.pre eta).app M) := by
  apply iso_pre_of_hom difference eta _ h
  intro N hN
  exact ⟨eta_injective hN, fun g => ⟨sumMap hN g, eta_sumMap hN g⟩⟩

end

end GoldbachNullseq

end Universal

theorem Conjectures.Goldbach.GasSolidificationNullseq : (let ι : LightProfinite.of PUnit ⟶ LightProfinite.NatUnionInfty := CategoryTheory.ConcreteCategory.ofHom ⟨fun _ => (OnePoint.infty : LightProfinite.NatUnionInfty), continuous_const⟩; let F := CategoryTheory.Functor.comp lightProfiniteToLightCondSet (LightCondensed.free ℤ); let i := F.map ι; let shiftFun : LightProfinite.NatUnionInfty → LightProfinite.NatUnionInfty := fun x => match x with | OnePoint.infty => OnePoint.infty | OnePoint.some n => OnePoint.some (n + 1); let hcont : Continuous shiftFun := (LightProfinite.continuous_iff_convergent shiftFun).mpr (((LightProfinite.continuous_iff_convergent (id : LightProfinite.NatUnionInfty → LightProfinite.NatUnionInfty)).mp continuous_id).comp (Filter.tendsto_add_atTop_nat 1)); let S : LightProfinite.NatUnionInfty ⟶ LightProfinite.NatUnionInfty := CategoryTheory.ConcreteCategory.ofHom ⟨shiftFun, hcont⟩; let hιS : CategoryTheory.CategoryStruct.comp ι S = ι := CategoryTheory.ConcreteCategory.hom_ext _ _ (fun _ => rfl); let hcond : CategoryTheory.CategoryStruct.comp i (CategoryTheory.CategoryStruct.comp (F.map S) (CategoryTheory.Limits.cokernel.π i)) = 0 := (CategoryTheory.Category.assoc _ _ _).symm.trans ((congrArg (fun f => CategoryTheory.CategoryStruct.comp f (CategoryTheory.Limits.cokernel.π i)) ((F.map_comp ι S).symm.trans (congrArg F.map hιS))).trans (CategoryTheory.Limits.cokernel.condition i)); let P := CategoryTheory.Limits.cokernel i; let shiftP := CategoryTheory.Limits.cokernel.desc i (CategoryTheory.CategoryStruct.comp (F.map S) (CategoryTheory.Limits.cokernel.π i)) hcond; let solidOp := CategoryTheory.CategoryStruct.id P - shiftP; let prodZ := CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor (fun _ : ℕ => CategoryTheory.MonoidalCategory.tensorUnit LightCondAb)); ∃ η : P ⟶ prodZ, ∀ M : LightCondAb, CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre solidOp).app M) → CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre η).app M)) := by
  change ∃ η : GoldbachNullseq.P ⟶ GoldbachNullseq.ProdZ, ∀ M : LightCondAb,
    CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre GoldbachNullseq.difference).app M) →
    CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre η).app M)
  exact ⟨GoldbachNullseq.eta, fun _ h => GoldbachNullseq.isIso_eta h⟩
