import Mathlib.Condensed.Discrete.Module
import Mathlib.Condensed.Light.Functors
import Mathlib.Condensed.Light.Monoidal
import Mathlib.Condensed.Light.InternallyProjective
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.Topology.Category.LightProfinite.Sequence
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite

noncomputable section

namespace IntLightLC

abbrev F : LightProfinite.{0} ⥤ LightCondAb :=
  lightProfiniteToLightCondSet ⋙ LightCondensed.free ℤ

abbrev U : LightCondAb := 𝟙_ LightCondAb

private abbrev LC : LightCondAb :=
  (LightCondMod.LocallyConstant.functor ℤ).obj (ModuleCat.of ℤ ℤ)

private def unitIso : U ≅ LC :=
  (Functor.Monoidal.εIso (presheafToSheaf (coherentTopology LightProfinite.{0}) (ModuleCat ℤ))) ≪≫
    ((LightCondMod.LocallyConstant.functorIsoDiscrete ℤ).app (ModuleCat.of ℤ ℤ)).symm

private def points (X : LightProfinite.{0}) (A : LightCondAb) :
    (F.obj X ⟶ A) ≃ A.obj.obj (op X) :=
  ((LightCondensed.freeForgetAdjunction ℤ).homEquiv X.toCondensed A).trans
    (coherentTopology LightProfinite).yonedaEquiv

private def gen (X : LightProfinite.{0}) : (F.obj X).obj.obj (op X) :=
  ((LightCondensed.freeForgetAdjunction ℤ).unit.app X.toCondensed).hom.app (op X) (𝟙 X)

private def post (X : LightProfinite.{0}) : (F.obj X ⟶ U) ≃ (F.obj X ⟶ LC) where
  toFun f := f ≫ unitIso.hom
  invFun f := f ≫ unitIso.inv
  left_inv f := by simp
  right_inv f := by simp

def equiv (X : LightProfinite.{0}) : (F.obj X ⟶ U) ≃+ LocallyConstant X ℤ where
  toEquiv := (post X).trans (points X LC)
  map_add' f g := by
    change ((f + g) ≫ unitIso.hom).hom.app (op X) (gen X) =
      (f ≫ unitIso.hom).hom.app (op X) (gen X) + (g ≫ unitIso.hom).hom.app (op X) (gen X)
    rw [Preadditive.add_comp]
    rfl

private theorem points_precomp {X Y : LightProfinite.{0}} (g : X ⟶ Y) {A : LightCondAb}
    (f : F.obj Y ⟶ A) :
    points X A (F.map g ≫ f) = A.obj.map g.op (points Y A f) := by
  let adj := LightCondensed.freeForgetAdjunction ℤ
  have hn := adj.homEquiv_naturality_left
    (X' := X.toCondensed) (X := Y.toCondensed) (Y := A)
    (lightProfiniteToLightCondSet.map g) f
  have h₁ := congrArg (fun m : X.toCondensed ⟶ (LightCondensed.forget ℤ).obj A =>
    (coherentTopology LightProfinite).yonedaEquiv m) hn
  have h₂ := (coherentTopology LightProfinite).yonedaEquiv_naturality
    (adj.homEquiv Y.toCondensed A f) g
  exact h₁.trans h₂.symm
theorem equiv_precomp {X Y : LightProfinite.{0}} (g : X ⟶ Y) (f : F.obj Y ⟶ U) :
    equiv X (F.map g ≫ f) = LocallyConstant.comap g.hom.hom (equiv Y f) := by
  change points X LC ((F.map g ≫ f) ≫ unitIso.hom) =
    LC.obj.map g.op (points Y LC (f ≫ unitIso.hom))
  rw [Category.assoc, points_precomp]

end IntLightLC

end

end

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace IntLightTransfer

noncomputable section

abbrev F : LightProfinite.{0} ⥤ LightCondAb :=
  lightProfiniteToLightCondSet ⋙ LightCondensed.free ℤ

abbrev U : LightCondAb := 𝟙_ LightCondAb

variable (ev : (X : LightProfinite.{0}) → (F.obj X ⟶ U) ≃+ LocallyConstant X ℤ)

def prodEquiv (X S : LightProfinite.{0}) :
    (F.obj X ⊗ F.obj S ⟶ U) ≃+ LocallyConstant (X × S) ℤ where
  toFun f := ev (X ⊗ S) ((Functor.Monoidal.μIso F X S).inv ≫ f)
  invFun a := (Functor.Monoidal.μIso F X S).hom ≫ (ev (X ⊗ S)).symm a
  left_inv f := by simp
  right_inv a := by
    exact (congrArg (ev (X ⊗ S)) ((Functor.Monoidal.μIso F X S).inv_hom_id_assoc
      ((ev (X ⊗ S)).symm a))).trans ((ev (X ⊗ S)).apply_symm_apply a)
  map_add' f g := by
    rw [Preadditive.comp_add]
    exact (ev (X ⊗ S)).map_add _ _

variable (hnat : ∀ {X Y : LightProfinite.{0}} (j : X ⟶ Y) (f : F.obj Y ⟶ U) (x : X),
  ev X (F.map j ≫ f) x = ev Y f (j x))

include ev hnat

theorem prodEquiv_pre {X Y : LightProfinite.{0}} (S : LightProfinite.{0}) (j : X ⟶ Y)
    (f : F.obj Y ⊗ F.obj S ⟶ U) (x : X) (t : S) :
    prodEquiv ev X S ((F.map j ▷ F.obj S) ≫ f) (x, t) =
      prodEquiv ev Y S f (j x, t) := by
  change ev (X ⊗ S) ((Functor.Monoidal.μIso F X S).inv ≫ (F.map j ▷ F.obj S) ≫ f) (x, t) = _
  have h : (Functor.Monoidal.μIso F X S).inv ≫ (F.map j ▷ F.obj S) =
      F.map (j ▷ S) ≫ (Functor.Monoidal.μIso F Y S).inv :=
    Functor.OplaxMonoidal.δ_natural_left F j S
  rw [← Category.assoc, h, Category.assoc]
  exact hnat (j ▷ S) _ (x, t)

theorem sectionwise (N S : LightProfinite.{0}) (t : N) (i : LightProfinite.of PUnit ⟶ N)
    (s : N ⟶ N) (hi : ∀ y, i y = t)
    (solve : ∀ g : {a : LocallyConstant (N × S) ℤ // ∀ y, a (t,y) = 0},
      ∃! h : {a : LocallyConstant (N × S) ℤ // ∀ y, a (t,y) = 0},
        ∀ (n : N) (y : S), h.1 (n,y) - h.1 (s n,y) = g.1 (n,y))
    (g : F.obj N ⊗ F.obj S ⟶ U) (hg : (F.map i ▷ F.obj S) ≫ g = 0) :
    ∃! h : F.obj N ⊗ F.obj S ⟶ U,
      (F.map i ▷ F.obj S) ≫ h = 0 ∧ h - (F.map s ▷ F.obj S) ≫ h = g := by
  let e := prodEquiv ev N S
  let e₀ := prodEquiv ev (LightProfinite.of PUnit) S
  have vanish (h : F.obj N ⊗ F.obj S ⟶ U) :
      (F.map i ▷ F.obj S) ≫ h = 0 ↔ ∀ y, e h (t, y) = 0 := by
    constructor
    · intro hh y
      have hx := prodEquiv_pre ev hnat S i h PUnit.unit y
      rw [hh, map_zero, hi] at hx
      exact hx.symm
    · intro hh
      apply e₀.injective
      rw [map_zero]
      apply LocallyConstant.ext
      rintro ⟨x, y⟩
      refine (prodEquiv_pre ev hnat S i h x y).trans ?_
      change e h (i x, y) = 0
      rw [hi]
      exact hh y
  have delta (h : F.obj N ⊗ F.obj S ⟶ U) :
      h - (F.map s ▷ F.obj S) ≫ h = g ↔
        ∀ (n : N) (y : S), e h (n,y) - e h (s n,y) = e g (n,y) := by
    constructor
    · intro hEq n y
      have hx := congrArg (fun k => e k (n,y)) hEq
      change e (h - (F.map s ▷ F.obj S) ≫ h) (n,y) = _ at hx
      rw [map_sub] at hx
      change e h (n,y) - e ((F.map s ▷ F.obj S) ≫ h) (n,y) = _ at hx
      rwa [show e ((F.map s ▷ F.obj S) ≫ h) (n,y) = e h (s n,y) from
        prodEquiv_pre ev hnat S s h n y] at hx
    · intro hx
      apply e.injective
      rw [map_sub]
      apply LocallyConstant.ext
      rintro ⟨n, y⟩
      change e h (n,y) - e ((F.map s ▷ F.obj S) ≫ h) (n,y) = e g (n,y)
      rw [show e ((F.map s ▷ F.obj S) ≫ h) (n,y) = e h (s n,y) from
        prodEquiv_pre ev hnat S s h n y]
      exact hx n y
  obtain ⟨a, ha, hu⟩ := solve ⟨e g, (vanish g).mp hg⟩
  refine ⟨e.symm a.val, ⟨(vanish _).mpr ?_, (delta _).mpr ?_⟩, ?_⟩
  · simpa only [AddEquiv.apply_symm_apply] using a.property
  · simpa only [AddEquiv.apply_symm_apply] using ha
  · intro h hh
    apply e.injective
    rw [AddEquiv.apply_symm_apply]
    exact congrArg Subtype.val (hu ⟨e h, (vanish h).mp hh.1⟩ ((delta h).mp hh.2))

end
end IntLightTransfer

end

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory

namespace IntLightReduction

theorem isoPreOfPoints (P U : LightCondAb) (φ : P ⟶ P)
    (h : ∀ S : LightProfinite, Function.Bijective
      (fun f : P ⊗ (LightCondensed.free ℤ).obj S.toCondensed ⟶ U => (φ ▷ _) ≫ f)) :
    IsIso ((MonoidalClosed.pre φ).app U) := by
  let α := (MonoidalClosed.pre φ).app U
  have appIso (S : LightProfinite) : IsIso (α.hom.app ⟨S⟩) := by
    apply (ConcreteCategory.isIso_iff_bijective _).2
    let e := LightCondensed.ihomPoints ℤ P U S
    have natty (f : P ⊗ (LightCondensed.free ℤ).obj S.toCondensed ⟶ U) :
        (α.hom.app ⟨S⟩) (e.symm f) = e.symm ((φ ▷ _) ≫ f) := by
      dsimp only [e]
      rw [LightCondensed.ihomPoints_symm_apply, LightCondensed.ihomPoints_symm_apply]
      erw [
        ← MonoidalClosed.curry_pre_app φ f, Adjunction.homEquiv_naturality_right,
        GrothendieckTopology.yonedaEquiv_comp]
      rfl
    constructor
    · intro x y hxy
      obtain ⟨a, rfl⟩ := e.symm.surjective x
      obtain ⟨b, rfl⟩ := e.symm.surjective y
      rw [natty, natty] at hxy
      exact congrArg e.symm ((h S).1 (e.symm.injective hxy))
    · intro y
      obtain ⟨b, rfl⟩ := e.symm.surjective y
      obtain ⟨a, ha⟩ := (h S).2 b
      exact ⟨e.symm a, (natty a).trans (congrArg e.symm ha)⟩
  have : IsIso ((sheafToPresheaf (coherentTopology LightProfinite) (ModuleCat ℤ)).map α) := by
    change IsIso α.hom
    exact (NatTrans.isIso_iff_isIso_app _).2 fun S => appIso S.unop
  exact isIso_of_reflects_iso α (sheafToPresheaf _ _)

theorem mappedCokernelStep {Z X U : LightCondAb} (i : Z ⟶ X) (s : X ⟶ X)
    (hc : i ≫ (s ≫ cokernel.π i) = 0) (F : LightCondAb ⥤ LightCondAb)
    [F.Additive] [PreservesColimit (parallelPair i 0) F]
    (h : ∀ g : F.obj X ⟶ U, F.map i ≫ g = 0 →
      ∃! w : F.obj X ⟶ U, F.map i ≫ w = 0 ∧ w - F.map s ≫ w = g) :
    let shiftP := cokernel.desc i (s ≫ cokernel.π i) hc
    Function.Bijective (fun f : F.obj (cokernel i) ⟶ U => F.map (𝟙 _ - shiftP) ≫ f) := by
  let q := cokernel.π i
  let t := cokernel.desc i (s ≫ q) hc
  have qt : q ≫ t = s ≫ q := cokernel.π_desc _ _ _
  let eiso := PreservesCokernel.iso F i
  have eqp : F.map q = cokernel.π (F.map i) ≫ eiso.inv := by
    apply (cancel_mono eiso.hom).1
    rw [Category.assoc, eiso.inv_hom_id, Category.comp_id]
    exact PreservesCokernel.π_iso_hom F i
  have epiq : Epi (F.map q) := by rw [eqp]; infer_instance
  have kills (f : F.obj (cokernel i) ⟶ U) : F.map i ≫ (F.map q ≫ f) = 0 := by
    rw [← Category.assoc, ← F.map_comp, cokernel.condition, F.map_zero, zero_comp]
  have commute (f : F.obj (cokernel i) ⟶ U) :
      F.map q ≫ (F.map (𝟙 _ - t) ≫ f) = (F.map q ≫ f) - F.map s ≫ (F.map q ≫ f) := by
    rw [F.map_sub, F.map_id, Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub,
      ← Category.assoc (F.map q) (F.map t), ← F.map_comp, qt, F.map_comp, Category.assoc]
  change Function.Bijective (fun f : F.obj (cokernel i) ⟶ U => F.map (𝟙 _ - t) ≫ f)
  constructor
  · intro a b hab
    change F.map (𝟙 _ - t) ≫ a = F.map (𝟙 _ - t) ≫ b at hab
    obtain ⟨w, _, hu⟩ := h _ (kills (F.map (𝟙 _ - t) ≫ a))
    have hwa := hu _ ⟨kills a, (commute a).symm⟩
    have hwb := hu _ ⟨kills b, (commute b).symm.trans (congrArg (fun y => F.map q ≫ y) hab.symm)⟩
    exact (cancel_epi (F.map q)).1 (hwa.trans hwb.symm)
  · intro g
    obtain ⟨w, ⟨hw, he⟩, _⟩ := h _ (kills g)
    let k := eiso.hom ≫ cokernel.desc (F.map i) w hw
    have hk : F.map q ≫ k = w := by
      dsimp only [k, eiso, q]
      rw [← Category.assoc, PreservesCokernel.π_iso_hom, cokernel.π_desc]
    refine ⟨k, (cancel_epi (F.map q)).1 ?_⟩
    change F.map q ≫ (F.map (𝟙 _ - t) ≫ k) = F.map q ≫ g
    rw [commute, hk, he]

theorem reduce {Z X : LightCondAb} (i : Z ⟶ X) (s : X ⟶ X)
    (hc : i ≫ (s ≫ cokernel.π i) = 0)
    (h : ∀ (S : LightProfinite) (g : X ⊗ (LightCondensed.free ℤ).obj S.toCondensed ⟶ 𝟙_ LightCondAb),
      (i ▷ _) ≫ g = 0 →
      ∃! w : X ⊗ (LightCondensed.free ℤ).obj S.toCondensed ⟶ 𝟙_ LightCondAb,
        (i ▷ _) ≫ w = 0 ∧ w - (s ▷ _) ≫ w = g) :
    IsIso ((MonoidalClosed.pre (𝟙 (cokernel i) - cokernel.desc i (s ≫ cokernel.π i) hc)).app
      (𝟙_ LightCondAb)) := by
  apply isoPreOfPoints
  intro S
  let F := tensorRight ((LightCondensed.free ℤ).obj S.toCondensed)
  let : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  let : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
  exact mappedCokernelStep i s hc F (h S)

end IntLightReduction

end

section

open Filter
open scoped Topology BigOperators
namespace IntLightTail

abbrev E (S : LightProfinite.{0}) :=
  {f : LocallyConstant (LightProfinite.NatUnionInfty × S) ℤ //
    ∀ s : S, f (OnePoint.infty, s) = 0}

def skip (j : ℕ) : LightProfinite.NatUnionInfty → LightProfinite.NatUnionInfty
  | OnePoint.infty => OnePoint.infty
  | OnePoint.some n => OnePoint.some (n + j)

abbrev shiftVal := skip 1

private theorem skip_zero (x : LightProfinite.NatUnionInfty) : skip 0 x = x := by
  cases x <;> rfl

private theorem skip_shift (j : ℕ) (x : LightProfinite.NatUnionInfty) :
    skip j (shiftVal x) = skip (j + 1) x := by
  cases x <;> simp [skip, shiftVal, Nat.add_comm, Nat.add_left_comm]

private theorem shift_skip (j : ℕ) (x : LightProfinite.NatUnionInfty) :
    shiftVal (skip j x) = skip (j + 1) x := by
  cases x <;> simp [skip, shiftVal, Nat.add_assoc]

private theorem continuous_skip (j : ℕ) : Continuous (skip j) :=
  (LightProfinite.continuous_iff_convergent _).2
    (((LightProfinite.continuous_iff_convergent
      (id : LightProfinite.NatUnionInfty → LightProfinite.NatUnionInfty)).1 continuous_id).comp
      (tendsto_add_atTop_nat j))

private theorem shift_kills {S : LightProfinite.{0}} (e : E S) :
    ∃ B : ℕ, ∀ (x : LightProfinite.NatUnionInfty) (s : S), e.1 (skip B x, s) = 0 := by
  let bad : Set (LightProfinite.NatUnionInfty × S) := {x | e.1 x ≠ 0}
  have hc : IsClosed bad := (e.1.isLocallyConstant ({0} : Set ℤ)).isClosed_compl
  have hp : IsClosed (Prod.fst '' bad) := isClosedMap_fst_of_compactSpace _ hc
  have hinf : (OnePoint.infty : LightProfinite.NatUnionInfty) ∉ Prod.fst '' bad := by
    rintro ⟨⟨u, s⟩, hbad, hfst⟩
    change u = OnePoint.infty at hfst
    change e.1 (u, s) ≠ 0 at hbad
    subst u
    exact hbad (e.2 s)
  have ht : Tendsto (fun n : ℕ => (OnePoint.some n : LightProfinite.NatUnionInfty))
      atTop (𝓝 (OnePoint.infty : LightProfinite.NatUnionInfty)) :=
    (LightProfinite.continuous_iff_convergent
      (id : LightProfinite.NatUnionInfty → LightProfinite.NatUnionInfty)).1 continuous_id
  obtain ⟨B, hB⟩ := eventually_atTop.1 (ht.eventually (hp.isOpen_compl.mem_nhds hinf))
  refine ⟨B, fun x s => ?_⟩
  cases x with
  | none => exact e.2 s
  | some n =>
    change e.1 (OnePoint.some (n + B), s) = 0
    by_contra h
    exact hB (n + B) (by omega) ⟨(OnePoint.some (n + B), s), h, rfl⟩

private def pull {S : LightProfinite.{0}} (e : E S) (j : ℕ) :
    LocallyConstant (LightProfinite.NatUnionInfty × S) ℤ :=
  LocallyConstant.comap ⟨fun z => (skip j z.1, z.2),
    ((continuous_skip j).comp continuous_fst).prodMk continuous_snd⟩ e.1

private def acc {S : LightProfinite.{0}} (e : E S) (B : ℕ) :
    LocallyConstant (LightProfinite.NatUnionInfty × S) ℤ :=
  ∑ j ∈ Finset.range B, pull e j

private theorem acc_apply {S : LightProfinite.{0}} (e : E S) (B : ℕ)
    (x : LightProfinite.NatUnionInfty) (s : S) :
    acc e B (x, s) = ∑ j ∈ Finset.range B, e.1 (skip j x, s) :=
  map_sum (LocallyConstant.evalAddMonoidHom (x, s)) _ _

theorem solve (S : LightProfinite.{0}) (e : E S) :
    ∃! f : E S, ∀ (n : LightProfinite.NatUnionInfty) (s : S),
      f.1 (n, s) - f.1 (shiftVal n, s) = e.1 (n, s) := by
  obtain ⟨B, hB⟩ := shift_kills e
  have hzero (s : S) : acc e B (OnePoint.infty, s) = 0 := by
    rw [acc_apply]
    exact Finset.sum_eq_zero (fun j _ => e.2 s)
  let f : E S := ⟨acc e B, hzero⟩
  have hf (n : LightProfinite.NatUnionInfty) (s : S) :
      f.1 (n, s) - f.1 (shiftVal n, s) = e.1 (n, s) := by
    change acc e B (n, s) - acc e B (shiftVal n, s) = _
    rw [acc_apply e B n s, acc_apply e B (shiftVal n) s]
    simp only [skip_shift]
    have h := (Finset.sum_range_succ (fun j => e.1 (skip j n, s)) B).symm.trans
      (Finset.sum_range_succ' (fun j => e.1 (skip j n, s)) B)
    simp only [skip_zero, hB, add_zero] at h
    omega
  refine ⟨f, hf, ?_⟩
  intro g hg
  let d : E S := ⟨g.1 - f.1, fun s => by
    change g.1 (OnePoint.infty, s) - f.1 (OnePoint.infty, s) = 0
    rw [g.2 s, f.2 s, sub_self]⟩
  have hd (n : LightProfinite.NatUnionInfty) (s : S) :
      d.1 (n,s) = d.1 (shiftVal n,s) := by
    change g.1 (n,s) - f.1 (n,s) = g.1 (shiftVal n,s) - f.1 (shiftVal n,s)
    have h₁ := hg n s
    have h₂ := hf n s
    omega
  have hiter (j : ℕ) (n : LightProfinite.NatUnionInfty) (s : S) :
      d.1 (n, s) = d.1 (skip j n, s) := by
    induction j with
    | zero => rw [skip_zero]
    | succ j ih => exact ih.trans (by simpa only [shift_skip] using hd (skip j n) s)
  obtain ⟨T, hT⟩ := shift_kills d
  apply Subtype.ext
  apply LocallyConstant.ext
  rintro ⟨n, s⟩
  exact sub_eq_zero.mp ((hiter T n s).trans (hT n s))

end IntLightTail

end

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem Conjectures.Goldbach.GasIntLightSolid : (let ι : LightProfinite.of PUnit ⟶ LightProfinite.NatUnionInfty := CategoryTheory.ConcreteCategory.ofHom ⟨fun _ => (OnePoint.infty : LightProfinite.NatUnionInfty), continuous_const⟩; let F := CategoryTheory.Functor.comp lightProfiniteToLightCondSet (LightCondensed.free ℤ); let i := F.map ι; let shiftFun : LightProfinite.NatUnionInfty → LightProfinite.NatUnionInfty := fun x => match x with | OnePoint.infty => OnePoint.infty | OnePoint.some n => OnePoint.some (n + 1); let hcont : Continuous shiftFun := (LightProfinite.continuous_iff_convergent shiftFun).mpr (((LightProfinite.continuous_iff_convergent (id : LightProfinite.NatUnionInfty → LightProfinite.NatUnionInfty)).mp continuous_id).comp (Filter.tendsto_add_atTop_nat 1)); let S : LightProfinite.NatUnionInfty ⟶ LightProfinite.NatUnionInfty := CategoryTheory.ConcreteCategory.ofHom ⟨shiftFun, hcont⟩; let hιS : CategoryTheory.CategoryStruct.comp ι S = ι := CategoryTheory.ConcreteCategory.hom_ext _ _ (fun _ => rfl); let hcond : CategoryTheory.CategoryStruct.comp i (CategoryTheory.CategoryStruct.comp (F.map S) (CategoryTheory.Limits.cokernel.π i)) = 0 := (CategoryTheory.Category.assoc _ _ _).symm.trans ((congrArg (fun f => CategoryTheory.CategoryStruct.comp f (CategoryTheory.Limits.cokernel.π i)) ((F.map_comp ι S).symm.trans (congrArg F.map hιS))).trans (CategoryTheory.Limits.cokernel.condition i)); let shiftP := CategoryTheory.Limits.cokernel.desc i (CategoryTheory.CategoryStruct.comp (F.map S) (CategoryTheory.Limits.cokernel.π i)) hcond; CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre (CategoryTheory.CategoryStruct.id (CategoryTheory.Limits.cokernel i) - shiftP)).app (CategoryTheory.MonoidalCategory.tensorUnit LightCondAb))) := by
  intro ι F i shiftFun hcont S hιS hcond shiftP
  apply IntLightReduction.reduce i (F.map S) hcond
  have hnat {X Y : LightProfinite.{0}} (j : X ⟶ Y) (f : IntLightLC.F.obj Y ⟶ IntLightLC.U)
      (x : X) : IntLightLC.equiv X (IntLightLC.F.map j ≫ f) x = IntLightLC.equiv Y f (j x) :=
    congrArg (fun a : LocallyConstant X ℤ => a x) (IntLightLC.equiv_precomp j f)
  intro T g hg
  refine IntLightTransfer.sectionwise IntLightLC.equiv (fun j f x => hnat j f x)
    LightProfinite.NatUnionInfty T OnePoint.infty ι S (fun _ => rfl) ?_ g hg
  intro e
  exact IntLightTail.solve T e
