import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.Condensed.Discrete.Characterization
import Mathlib.Condensed.Solid
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Category.Profinite.Extend

open CategoryTheory CategoryTheory.Limits Opposite

namespace GoldbachSolidFp

noncomputable section

private def representedDiscrete (X : CompHaus.{0}) [DiscreteTopology X] :
    X.toCondensed ≅ (Condensed.discrete (Type 1)).obj (ULift.{1} X) := by
  let e (S : CompHaus.{0}ᵒᵖ) : ULift.{1} (S.unop ⟶ X) ≃ LocallyConstant S.unop (ULift.{1} X) :=
    { toFun := fun f =>
        (⟨f.down, (IsLocallyConstant.iff_continuous f.down).mpr f.down.hom.hom.continuous⟩ :
          LocallyConstant S.unop X).map ULift.up
      invFun := fun f => ⟨CompHausLike.ofHom _ (f.map ULift.down)⟩
      left_inv := fun f => ULift.ext (ConcreteCategory.hom_ext _ _ fun _ => rfl)
      right_inv := fun f => LocallyConstant.ext fun _ => rfl }
  let i : X.toCondensed.obj ≅ (CondensedSet.LocallyConstant.functor.obj (ULift.{1} X)).obj :=
    NatIso.ofComponents (fun S => (e S).toIso) (fun f => rfl)
  have j : X.toCondensed ≅ CondensedSet.LocallyConstant.functor.obj (ULift.{1} X) :=
    (fullyFaithfulSheafToPresheaf _ _).preimageIso i
  exact j ≪≫ CondensedSet.LocallyConstant.iso.app _

private def freeCommutesDiscrete (R : Type 1) [Ring R] :
    Condensed.discrete (Type 1) ⋙ Condensed.free R ≅ ModuleCat.free R ⋙ Condensed.discrete (ModuleCat R) := by
  let adj₁ := (Condensed.discreteUnderlyingAdj (Type 1)).comp (Condensed.freeForgetAdjunction R)
  let adj₂ := (ModuleCat.adj R).comp (Condensed.discreteUnderlyingAdj (ModuleCat R))
  exact adj₁.leftAdjointUniq adj₂

private def discreteUnderlying (R : Type 1) [Ring R] (M : ModuleCat.{1} R) :
    (Condensed.forget R).obj ((Condensed.discrete (ModuleCat R)).obj M) ≅
      (Condensed.discrete (Type 1)).obj M := by
  let i := (Condensed.forget R).mapIso ((CondensedMod.LocallyConstant.functorIsoDiscrete R).app M).symm
  exact i ≪≫ Iso.refl _ ≪≫ CondensedSet.LocallyConstant.iso.app M

private def finiteModel (A : Type 1) [Finite A] : FintypeCat.{0} := by
  letI := Fintype.ofFinite A
  exact FintypeCat.of (Fin (Fintype.card A))

private def finiteModelEquiv (A : Type 1) [Finite A] : A ≃ ULift.{1} (finiteModel A) := by
  letI := Fintype.ofFinite A
  exact (Fintype.equivFin A).trans Equiv.ulift.symm

private def discreteModuleRepresented (R : Type 1) [Ring R] (M : ModuleCat.{1} R) [Finite M] :
    (Condensed.forget R).obj ((Condensed.discrete (ModuleCat R)).obj M) ≅
      (FintypeCat.toProfinite.obj (finiteModel M)).toCondensed := by
  let Y := FintypeCat.toProfinite.obj (finiteModel M)
  let _ : DiscreteTopology (profiniteToCompHaus.obj Y) := ⟨rfl⟩
  exact discreteUnderlying R M ≪≫
    (Condensed.discrete (Type 1)).mapIso (finiteModelEquiv M).toIso ≪≫
    (representedDiscrete (profiniteToCompHaus.obj Y)).symm

private def finiteFreeDiscrete (R : Type 1) [Ring R] (T : FintypeCat.{0}) :
    (Condensed.finFree R).obj T ≅
      (Condensed.discrete (ModuleCat R)).obj ((ModuleCat.free R).obj (ULift.{1} T)) := by
  let Y := FintypeCat.toProfinite.obj T
  let _ : DiscreteTopology (profiniteToCompHaus.obj Y) := ⟨rfl⟩
  exact (Condensed.free R).mapIso (representedDiscrete (profiniteToCompHaus.obj Y)) ≪≫
    (freeCommutesDiscrete R).app (ULift.{1} T)

private theorem finiteFreeUnderlying (R : Type 1) [Ring R] [Finite R] (T : FintypeCat.{0}) :
    Finite ((ModuleCat.free R).obj (ULift.{1} T)) := by
  change Finite (ULift.{1} T →₀ R)
  exact Finite.of_equiv (ULift.{1} T → R) Finsupp.equivFunOnFinite.symm

private def finiteFreeSpace (R : Type 1) [Ring R] [Finite R] (T : FintypeCat.{0}) : FintypeCat.{0} := by
  let _ : Finite ((ModuleCat.free R).obj (ULift.{1} T)) := finiteFreeUnderlying R T
  exact finiteModel ((ModuleCat.free R).obj (ULift.{1} T))

private def finiteFreeRepresented (R : Type 1) [Ring R] [Finite R] (T : FintypeCat.{0}) :
    (Condensed.forget R).obj ((Condensed.finFree R).obj T) ≅
      (FintypeCat.toProfinite.obj (finiteFreeSpace R T)).toCondensed := by
  let _ : Finite ((ModuleCat.free R).obj (ULift.{1} T)) := finiteFreeUnderlying R T
  exact (Condensed.forget R).mapIso (finiteFreeDiscrete R T) ≪≫
    discreteModuleRepresented R ((ModuleCat.free R).obj (ULift.{1} T))

end

end GoldbachSolidFp

namespace GoldbachSolidFp

noncomputable section

variable (R : Type 1) [Ring R]

-- Restrict the pointwise right Kan extension to the system of finite quotients.
private abbrev quotientCone (S : Profinite.{0}) :
    Cone (S.fintypeDiagram ⋙ Condensed.finFree R) :=
  ((Functor.RightExtension.mk (Condensed.profiniteSolid R)
    (Condensed.profiniteSolidCounit R)).coneAt S).whisker
      (Profinite.Extend.functor S.asLimitCone)

private def quotientLimit (S : Profinite.{0}) : IsLimit (quotientCone R S) := by
  let I := Profinite.Extend.functor S.asLimitCone
  letI : I.Initial := Profinite.Extend.functor_initial S.asLimitCone S.asLimit
  exact (Functor.Initial.isLimitWhiskerEquiv I _).symm
    (Condensed.profiniteSolidIsPointwiseRightKanExtension R S)

private def quotientMap (S : Profinite.{0}) (i : DiscreteQuotient S) :
    S ⟶ FintypeCat.toProfinite.obj (S.fintypeDiagram.obj i) := S.asLimitCone.π.app i

private theorem solidification_quotient (S : Profinite.{0}) (i : DiscreteQuotient S) :
    (Condensed.profiniteSolidification R).app S ≫ (quotientCone R S).π.app i =
      (Condensed.profiniteFree R).map (quotientMap S i) := by
  let q := quotientMap S i
  change (Condensed.profiniteSolidification R).app S ≫
    ((Condensed.profiniteSolid R).map q ≫
      (Condensed.profiniteSolidCounit R).app (S.fintypeDiagram.obj i)) =
        (Condensed.profiniteFree R).map q
  rw [← Category.assoc, ← (Condensed.profiniteSolidification R).naturality q,
    Category.assoc]
  simp [Condensed.profiniteSolidification]

private def quotientSection (S : Profinite.{0}) (i : DiscreteQuotient S) :
    FintypeCat.toProfinite.obj (S.fintypeDiagram.obj i) ⟶ S := by
  let X := FintypeCat.toProfinite.obj (S.fintypeDiagram.obj i)
  letI : DiscreteTopology X := ⟨rfl⟩
  have hq : Function.Surjective (quotientMap S i) := i.proj_surjective
  exact CompHausLike.ofHom (X := X) (Y := S) _
    ⟨Function.surjInv hq, continuous_of_discreteTopology⟩

private theorem quotientSection_comp (S : Profinite.{0}) (i : DiscreteQuotient S) :
    quotientSection S i ≫ quotientMap S i = 𝟙 _ := by
  apply ConcreteCategory.hom_ext
  intro x
  change quotientMap S i (Function.surjInv (f := quotientMap S i) i.proj_surjective x) = x
  exact Function.surjInv_eq i.proj_surjective x

private theorem quotientProjection_split (S : Profinite.{0}) (i : DiscreteQuotient S) :
    ∃ s : (Condensed.finFree R).obj (S.fintypeDiagram.obj i) ⟶
      (Condensed.profiniteSolid R).obj S, s ≫ (quotientCone R S).π.app i = 𝟙 _ := by
  let T := S.fintypeDiagram.obj i
  let ε : (Condensed.profiniteSolid R).obj (FintypeCat.toProfinite.obj T) ⟶
      (Condensed.finFree R).obj T := (Condensed.profiniteSolidCounit R).app T
  have : IsIso ε :=
    (Condensed.profiniteSolidIsPointwiseRightKanExtension R (FintypeCat.toProfinite.obj T))
      |>.isIso_hom_app (X := T)
  refine ⟨inv ε ≫ (Condensed.profiniteSolid R).map (quotientSection S i), ?_⟩
  change (_ ≫ _) ≫ (Condensed.profiniteSolid R).map (quotientMap S i) ≫ ε = _
  rw [Category.assoc, ← Functor.map_comp_assoc, quotientSection_comp]
  change inv ε ≫ (Condensed.profiniteSolid R).map (𝟙 (FintypeCat.toProfinite.obj T)) ≫ ε = 𝟙 _
  rw [(Condensed.profiniteSolid R).map_id, Category.id_comp, IsIso.inv_hom_id]

end

end GoldbachSolidFp

namespace GoldbachSolidFp

noncomputable section

variable {R : Type 1} [Ring R] [Finite R]

private theorem finiteFactor (S : Profinite.{0})
    (c : Cone (S.fintypeDiagram ⋙ Condensed.finFree R)) (hc : IsLimit c)
    {A : CondensedMod.{0} R} {V : FintypeCat.{0}}
    (t : (FintypeCat.toProfinite.obj V).toCondensed ≅ (Condensed.forget R).obj A)
    (u : c.pt ⟶ A) :
    ∃ (i : DiscreteQuotient S)
      (g : (Condensed.forget R).obj ((Condensed.finFree R).obj (S.fintypeDiagram.obj i)) ⟶
        (Condensed.forget R).obj A),
      (Condensed.forget R).map u = (Condensed.forget R).map (c.π.app i) ≫ g := by
  let U := Condensed.forget R
  let Q := profiniteToCondensed.{0}
  let T := FintypeCat.toProfinite.{0}
  let Q' := T ⋙ Q
  let K := (S.fintypeDiagram ⋙ Condensed.finFree R) ⋙ U
  let : Q.Full := inferInstanceAs (profiniteToCompHaus ⋙ compHausToCondensed).Full
  let : Q.Faithful := inferInstanceAs (profiniteToCompHaus ⋙ compHausToCondensed).Faithful
  let : Q'.Full := inferInstanceAs (T ⋙ Q).Full
  let : Q'.Faithful := inferInstanceAs (T ⋙ Q).Faithful
  have hStage (i : DiscreteQuotient S) : Q'.essImage (K.obj i) :=
    ⟨finiteFreeSpace R (S.fintypeDiagram.obj i),
      ⟨(finiteFreeRepresented R (S.fintypeDiagram.obj i)).symm⟩⟩
  -- Represent the whole diagram of underlying condensed sets by finite spaces.
  let L := Functor.essImage.liftFunctor K Q' hStage
  let D := L ⋙ T
  let α : D ⋙ Q ≅ K := Functor.associator L T Q ≪≫
    Functor.essImage.liftFunctorCompIso K Q' hStage
  let := (Condensed.freeForgetAdjunction R).rightAdjoint_preservesLimits
  let : PreservesLimitsOfShape (DiscreteQuotient S) Q :=
    inferInstanceAs (PreservesLimitsOfShape _
      (profiniteToCompHaus ⋙ (coherentTopology CompHaus).uliftYoneda.{1}))
  let hᵤ : IsLimit (U.mapCone c) := isLimitOfPreserves U hc
  let hD := isLimitOfPreserves Q (limit.isLimit D)
  let e := hD.conePointsIsoOfNatIso hᵤ α
  let m : Q.obj (limit D) ⟶ Q.obj (T.obj V) := e.hom ≫ U.map u ≫ t.inv
  obtain ⟨i, g, hg⟩ := Profinite.exists_hom (limit.cone D) (limit.isLimit D) (Q.preimage m)
  have hg' : Q.preimage m = limit.π D i ≫ T.map g := hg
  have hm : m = Q.map (limit.π D i) ≫ Q.map (T.map g) := by
    rw [← Q.map_comp, ← hg', Q.map_preimage]
  have he : e.hom ≫ U.map (c.π.app i) = Q.map (limit.π D i) ≫ α.hom.app i :=
    hD.conePointsIsoOfNatIso_hom_comp hᵤ α i
  refine ⟨i, (α.app i).inv ≫ Q.map (T.map g) ≫ t.hom, ?_⟩
  apply (cancel_epi e.hom).mp
  rw [← Category.assoc, he]
  calc
    e.hom ≫ U.map u = m ≫ t.hom := by simp [m]
    _ = _ := by simp [hm, Category.assoc]

end

end GoldbachSolidFp

namespace GoldbachSolidFp

noncomputable section

variable {R : Type 1} [Ring R]

private theorem solidification_surjective (S : Profinite.{0})
    {A : CondensedMod.{0} R} {V : FintypeCat.{0}}
    (t : (FintypeCat.toProfinite.obj V).toCondensed ≅ (Condensed.forget R).obj A) :
    Function.Surjective (fun f : (Condensed.profiniteSolid R).obj S ⟶ A =>
      (Condensed.profiniteSolidification R).app S ≫ f) := by
  intro f
  let Q := profiniteToCondensed.{0}
  let T := FintypeCat.toProfinite.{0}
  let : Q.Full := inferInstanceAs (profiniteToCompHaus ⋙ compHausToCondensed).Full
  let : Q.Faithful := inferInstanceAs (profiniteToCompHaus ⋙ compHausToCondensed).Faithful
  let adj := Condensed.freeForgetAdjunction R
  let m : Q.obj S ⟶ Q.obj (T.obj V) := adj.homEquiv (Q.obj S) A f ≫ t.inv
  obtain ⟨i, g, hg⟩ :=
    Profinite.exists_hom S.asLimitCone S.asLimit (Q.preimage m)
  have hg' : Q.preimage m = quotientMap S i ≫ T.map g := hg
  have hm : m = Q.map (quotientMap S i) ≫ Q.map (T.map g) := by
    simpa only [Functor.map_preimage, Functor.map_comp] using congrArg Q.map hg'
  let g' := (adj.homEquiv (Q.obj (T.obj (S.fintypeDiagram.obj i))) A).symm
    (Q.map (T.map g) ≫ t.hom)
  refine ⟨(quotientCone R S).π.app i ≫ g', ?_⟩
  change (Condensed.profiniteSolidification R).app S ≫ ((quotientCone R S).π.app i ≫ g') = f
  rw [← Category.assoc, solidification_quotient]
  change (Condensed.free R).map (Q.map (quotientMap S i)) ≫ g' = f
  apply (adj.homEquiv (Q.obj S) A).injective
  rw [Adjunction.homEquiv_naturality_left]
  change _ ≫ (adj.homEquiv _ _) ((adj.homEquiv _ _).symm _) = _
  rw [Equiv.apply_symm_apply, ← Category.assoc, ← hm]
  simp [m]

variable [Finite R]

private theorem solidification_injective (S : Profinite.{0})
    {A : CondensedMod.{0} R} {V : FintypeCat.{0}}
    (t : (FintypeCat.toProfinite.obj V).toCondensed ≅ (Condensed.forget R).obj A) :
    Function.Injective (fun f : (Condensed.profiniteSolid R).obj S ⟶ A =>
      (Condensed.profiniteSolidification R).app S ≫ f) := by
  intro u v huv
  let d := u - v
  let U := Condensed.forget R
  let : U.Faithful := inferInstanceAs (sheafCompose _ _).Faithful
  have hzero : (Condensed.profiniteSolidification R).app S ≫ d = 0 := by
    change (Condensed.profiniteSolidification R).app S ≫ u =
      (Condensed.profiniteSolidification R).app S ≫ v at huv
    rw [show d = u - v from rfl, Preadditive.comp_sub, huv, sub_self]
  obtain ⟨i, g, hg⟩ := finiteFactor S (quotientCone R S) (quotientLimit R S) t d
  obtain ⟨s, hs⟩ := quotientProjection_split R S i
  let q := (quotientCone R S).π.app i
  have hs' : U.map s ≫ U.map q = 𝟙 _ := by
    rw [← U.map_comp, hs, U.map_id]
  -- The section makes the factorization a morphism of condensed modules.
  have hd : q ≫ (s ≫ d) = d := by
    apply U.map_injective
    change U.map d = U.map q ≫ g at hg
    simp only [Functor.map_comp]
    rw [hg, ← Category.assoc (U.map s) (U.map q), hs', Category.id_comp]
  have hq : (Condensed.profiniteFree R).map (quotientMap S i) ≫ (s ≫ d) = 0 := by
    rw [← solidification_quotient, Category.assoc, hd, hzero]
  have hs'' : (Condensed.profiniteFree R).map (quotientSection S i) ≫
      (Condensed.profiniteFree R).map (quotientMap S i) = 𝟙 _ := by
    rw [← Functor.map_comp, quotientSection_comp, (Condensed.profiniteFree R).map_id]
  have hstage : s ≫ d =
      (0 : (Condensed.profiniteFree R).obj (FintypeCat.toProfinite.obj (S.fintypeDiagram.obj i)) ⟶ A) := by
    simpa only [Category.assoc, hq, comp_zero, Category.id_comp] using
      congrArg (fun k => k ≫ (s ≫ d)) hs''.symm
  exact sub_eq_zero.mp (show d = 0 by rw [← hd, hstage, comp_zero])

private theorem solidOfFiniteUnderlying
    {A : CondensedMod.{0} R} {V : FintypeCat.{0}}
    (t : (FintypeCat.toProfinite.obj V).toCondensed ≅ (Condensed.forget R).obj A) :
    CondensedMod.IsSolid R A where
  isIso_solidification_map S := by
    apply (isIso_iff_bijective _).mpr
    exact ⟨solidification_injective S t, solidification_surjective S t⟩

end

end GoldbachSolidFp

theorem Conjectures.Goldbach.GasMathlibSolidFpBase : (∀ (p : ℕ) [Fact p.Prime], CondensedMod.IsSolid (ULift.{1} (ZMod p)) ((Condensed.profiniteFree (ULift.{1} (ZMod p))).obj (Profinite.of PUnit))) := by
  intro p hp
  let : NeZero p := ⟨hp.out.ne_zero⟩
  let T := FintypeCat.of (PUnit : Type)
  let R := ULift.{1} (ZMod p)
  exact GoldbachSolidFp.solidOfFiniteUnderlying (GoldbachSolidFp.finiteFreeRepresented R T).symm
