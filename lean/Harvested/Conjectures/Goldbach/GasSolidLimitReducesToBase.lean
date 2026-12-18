import Mathlib

open CategoryTheory Limits

namespace Conjectures.Goldbach.GasSolidLimitReducesToBaseAux

universe v w

private lemma isSolid_of_isLimit {R : Type 1} [Ring R]
    {J : Type v} [Category.{w} J] {F : J ⥤ CondensedMod.{0} R}
    (c : Cone F) (hc : IsLimit c)
    (hF : ∀ j : J, CondensedMod.IsSolid R (F.obj j)) :
    CondensedMod.IsSolid R c.pt where
  isIso_solidification_map X := by
    let f := (Condensed.profiniteSolidification R).app X
    rw [isIso_iff_bijective]
    have hf : ∀ j : J, Function.Bijective ((yoneda.obj (F.obj j)).map f.op) :=
      fun j => (isIso_iff_bijective _).mp ((hF j).isIso_solidification_map X)
    refine ⟨?_, ?_⟩
    · intro g₁ g₂ hg
      apply hc.hom_ext
      intro j
      apply (hf j).1
      change f ≫ (g₁ ≫ c.π.app j) = f ≫ (g₂ ≫ c.π.app j)
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ c.π.app j) hg
    · intro h
      choose u hu using fun j => (hf j).2 (h ≫ c.π.app j)
      have hu' : ∀ j, f ≫ u j = h ≫ c.π.app j := hu
      let c' : Cone F :=
        { pt := (Condensed.profiniteSolid R).obj X
          π :=
            { app := u
              naturality := fun j₁ j₂ α => by
                dsimp
                rw [Category.id_comp]
                apply (hf j₂).1
                change f ≫ u j₂ = f ≫ (u j₁ ≫ F.map α)
                rw [← Category.assoc, hu' j₁, Category.assoc, c.w α, hu' j₂] } }
      refine ⟨hc.lift c', ?_⟩
      apply hc.hom_ext
      intro j
      change (f ≫ hc.lift c') ≫ c.π.app j = h ≫ c.π.app j
      rw [Category.assoc, hc.fac c' j]
      exact hu' j

private lemma isSolid_of_iso {R : Type 1} [Ring R]
    {A B : CondensedMod.{0} R} (e : A ≅ B) (hA : CondensedMod.IsSolid R A) :
    CondensedMod.IsSolid R B where
  isIso_solidification_map X := by
    let f := (Condensed.profiniteSolidification R).app X
    rw [isIso_iff_bijective]
    have hbij : Function.Bijective ((yoneda.obj A).map f.op) :=
      (isIso_iff_bijective _).mp (hA.isIso_solidification_map X)
    refine ⟨?_, ?_⟩
    · intro g₁ g₂ hg
      have h1 : g₁ ≫ e.inv = g₂ ≫ e.inv := by
        apply hbij.1
        change f ≫ (g₁ ≫ e.inv) = f ≫ (g₂ ≫ e.inv)
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ e.inv) hg
      simpa using congrArg (· ≫ e.hom) h1
    · intro h
      obtain ⟨u, hu⟩ := hbij.2 (h ≫ e.inv)
      refine ⟨u ≫ e.hom, ?_⟩
      change f ≫ (u ≫ e.hom) = h
      rw [← Category.assoc]
      have hu' : f ≫ u = h ≫ e.inv := hu
      rw [hu', Category.assoc, e.inv_hom_id, Category.comp_id]

private lemma isSolid_finFree {R : Type 1} [Ring R]
    (hUnit : CondensedMod.IsSolid R ((Condensed.profiniteFree R).obj (Profinite.of PUnit)))
    (T : FintypeCat.{0}) :
    CondensedMod.IsSolid R ((Condensed.finFree R).obj T) := by
  classical
  let _ : Fintype T := Fintype.ofFinite T
  let eT : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let s : Cofan (fun (_ : Fin (Fintype.card T)) => Profinite.of PUnit.{1}) :=
    Cofan.mk (FintypeCat.toProfinite.obj T)
      (fun i => ConcreteCategory.ofHom ⟨fun _ => eT.symm i, continuous_const⟩)
  have hs : IsColimit s :=
    Cofan.IsColimit.mk s
      (fun c => ConcreteCategory.ofHom
        ⟨fun t => (c.inj (eT t)) PUnit.unit, continuous_bot⟩)
      (fun c i => by
        ext ⟨⟩
        change (c.inj (eT (eT.symm i))) PUnit.unit = (c.inj i) PUnit.unit
        simp)
      (fun c m hm => by
        ext t
        let t' : T := t
        have h := congrArg (fun g => g PUnit.unit) (hm (eT t'))
        change m (eT.symm (eT t')) = (c.inj (eT t')) PUnit.unit at h
        rw [eT.symm_apply_apply] at h
        exact h)
  have : PreservesColimits (Condensed.free R) :=
    (Condensed.freeForgetAdjunction R).leftAdjoint_preservesColimits
  have : PreservesFiniteCoproducts (Condensed.profiniteFree R) := by
    dsimp only [Condensed.profiniteFree, profiniteToCondensed]
    infer_instance
  have hs' : IsColimit ((Condensed.profiniteFree R).mapCocone s) :=
    isColimitOfPreserves (Condensed.profiniteFree R) hs
  let f : Fin (Fintype.card T) → CondensedMod.{0} R :=
    fun _ => (Condensed.profiniteFree R).obj (Profinite.of PUnit.{1})
  have : HasFiniteBiproducts (CondensedMod.{0} R) := HasFiniteBiproducts.of_hasFiniteProducts
  have : HasBiproduct f := HasBiproductsOfShape.has_biproduct f
  let e₀ : (Condensed.finFree R).obj T ≅
      colimit (Discrete.functor (fun (_ : Fin (Fintype.card T)) => Profinite.of PUnit.{1}) ⋙
        Condensed.profiniteFree R) :=
    hs'.coconePointUniqueUpToIso (colimit.isColimit _)
  let e₁ : colimit (Discrete.functor (fun (_ : Fin (Fintype.card T)) => Profinite.of PUnit.{1}) ⋙
      Condensed.profiniteFree R) ≅ ∐ f :=
    HasColimit.isoOfNatIso (Discrete.natIso fun _ => Iso.refl _)
  let e₂ : ∐ f ≅ ⨁ f := (biproduct.isoCoproduct f).symm
  let e₃ : ⨁ f ≅ ∏ᶜ f := biproduct.isoProduct f
  have hprod : CondensedMod.IsSolid R (∏ᶜ f) :=
    isSolid_of_isLimit (limit.cone _) (limit.isLimit _) (fun _ => hUnit)
  exact isSolid_of_iso (e₀ ≪≫ e₁ ≪≫ e₂ ≪≫ e₃).symm hprod

end Conjectures.Goldbach.GasSolidLimitReducesToBaseAux

theorem Conjectures.Goldbach.GasSolidLimitReducesToBase : ((∀ (R : Type 1) [Ring R] (J : Type) [CategoryTheory.SmallCategory J] (F : CategoryTheory.Functor J (CondensedMod.{0} R)), (∀ j : J, CondensedMod.IsSolid R (F.obj j)) → CondensedMod.IsSolid R (CategoryTheory.Limits.limit F)) ∧ (∀ (R : Type 1) [Ring R], CondensedMod.IsSolid R ((Condensed.profiniteFree R).obj (Profinite.of PUnit)) → ∀ S : Profinite.{0}, CondensedMod.IsSolid R ((Condensed.profiniteSolid R).obj S))) := by
  refine ⟨?_, ?_⟩
  · intro R _ J _ F hF
    exact Conjectures.Goldbach.GasSolidLimitReducesToBaseAux.isSolid_of_isLimit
      (limit.cone F) (limit.isLimit F) hF
  · intro R _ hUnit S
    exact Conjectures.Goldbach.GasSolidLimitReducesToBaseAux.isSolid_of_isLimit
      _ (Condensed.profiniteSolidIsPointwiseRightKanExtension R S)
      (fun j => Conjectures.Goldbach.GasSolidLimitReducesToBaseAux.isSolid_finFree hUnit j.right)
