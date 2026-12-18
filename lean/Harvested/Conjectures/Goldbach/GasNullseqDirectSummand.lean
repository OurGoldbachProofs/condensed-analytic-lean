import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem Conjectures.Goldbach.GasNullseqDirectSummand : (∀ (R : Type) [CommRing R], let ι : LightProfinite.of PUnit ⟶ LightProfinite.NatUnionInfty := CategoryTheory.ConcreteCategory.ofHom ⟨fun _ => (OnePoint.infty : LightProfinite.NatUnionInfty), continuous_const⟩; let F := CategoryTheory.Functor.comp lightProfiniteToLightCondSet (LightCondensed.free R); let i := F.map ι; CategoryTheory.InternallyProjective (CategoryTheory.Limits.cokernel i) ∧ Nonempty (CategoryTheory.Iso (CategoryTheory.Limits.biprod (F.obj (LightProfinite.of PUnit)) (CategoryTheory.Limits.cokernel i)) (F.obj LightProfinite.NatUnionInfty))) := by
  intro R _
  dsimp only
  let ι : LightProfinite.of PUnit ⟶ LightProfinite.NatUnionInfty :=
    ConcreteCategory.ofHom ⟨fun _ => (OnePoint.infty : LightProfinite.NatUnionInfty), continuous_const⟩
  let π : LightProfinite.NatUnionInfty ⟶ LightProfinite.of PUnit :=
    ConcreteCategory.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
  let F := Functor.comp lightProfiniteToLightCondSet (LightCondensed.free R)
  let i := F.map ι
  let p := F.map π
  have hιπ : ι ≫ π = 𝟙 (LightProfinite.of PUnit) := by
    ext x
  have hip : i ≫ p = 𝟙 (F.obj (LightProfinite.of PUnit)) := by
    calc i ≫ p = F.map (ι ≫ π) := (F.map_comp ι π).symm
      _ = F.map (𝟙 _) := by rw [hιπ]
      _ = 𝟙 _ := F.map_id _
  have hcomp : i ≫ (𝟙 (F.obj LightProfinite.NatUnionInfty) - p ≫ i) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hip, Category.id_comp, sub_self]
  let s : cokernel i ⟶ F.obj LightProfinite.NatUnionInfty :=
    cokernel.desc i (𝟙 _ - p ≫ i) hcomp
  have hπs : cokernel.π i ≫ s = 𝟙 _ - p ≫ i := cokernel.π_desc _ _ _
  have hsπ : s ≫ cokernel.π i = 𝟙 (cokernel i) := by
    rw [← cancel_epi (cokernel.π i), ← Category.assoc, hπs, Preadditive.sub_comp,
      Category.id_comp, Category.assoc, cokernel.condition, comp_zero, sub_zero, Category.comp_id]
  have hsp : s ≫ p = 0 := by
    rw [← cancel_epi (cokernel.π i), ← Category.assoc, hπs, Preadditive.sub_comp,
      Category.id_comp, Category.assoc, hip, Category.comp_id, sub_self, comp_zero]
  have hIP : InternallyProjective (F.obj LightProfinite.NatUnionInfty) :=
    LightCondensed.internallyProjective_free_natUnionInfty (R := R)
  constructor
  · exact @InternallyProjective.ofRetract _ _ _ _ _ _ ⟨s, cokernel.π i, hsπ⟩ hIP
  · refine ⟨⟨biprod.desc i s, biprod.lift p (cokernel.π i), ?_, ?_⟩⟩
    · apply biprod.hom_ext'
      · apply biprod.hom_ext
        · simp [hip]; rfl
        · simp [cokernel.condition]
      · apply biprod.hom_ext
        · simp [hsp]
        · simp [hsπ]; rfl
    · rw [biprod.lift_desc, hπs, add_sub_cancel]
