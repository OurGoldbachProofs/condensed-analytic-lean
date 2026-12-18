import Mathlib.Condensed.Light.Functors
import Mathlib.Condensed.Light.Module
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.Topology.Category.LightProfinite.Sequence
import Mathlib.Condensed.Light.Limits

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace NullseqTwo

abbrev abF : LightProfinite.{0} ⥤ LightCondAb :=
  lightProfiniteToLightCondSet ⋙ LightCondensed.free ℤ

abbrev unitP : LightProfinite.{0} := LightProfinite.of PUnit

abbrev twoP : LightProfinite.{0} := LightProfinite.of (PUnit ⊕ PUnit)

def leftPt : unitP ⟶ twoP := (CompHausLike.coproductCocone unitP unitP).inl

def rightPt : unitP ⟶ twoP := (CompHausLike.coproductCocone unitP unitP).inr

private def coefData :
    { a : abF.obj twoP ⟶ abF.obj unitP //
      abF.map leftPt ≫ a = 𝟙 _ ∧ abF.map rightPt ≫ a = 0 } :=
  BinaryCofan.IsColimit.desc'
    (mapIsColimitOfPreservesOfIsColimit abF leftPt rightPt
      (CompHausLike.coproductIsColimit unitP unitP)) (𝟙 _) 0

def coef : abF.obj twoP ⟶ abF.obj unitP := coefData.1

theorem left_coef : abF.map leftPt ≫ coef = 𝟙 _ := coefData.2.1

theorem right_coef : abF.map rightPt ≫ coef = 0 := coefData.2.2

end NullseqTwo

namespace NullseqChar

abbrev two : LightProfinite.{0} := LightProfinite.of (PUnit ⊕ PUnit)

def leftPoint : LightProfinite.of PUnit ⟶ two :=
  ConcreteCategory.ofHom ⟨fun _ => Sum.inl PUnit.unit, continuous_const⟩

def rightPoint : LightProfinite.of PUnit ⟶ two :=
  ConcreteCategory.ofHom ⟨fun _ => Sum.inr PUnit.unit, continuous_const⟩

def constRight : LightProfinite.NatUnionInfty ⟶ two :=
  ConcreteCategory.ofHom ⟨fun _ => Sum.inr PUnit.unit, continuous_const⟩

def inftyPoint : LightProfinite.of PUnit ⟶ LightProfinite.NatUnionInfty :=
  ConcreteCategory.ofHom ⟨fun _ => (OnePoint.infty : LightProfinite.NatUnionInfty), continuous_const⟩

def point (k : ℕ) : LightProfinite.of PUnit ⟶ LightProfinite.NatUnionInfty :=
  ConcreteCategory.ofHom ⟨fun _ => (OnePoint.some k : LightProfinite.NatUnionInfty), continuous_const⟩

def shiftVal : LightProfinite.NatUnionInfty → LightProfinite.NatUnionInfty
  | OnePoint.infty => OnePoint.infty
  | OnePoint.some k => OnePoint.some (k + 1)

def shift : LightProfinite.NatUnionInfty ⟶ LightProfinite.NatUnionInfty :=
  ConcreteCategory.ofHom ⟨shiftVal, (LightProfinite.continuous_iff_convergent shiftVal).mpr
    (((LightProfinite.continuous_iff_convergent (id : LightProfinite.NatUnionInfty →
      LightProfinite.NatUnionInfty)).mp continuous_id).comp (Filter.tendsto_add_atTop_nat 1))⟩

def pickVal (m : ℕ) : LightProfinite.NatUnionInfty → (PUnit.{1} ⊕ PUnit.{1})
  | OnePoint.infty => Sum.inr PUnit.unit
  | OnePoint.some k => if k = m then Sum.inl PUnit.unit else Sum.inr PUnit.unit

def pick (m : ℕ) : LightProfinite.NatUnionInfty ⟶ two :=
  ConcreteCategory.ofHom ⟨pickVal m, (LightProfinite.continuous_iff_convergent _).mpr (by
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [Filter.eventually_gt_atTop m] with k hk
    change Sum.inr PUnit.unit = if k = m then Sum.inl PUnit.unit else Sum.inr PUnit.unit
    rw [ite_eq_right (ne_of_gt hk)])⟩

theorem point_pick (k m : ℕ) : point k ≫ pick m =
    if k = m then leftPoint else rightPoint := by
  split_ifs with h
  · apply ConcreteCategory.hom_ext
    intro x
    change (if k = m then Sum.inl PUnit.unit else Sum.inr PUnit.unit) = _
    rw [ite_eq_left h]
    rfl
  · apply ConcreteCategory.hom_ext
    intro x
    change (if k = m then Sum.inl PUnit.unit else Sum.inr PUnit.unit) = _
    rw [ite_eq_right h]
    rfl

theorem infty_pick (m : ℕ) : inftyPoint ≫ pick m = rightPoint :=
  ConcreteCategory.hom_ext _ _ (fun _ => rfl)

theorem shift_pick_zero : shift ≫ pick 0 = constRight := by
  apply ConcreteCategory.hom_ext
  intro x
  cases x with
  | none => rfl
  | some k =>
    change (if k + 1 = 0 then Sum.inl PUnit.unit else Sum.inr PUnit.unit) = _
    rw [ite_eq_right (by omega)]
    rfl

theorem shift_pick_succ (m : ℕ) : shift ≫ pick (m + 1) = pick m := by
  apply ConcreteCategory.hom_ext
  intro x
  cases x with
  | none => rfl
  | some k =>
    change (if k + 1 = m + 1 then Sum.inl PUnit.unit else Sum.inr PUnit.unit) =
      (if k = m then Sum.inl PUnit.unit else Sum.inr PUnit.unit)
    simp only [Nat.add_right_cancel_iff]

def forgetPoint : LightProfinite.NatUnionInfty ⟶ LightProfinite.of PUnit :=
  ConcreteCategory.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩

theorem forget_right : forgetPoint ≫ rightPoint = constRight :=
  ConcreteCategory.hom_ext _ _ (fun _ => rfl)

end NullseqChar

namespace NullseqBridge

theorem coordinateRelations
    {U N B : LightProfinite.{0}} (F : LightProfinite.{0} ⥤ LightCondAb)
    (inc : U ⟶ N) (point : ℕ → (U ⟶ N)) (shift : N ⟶ N)
    (pick : ℕ → (N ⟶ B)) (left right : U ⟶ B) (collapse : N ⟶ U)
    (coef : F.obj B ⟶ F.obj U)
    (hl : F.map left ≫ coef = 𝟙 _) (hr : F.map right ≫ coef = 0)
    (hi : ∀ m, inc ≫ pick m = right)
    (hz : shift ≫ pick 0 = collapse ≫ right)
    (hs : ∀ m, shift ≫ pick (m + 1) = pick m)
    (hp : ∀ k m, point k ≫ pick m = if k = m then left else right) :
    (∀ m, F.map inc ≫ (F.map (pick m) ≫ coef) = 0) ∧
    F.map shift ≫ (F.map (pick 0) ≫ coef) = 0 ∧
    (∀ m, F.map shift ≫ (F.map (pick (m + 1)) ≫ coef) = F.map (pick m) ≫ coef) ∧
    (∀ k m, F.map (point k) ≫ (F.map (pick m) ≫ coef) =
      if k = m then 𝟙 (F.obj U) else 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    rw [← Category.assoc, ← F.map_comp, hi, hr]
  · rw [← Category.assoc, ← F.map_comp, hz, F.map_comp, Category.assoc, hr, comp_zero]
  · intro m
    rw [← Category.assoc, ← F.map_comp, hs]
  · intro k m
    rw [← Category.assoc, ← F.map_comp, hp]
    by_cases h : k = m
    · simpa only [ite_eq_left h] using hl
    · simpa only [ite_eq_right h] using hr

end NullseqBridge

namespace NullseqAssembly

theorem assemble {Z X : LightCondAb} (i : Z ⟶ X) (s : X ⟶ X)
    (pt : ℕ → (Z ⟶ X)) (e : ℕ → (X ⟶ Z))
    (hi : ∀ m, i ≫ e m = 0) (hs0 : s ≫ e 0 = 0)
    (hss : ∀ m, s ≫ e (m + 1) = e m)
    (hpt : ∀ k m, pt k ≫ e m = if k = m then 𝟙 Z else 0)
    (hcond : i ≫ (s ≫ cokernel.π i) = 0) :
    let P := cokernel i
    let shiftP := cokernel.desc i (s ≫ cokernel.π i) hcond
    let D := Discrete.functor (fun _ : ℕ => Z)
    let prodZ := limit D
    let π (n : ℕ) : prodZ ⟶ Z := limit.π D ⟨n⟩
    let R : prodZ ⟶ prodZ :=
      limit.lift D (Cone.mk prodZ (Discrete.natTrans (fun n => match n.as with
        | 0 => 0 | k + 1 => π k)))
    ∃ η : P ⟶ prodZ, shiftP ≫ η = η ≫ R ∧
      ∀ k m : ℕ, pt k ≫ (cokernel.π i ≫ (η ≫ π m)) = if k = m then 𝟙 Z else 0 := by
  dsimp only
  let P := cokernel i
  let shiftP := cokernel.desc i (s ≫ cokernel.π i) hcond
  let D := Discrete.functor (fun _ : ℕ => Z)
  let prodZ := limit D
  let π (n : ℕ) : prodZ ⟶ Z := limit.π D ⟨n⟩
  let R : prodZ ⟶ prodZ :=
    limit.lift D (Cone.mk prodZ (Discrete.natTrans (fun n => match n.as with
      | 0 => 0 | k + 1 => π k)))
  let δ (n : ℕ) : P ⟶ Z := cokernel.desc i (e n) (hi n)
  let η : P ⟶ prodZ := limit.lift D (Cone.mk P (Discrete.natTrans (fun n => δ n.as)))
  have hη (n : ℕ) : η ≫ π n = δ n := by simp [η, π]
  have hcoord (n : ℕ) : cokernel.π i ≫ η ≫ π n = e n := by
    rw [hη]
    exact cokernel.π_desc i (e n) (hi n)
  have hshift : cokernel.π i ≫ shiftP = s ≫ cokernel.π i := cokernel.π_desc _ _ _
  have hRzero : R ≫ π 0 = 0 := by simp [R, π]
  have hRsucc (n : ℕ) : R ≫ π (n + 1) = π n := by simp [R, π]
  change ∃ f : P ⟶ prodZ, shiftP ≫ f = f ≫ R ∧
    ∀ k m : ℕ, pt k ≫ (cokernel.π i ≫ (f ≫ π m)) = if k = m then 𝟙 Z else 0
  refine ⟨η, ?_, ?_⟩
  · apply limit.hom_ext
    rintro ⟨n⟩
    change (shiftP ≫ η) ≫ π n = (η ≫ R) ≫ π n
    apply (cancel_epi (cokernel.π i)).1
    simp only [Category.assoc]
    rw [← Category.assoc (cokernel.π i) shiftP, hshift, Category.assoc, hcoord]
    cases n with
    | zero => rw [hRzero, comp_zero, comp_zero, hs0]
    | succ n => rw [hRsucc, hcoord, hss]
  · intro k m
    rw [hcoord, hpt]

end NullseqAssembly

theorem Conjectures.Goldbach.GasNullseqToProdzIntertwine : (let ι : LightProfinite.of PUnit ⟶ LightProfinite.NatUnionInfty := CategoryTheory.ConcreteCategory.ofHom ⟨fun _ => (OnePoint.infty : LightProfinite.NatUnionInfty), continuous_const⟩; let pt (k : ℕ) : LightProfinite.of PUnit ⟶ LightProfinite.NatUnionInfty := CategoryTheory.ConcreteCategory.ofHom ⟨fun _ => (OnePoint.some k : LightProfinite.NatUnionInfty), continuous_const⟩; let F := CategoryTheory.Functor.comp lightProfiniteToLightCondSet (LightCondensed.free ℤ); let Z := F.obj (LightProfinite.of PUnit); let i := F.map ι; let shiftFun : LightProfinite.NatUnionInfty → LightProfinite.NatUnionInfty := fun x => match x with | OnePoint.infty => OnePoint.infty | OnePoint.some n => OnePoint.some (n + 1); let hcont : Continuous shiftFun := (LightProfinite.continuous_iff_convergent shiftFun).mpr (((LightProfinite.continuous_iff_convergent (id : LightProfinite.NatUnionInfty → LightProfinite.NatUnionInfty)).mp continuous_id).comp (Filter.tendsto_add_atTop_nat 1)); let S : LightProfinite.NatUnionInfty ⟶ LightProfinite.NatUnionInfty := CategoryTheory.ConcreteCategory.ofHom ⟨shiftFun, hcont⟩; let hιS : CategoryTheory.CategoryStruct.comp ι S = ι := CategoryTheory.ConcreteCategory.hom_ext _ _ (fun _ => rfl); let hcond : CategoryTheory.CategoryStruct.comp i (CategoryTheory.CategoryStruct.comp (F.map S) (CategoryTheory.Limits.cokernel.π i)) = 0 := (CategoryTheory.Category.assoc _ _ _).symm.trans ((congrArg (fun f => CategoryTheory.CategoryStruct.comp f (CategoryTheory.Limits.cokernel.π i)) ((F.map_comp ι S).symm.trans (congrArg F.map hιS))).trans (CategoryTheory.Limits.cokernel.condition i)); let P := CategoryTheory.Limits.cokernel i; let shiftP := CategoryTheory.Limits.cokernel.desc i (CategoryTheory.CategoryStruct.comp (F.map S) (CategoryTheory.Limits.cokernel.π i)) hcond; let D := CategoryTheory.Discrete.functor (fun _ : ℕ => Z); let prodZ := CategoryTheory.Limits.limit D; let π (n : ℕ) : prodZ ⟶ Z := CategoryTheory.Limits.limit.π D ⟨n⟩; let R : prodZ ⟶ prodZ := CategoryTheory.Limits.limit.lift D (CategoryTheory.Limits.Cone.mk prodZ (CategoryTheory.Discrete.natTrans (fun n => match n.as with | 0 => 0 | k + 1 => π k))); ∃ η : P ⟶ prodZ, CategoryTheory.CategoryStruct.comp shiftP η = CategoryTheory.CategoryStruct.comp η R ∧ ∀ k m : ℕ, CategoryTheory.CategoryStruct.comp (F.map (pt k)) (CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.cokernel.π i) (CategoryTheory.CategoryStruct.comp η (π m))) = if k = m then CategoryTheory.CategoryStruct.id Z else 0) := by
  classical
  let F := NullseqTwo.abF
  have hleft : NullseqChar.leftPoint = NullseqTwo.leftPt := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    rfl
  have hright : NullseqChar.rightPoint = NullseqTwo.rightPt := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    rfl
  obtain ⟨hi, hs0, hss, hpt⟩ := NullseqBridge.coordinateRelations F
    NullseqChar.inftyPoint NullseqChar.point NullseqChar.shift NullseqChar.pick
    NullseqChar.leftPoint NullseqChar.rightPoint NullseqChar.forgetPoint NullseqTwo.coef
    (by simpa only [hleft] using NullseqTwo.left_coef)
    (by simpa only [hright] using NullseqTwo.right_coef)
    NullseqChar.infty_pick (NullseqChar.shift_pick_zero.trans NullseqChar.forget_right.symm)
    NullseqChar.shift_pick_succ NullseqChar.point_pick
  have hshift : NullseqChar.inftyPoint ≫ NullseqChar.shift = NullseqChar.inftyPoint :=
    ConcreteCategory.hom_ext _ _ (fun _ => rfl)
  have hcond : F.map NullseqChar.inftyPoint ≫
      (F.map NullseqChar.shift ≫ cokernel.π (F.map NullseqChar.inftyPoint)) = 0 := by
    rw [← Category.assoc, ← F.map_comp, hshift, cokernel.condition]
  exact NullseqAssembly.assemble (F.map NullseqChar.inftyPoint) (F.map NullseqChar.shift)
    (fun k => F.map (NullseqChar.point k)) (fun m => F.map (NullseqChar.pick m) ≫ NullseqTwo.coef)
    hi hs0 hss hpt hcond
