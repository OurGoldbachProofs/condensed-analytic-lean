import CondensedAnalytic.FullMasterGlue
import CondensedAnalytic.Proofs.FreePtUnit
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Sub-task 1b: `NullseqToProdzIntertwineInput`

Discharges `CondensedAnalytic.NullseqToProdzIntertwineInput` (`FullMasterGlue.lean:43`): the
intertwiner `η : P ⟶ ∏_ℕ ℤ` whose `m`-th coordinate is the `δ`-function `k ↦ δ_{k m}` on the
null-sequence quotient, compatible with the shift operators on both sides.

## Construction

The `m`-th coordinate is named, via `freeHomLocallyConstantIntEquiv` at `T = ↧PUnit`, by a
scaled `δ`-function on `↥(ℕ∪{∞}).toTop` — the indicator `δ_m` of the clopen singleton `{m}` —
then transported to `Z = ℤ[pt]` through the isomorphism `eZ : Z ≅ Z_LC`
(`Proofs/FreePtUnit.lean:49`).

All obligations reduce to `freeHomLocallyConstantIntEquiv_comp` at a point:

* the `δ`-condition reads off the `LocallyConstant` value at the single point, since `comap`
  along the constant map `pt k` is evaluation;
* the intertwining `shiftP ≫ η = η ≫ R` becomes `comap S δ_m = δ_{m-1}`, matching `R`'s action
  `π m ↦ π (m - 1)`.

The scaling factor `cN = freeHomLocallyConstantIntEquiv pt LP eZ.hom PUnit.unit` is the (opaque)
normalisation of the canonical unit transport. It is never computed, only carried: it appears as
an overall scalar on both sides of every obligation and cancels by linearity. This is what makes
the construction feasible — the unit transports are non-definitional (FACT_MAP §4.14) and `eZ` is
assembled through `Functor.Monoidal.εIso` / `Classical.choose`, so no `rfl`-level normalisation
is available.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open CategoryTheory Limits MonoidalCategory Functor MonoidalClosed OnePoint
open scoped LightProfinite

namespace CondensedAnalytic.Proofs

/-- The point object `↧PUnit : LightProfinite`. -/
abbrev ptLP : LightProfinite := LightProfinite.of PUnit

/-- The one-point compactification `ℕ ∪ {∞}`. -/
abbrev nuLP : LightProfinite := LightProfinite.NatUnionInfty

/-- The carrier of `ptLP`. -/
abbrev ptT : Type := ↥ptLP.toTop

/-- The carrier of `nuLP`. -/
abbrev nuT : Type := ↥nuLP.toTop

/-- `Z_LC`, the locally constant `ℤ`-sheaf. -/
noncomputable abbrev Zlc : LightCondAb :=
  (LightCondMod.LocallyConstant.functor ℤ).obj (ModuleCat.of ℤ ℤ)

/-- The free light condensed `ℤ`-module functor on light profinite sets. -/
noncomputable abbrev freeFun : LightProfinite ⥤ LightCondAb :=
  lightProfiniteToLightCondSet ⋙ LightCondensed.free ℤ

/-- `ℤ[ℕ∪{∞}]`. -/
noncomputable abbrev freeNull : LightCondAb := freeFun.obj nuLP

/-- The composite `Z ≅ Z_LC` (`Proofs/FreePtUnit.lean:49`). -/
noncomputable def eZ : CondensedAnalytic.freePt ≅ Zlc :=
  CondensedAnalytic.freePtIsoLocallyConstantInt

/-- `i : ℤ[pt] ⟶ ℤ[ℕ∪{∞}]`, the inclusion of the limit point. -/
noncomputable def incI : CondensedAnalytic.freePt ⟶ freeNull :=
  freeFun.map ptToNatUnionInfty

/-- `P = coker(i)`, the null-sequence quotient. -/
noncomputable abbrev Pc : LightCondAb := cokernel incI

/-- The constant diagram of `ℤ[pt]` over `ℕ`. -/
noncomputable abbrev Dq : Discrete ℕ ⥤ LightCondAb :=
  Discrete.functor (fun _ : ℕ => CondensedAnalytic.freePt)

/-- `∏_ℕ ℤ[pt]`. -/
noncomputable abbrev prodZq : LightCondAb := limit Dq

/-- The `n`-th projection of the product. -/
noncomputable abbrev piQ (n : ℕ) : prodZq ⟶ CondensedAnalytic.freePt := limit.π Dq ⟨n⟩

/-! ### The `δ`-functions on `ℕ ∪ {∞}` -/

/-- The shift, as a continuous map on the carrier. -/
abbrev shiftC : C(nuT, nuT) := natUnionInftyShift.hom.hom

lemma shiftC_infty : shiftC OnePoint.infty = OnePoint.infty := rfl

lemma shiftC_some (k : ℕ) : shiftC (OnePoint.some k) = OnePoint.some (k + 1) := rfl

/-- The clopen singleton `{some m}`. -/
lemma clopen_singleton (m : ℕ) : IsClopen ({OnePoint.some m} : Set nuT) := by
  refine ⟨isClosed_singleton, ?_⟩
  have h := OnePoint.isOpenEmbedding_coe.isOpenMap ({m} : Set ℕ) (isOpen_discrete _)
  rwa [Set.image_singleton] at h

/-- The `δ`-function `δ_m : (ℕ∪{∞}) → ℤ`, the indicator of the singleton `{m}`. -/
noncomputable def deltaNU (m : ℕ) : LocallyConstant nuT ℤ :=
  LocallyConstant.indicator (LocallyConstant.const nuT (1 : ℤ)) (clopen_singleton m)

lemma deltaNU_at (m : ℕ) : deltaNU m (OnePoint.some m) = 1 := by
  classical
  rw [deltaNU, LocallyConstant.indicator_of_mem _ (clopen_singleton m) (Set.mem_singleton _)]
  rfl

lemma deltaNU_ne (m k : ℕ) (h : k ≠ m) : deltaNU m (OnePoint.some k) = 0 := by
  classical
  rw [deltaNU, LocallyConstant.indicator_apply_eq_if]
  have hk : (OnePoint.some k : nuT) ∉ ({OnePoint.some m} : Set nuT) := by
    intro hmem
    exact h (OnePoint.coe_injective (Set.mem_singleton_iff.mp hmem))
  simp only [hk, ↓reduceIte]

lemma deltaNU_infty (m : ℕ) : deltaNU m (OnePoint.infty : nuT) = 0 := by
  classical
  rw [deltaNU, LocallyConstant.indicator_apply_eq_if]
  have hinf : (OnePoint.infty : nuT) ∉ ({OnePoint.some m} : Set nuT) := by
    intro hmem
    exact OnePoint.infty_ne_coe m (Set.mem_singleton_iff.mp hmem)
  simp only [hinf, ↓reduceIte]

/-- `comap` distributes over integer scalar multiplication. -/
lemma comap_smul {X : Type} [TopologicalSpace X] (f : C(X, nuT)) (a : ℤ)
    (g : LocallyConstant nuT ℤ) :
    LocallyConstant.comap f (a • g) =
      (a • LocallyConstant.comap f g : LocallyConstant X ℤ) := by
  ext x
  simp only [LocallyConstant.coe_comap_apply, LocallyConstant.smul_apply]

/-- Shifting `δ_{m+1}` gives `δ_m`. -/
lemma comap_shift_delta_succ (m : ℕ) :
    LocallyConstant.comap shiftC (deltaNU (m + 1)) = deltaNU m := by
  ext x
  induction x using OnePoint.rec with
  | infty => rw [LocallyConstant.coe_comap_apply, shiftC_infty, deltaNU_infty, deltaNU_infty]
  | coe k =>
    rw [LocallyConstant.coe_comap_apply, shiftC_some]
    rcases eq_or_ne k m with h | h
    · subst h; rw [deltaNU_at, deltaNU_at]
    · rw [deltaNU_ne _ _ (by omega), deltaNU_ne _ _ h]

/-- Shifting `δ_0` gives `0`. -/
lemma comap_shift_delta_zero :
    LocallyConstant.comap shiftC (deltaNU 0) = 0 := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    rw [LocallyConstant.coe_comap_apply, shiftC_infty, deltaNU_infty]
    rfl
  | coe k =>
    rw [LocallyConstant.coe_comap_apply, shiftC_some, deltaNU_ne 0 (k + 1) (by omega)]
    rfl

/-! ### Evaluation formula and the normalisation scalar -/

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation formula for `freeHomLocallyConstantIntEquiv`: the value of the equivalence at `u`
is the component of `u` at the Yoneda generator (`IntLightSolid.lean:332–340`; re-proved here as
the original is local to `int_isLightSolid`). -/
lemma fh_eval {T : LightProfinite.{0}}
    (u : (LightCondensed.free ℤ).obj T.toCondensed ⟶ Zlc) :
    freeHomLocallyConstantIntEquiv T u =
      u.hom.app ⟨T⟩ ((coherentTopology LightProfinite.{0}).yonedaEquiv
        ((LightCondensed.freeForgetAdjunction ℤ).unit.app T.toCondensed)) := by
  dsimp only [freeHomLocallyConstantIntEquiv, Equiv.trans_apply]
  rw [Adjunction.homEquiv_unit]
  exact (coherentTopology LightProfinite.{0}).yonedaEquiv_comp _ _

set_option backward.isDefEq.respectTransparency false in
/-- The equivalence sends `0` to `0`. -/
lemma fh_zero (T : LightProfinite.{0}) :
    freeHomLocallyConstantIntEquiv T (0 : (LightCondensed.free ℤ).obj T.toCondensed ⟶ Zlc) = 0 := by
  rw [fh_eval]
  rfl

/-- Naturality of the coordinate equivalence, restated for `freeFun`. -/
lemma hcomp {T : LightProfinite} (g : T ⟶ nuLP) (f : freeNull ⟶ Zlc) :
    freeHomLocallyConstantIntEquiv T (freeFun.map g ≫ f) =
      LocallyConstant.comap g.hom.hom (freeHomLocallyConstantIntEquiv nuLP f) :=
  freeHomLocallyConstantIntEquiv_comp g f

/-- The (opaque) normalisation scalar of the canonical unit transport `eZ`. -/
noncomputable def cN : ℤ := freeHomLocallyConstantIntEquiv ptLP eZ.hom (PUnit.unit : ptT)

/-- `eZ` acts as the constant scalar `cN` on the generator. -/
lemma fh_eZ : freeHomLocallyConstantIntEquiv ptLP eZ.hom = LocallyConstant.const ptT cN := by
  ext x
  rw [show x = (PUnit.unit : ptT) from Subsingleton.elim x PUnit.unit]
  rfl

/-- Scalar multiplication of a constant locally constant function. -/
lemma smul_const (a b : ℤ) :
    a • (LocallyConstant.const ptT b) = LocallyConstant.const ptT (a * b) := by
  ext x
  simp only [LocallyConstant.smul_apply, LocallyConstant.coe_const, Function.const_apply,
    smul_eq_mul]

/-! ### The coordinates `η_m : P ⟶ Z` -/

/-- The `δ`-function `cN • δ_m` read as a map `ℤ[ℕ∪{∞}] ⟶ Z_LC`. -/
noncomputable def mapLC (m : ℕ) : freeNull ⟶ Zlc :=
  (freeHomLocallyConstantIntEquiv nuLP).symm (cN • deltaNU m)

/-- The `m`-th coordinate `η_m : P ⟶ Z`, obtained from `mapLC m` by the cokernel property. -/
noncomputable def coord (m : ℕ) : Pc ⟶ CondensedAnalytic.freePt :=
  cokernel.desc incI (mapLC m ≫ eZ.inv) (by
    rw [← Category.assoc]
    have h : incI ≫ mapLC m = 0 := by
      apply (freeHomLocallyConstantIntEquiv ptLP).injective
      dsimp only [incI]
      rw [fh_zero, hcomp, mapLC, Equiv.apply_symm_apply]
      have hι : LocallyConstant.comap ptToNatUnionInfty.hom.hom (deltaNU m) =
          (0 : LocallyConstant ptT ℤ) := by
        ext x
        rw [LocallyConstant.coe_comap_apply]
        have hx : ptToNatUnionInfty.hom.hom x = (OnePoint.infty : nuT) := rfl
        rw [hx, deltaNU_infty]
        rfl
      rw [comap_smul, hι, smul_zero]
    rw [h, zero_comp])

/-- The cokernel projection computes the coordinate. -/
lemma pi_coord (m : ℕ) : cokernel.π incI ≫ coord m = mapLC m ≫ eZ.inv :=
  cokernel.π_desc incI (mapLC m ≫ eZ.inv) _

/-- The shift acts on the coordinates as `δ_m ↦ δ_{m-1}`. -/
lemma shift_mapLC_succ (j : ℕ) :
    freeFun.map natUnionInftyShift ≫ mapLC (j + 1) = mapLC j := by
  apply (freeHomLocallyConstantIntEquiv nuLP).injective
  rw [hcomp, mapLC, Equiv.apply_symm_apply, mapLC, Equiv.apply_symm_apply,
    show natUnionInftyShift.hom.hom = shiftC from rfl, comap_smul, comap_shift_delta_succ]

/-- The shift kills the zeroth coordinate. -/
lemma shift_mapLC_zero : freeFun.map natUnionInftyShift ≫ mapLC 0 = 0 := by
  apply (freeHomLocallyConstantIntEquiv nuLP).injective
  rw [fh_zero, hcomp, mapLC, Equiv.apply_symm_apply,
    show natUnionInftyShift.hom.hom = shiftC from rfl, comap_smul, comap_shift_delta_zero,
    smul_zero]

/-! ### The shift `P ⟶ P` and its action on coordinates -/

/-- The shift endomorphism of the null-sequence quotient. -/
noncomputable def shiftP : Pc ⟶ Pc :=
  cokernel.desc incI (freeFun.map natUnionInftyShift ≫ cokernel.π incI) (by
    show (freeFun.map ptToNatUnionInfty ≫ freeFun.map natUnionInftyShift) ≫
      cokernel.π incI = 0
    rw [← freeFun.map_comp, ptToNatUnionInfty_comp_shift]
    exact cokernel.condition incI)

lemma pi_shiftP :
    cokernel.π incI ≫ shiftP = freeFun.map natUnionInftyShift ≫ cokernel.π incI :=
  cokernel.π_desc incI (freeFun.map natUnionInftyShift ≫ cokernel.π incI) _

lemma shiftP_coord_succ (j : ℕ) : shiftP ≫ coord (j + 1) = coord j := by
  rw [← cancel_epi (cokernel.π incI), ← Category.assoc, pi_shiftP, Category.assoc, pi_coord,
    ← Category.assoc, shift_mapLC_succ]
  exact (pi_coord j).symm

lemma shiftP_coord_zero : shiftP ≫ coord 0 = 0 := by
  rw [← cancel_epi (cokernel.π incI), ← Category.assoc, pi_shiftP, Category.assoc, pi_coord,
    ← Category.assoc, shift_mapLC_zero, comp_zero]
  rw [zero_comp]

/-! ### The `δ`-condition -/

noncomputable def ptK (k : ℕ) : ptLP ⟶ nuLP :=
  ConcreteCategory.ofHom ⟨fun _ => (OnePoint.some k : nuLP), continuous_const⟩

/-- Pairing `pt k` with `δ_m` evaluates at `m = k`. -/
lemma comap_ptK_delta (m k : ℕ) :
    LocallyConstant.comap (ptK k).hom.hom (deltaNU m) =
      LocallyConstant.const ptT (deltaNU m (OnePoint.some k)) := by
  have hpt : ∀ x : ptT, (ptK k).hom.hom x = OnePoint.some k := fun _ => rfl
  exact congrFun (LocallyConstant.comap_const (ptK k).hom.hom (OnePoint.some k) hpt) (deltaNU m)

/-- The `δ`-condition of the statement. -/
lemma coord_delta (k m : ℕ) :
    freeFun.map (ptK k) ≫ (cokernel.π incI ≫ coord m) =
      if k = m then 𝟙 CondensedAnalytic.freePt else 0 := by
  rw [← cancel_mono eZ.hom, Category.assoc, pi_coord, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  by_cases h : k = m
  · subst h
    simp only [↓reduceIte]
    apply (freeHomLocallyConstantIntEquiv ptLP).injective
    rw [hcomp, mapLC, Equiv.apply_symm_apply, comap_smul, comap_ptK_delta, deltaNU_at,
      smul_const, mul_one]
    show LocallyConstant.const ptT cN = freeHomLocallyConstantIntEquiv ptLP eZ.hom
    rw [fh_eZ]
  · simp only [h, ↓reduceIte, zero_comp]
    apply (freeHomLocallyConstantIntEquiv ptLP).injective
    rw [fh_zero, hcomp, mapLC, Equiv.apply_symm_apply, comap_smul, comap_ptK_delta,
      deltaNU_ne m k h, smul_const, mul_zero]
    rfl

/-! ### Assembly -/

/-- The intertwiner `η : P ⟶ ∏_ℕ ℤ[pt]`. -/
noncomputable def eta : Pc ⟶ prodZq :=
  limit.lift Dq (Cone.mk Pc (Discrete.natTrans (fun n => coord n.as)))

lemma eta_pi (m : ℕ) : eta ≫ piQ m = coord m := limit.lift_π _ (Discrete.mk m)

/-- The right shift `R` on the product. -/
noncomputable def Rq : prodZq ⟶ prodZq :=
  limit.lift Dq (Cone.mk prodZq
    (Discrete.natTrans (fun n => match n.as with | 0 => 0 | k + 1 => piQ k)))

lemma Rq_pi_zero : Rq ≫ piQ 0 = 0 := limit.lift_π _ (Discrete.mk 0)

lemma Rq_pi_succ (j : ℕ) : Rq ≫ piQ (j + 1) = piQ j := limit.lift_π _ (Discrete.mk (j + 1))

/-- `η` intertwines the shifts. -/
lemma eta_shift : shiftP ≫ eta = eta ≫ Rq := by
  apply limit.hom_ext
  rintro ⟨m⟩
  rw [Category.assoc, eta_pi, Category.assoc]
  cases m with
  | zero => rw [Rq_pi_zero, comp_zero]; exact shiftP_coord_zero
  | succ j => rw [Rq_pi_succ, eta_pi j]; exact shiftP_coord_succ j

/-- **Sub-task 1b.** `NullseqToProdzIntertwineInput` holds unconditionally. -/
theorem nullseqToProdzIntertwineInput : CondensedAnalytic.NullseqToProdzIntertwineInput := by
  dsimp only [CondensedAnalytic.NullseqToProdzIntertwineInput]
  refine ⟨eta, eta_shift, ?_⟩
  change ∀ k m : ℕ,
    freeFun.map (ptK k) ≫ (cokernel.π incI ≫ (eta ≫ piQ m)) =
      if k = m then 𝟙 CondensedAnalytic.freePt else 0
  intro k m
  rw [eta_pi m]
  exact coord_delta k m

end CondensedAnalytic.Proofs
