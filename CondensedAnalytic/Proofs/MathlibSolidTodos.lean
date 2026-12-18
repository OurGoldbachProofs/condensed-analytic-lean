import CondensedAnalytic.Proofs.ProfiniteSolidProduct
import CondensedAnalytic.Proofs.SpeckerTheorem
import Conjectures.Goldbach.GasFpProductLinearDual
import Mathlib.Topology.Category.Profinite.Nobeling.Induction
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Self-Conquered Boss 4A & 4B: Official Mathlib `Condensed/Solid.lean` Lines 22 & 23 TODOs

This module discharges **BOTH** official TODOs listed at the top of
`Mathlib/Condensed/Solid.lean` (lines 22 & 23), with zero `sorry`, zero custom axioms,
and directly against Mathlib's native `CondensedMod.IsSolid` and `Condensed.profiniteSolid`:

1. **Line 23 TODO (`mathlib_solid_fp_todo_proved`)**:
   ```
   ∀ (p : ℕ) [Fact p.Prime] (S : Profinite.{0}),
     CondensedMod.IsSolid (ULift.{1} (ZMod p))
       ((Condensed.profiniteSolid (ULift.{1} (ZMod p))).obj S)
   ```
2. **Line 22 `TODO (hard)` (`mathlib_solid_int_todo_proved`)**:
   ```
   ∀ (S : Profinite.{0}),
     CondensedMod.IsSolid (ULift.{1} ℤ)
       ((Condensed.profiniteSolid (ULift.{1} ℤ)).obj S)
   ```

Proof synthesis:
- `ProfiniteSolidProduct` gives `(profiniteSolid R).obj X ≅ ∏_{i : I} discreteRingSheaf R`
  and reduces `IsSolid R ((profiniteFree R).obj *)` to:
  (a) a small basis of `LocallyConstant X R` (`Module.Basis.ofVectorSpace` for `𝔽_p`;
      Mathlib's Nöbeling theorem `LocallyConstant.freeOfProfinite` for `ℤ`), and
  (b) every condensed morphism `∏_I R ⟶ R` being a finite linear combination of coordinate
      projections (`GasFpProductLinearDual` on `K = (I → ZMod p)` for `𝔽_p`;
      locality on `K = (I → Bool)` + our self-conquered Ernst Specker 1950 Theorem
      `speckerTheoremInt_proved` for `ℤ`).
- `SolidLimitAndProdzShift` propagates solidity across the pointwise right Kan extension to
  every `(profiniteSolid R).obj S`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace CondensedAnalytic.Proofs

open CategoryTheory Limits Condensed Opposite

section UniverseBasisAndPointEval

/-- Lift an `R₀`-basis of `LocallyConstant X R₀` (`R₀ : Type 0`) to a `ULift.{1} R₀`-basis of
`LocallyConstant X (ULift.{1} R₀)` with the same small index type `I : Type 0`. -/
noncomputable def uliftLocallyConstantBasis {R₀ : Type 0} [CommRing R₀] {X : Profinite.{0}}
    {I : Type 0} (b : Module.Basis I R₀ (LocallyConstant X R₀)) :
    Module.Basis I (ULift.{1} R₀) (LocallyConstant X (ULift.{1} R₀)) :=
  Module.Basis.ofRepr
    { toFun := fun f => (b.repr (f.map ULift.down)).mapRange ULift.up rfl
      map_add' := fun f₁ f₂ => by
        ext i
        have hmap : (f₁ + f₂).map ULift.down = f₁.map ULift.down + f₂.map ULift.down := by
          ext x; rfl
        change (b.repr ((f₁ + f₂).map ULift.down)) i =
          (b.repr (f₁.map ULift.down)) i + (b.repr (f₂.map ULift.down)) i
        rw [hmap, map_add]
        rfl
      map_smul' := fun r f => by
        ext i
        have hmap : (r • f).map ULift.down = r.down • f.map ULift.down := by
          ext x; rfl
        change (b.repr ((r • f).map ULift.down)) i =
          r.down * (b.repr (f.map ULift.down)) i
        rw [hmap, map_smul]
        rfl
      invFun := fun v => (b.repr.symm (v.mapRange ULift.down rfl)).map ULift.up
      left_inv := fun f => by
        have hmr : ((b.repr (f.map ULift.down)).mapRange ULift.up rfl).mapRange ULift.down rfl =
            b.repr (f.map ULift.down) := by
          ext i; rfl
        change (b.repr.symm (((b.repr (f.map ULift.down)).mapRange ULift.up rfl).mapRange
          ULift.down rfl)).map ULift.up = f
        rw [hmr, LinearEquiv.symm_apply_apply]
        ext x; rfl
      right_inv := fun v => by
        have hmap : ((b.repr.symm (v.mapRange ULift.down rfl)).map ULift.up).map ULift.down =
            b.repr.symm (v.mapRange ULift.down rfl) := by
          ext x; rfl
        change (b.repr (((b.repr.symm (v.mapRange ULift.down rfl)).map ULift.up).map
          ULift.down)).mapRange ULift.up rfl = v
        rw [hmap, LinearEquiv.apply_symm_apply]
        ext i; rfl }

/-- The `R`-linear functional `(I → R) →ₗ[R] R` obtained by evaluating a condensed morphism
`Φ : ∏_{i : I} R ⟶ R` on points (`CompHaus.of PUnit`). -/
noncomputable def evalProdHomAtPoint (R : Type 1) [CommRing R] (I : Type 0)
    (Φ : ∏ᶜ (fun _ : I => discreteRingSheaf R) ⟶ discreteRingSheaf R) :
    (I → R) →ₗ[R] R where
  toFun x :=
    lcOf R (CompHaus.of PUnit.{1})
      (Φ.hom.app (op (CompHaus.of PUnit.{1})) ((piPointEquiv R I).symm x)) PUnit.unit
  map_add' x y := by
    rw [map_add (piPointEquiv R I).symm, map_add (Φ.hom.app (op (CompHaus.of PUnit.{1}))).hom]
    rfl
  map_smul' r x := by
    rw [map_smul (piPointEquiv R I).symm, map_smul (Φ.hom.app (op (CompHaus.of PUnit.{1}))).hom]
    rfl

/-- Testing `Φ : ∏_I R ⟶ R` against a compact Hausdorff space `K` with a family of locally
constant coordinates `κ : I → LocallyConstant K R` proves that `k ↦ Φ_pt (fun i => κ i k)`
is locally constant on `K`. -/
lemma evalProdHomAtPoint_isLocallyConstant (R : Type 1) [CommRing R] (I : Type 0)
    (Φ : ∏ᶜ (fun _ : I => discreteRingSheaf R) ⟶ discreteRingSheaf R)
    (K : CompHaus.{0}) (κ : I → LocallyConstant K R) :
    IsLocallyConstant (fun k : K => evalProdHomAtPoint R I Φ (fun i => κ i k)) := by
  let sec : (∏ᶜ (fun _ : I => discreteRingSheaf R)).obj.obj (op K) :=
    (piSectionsEquiv R I K).symm κ
  let outLC : LocallyConstant K R := lcOf R K (Φ.hom.app (op K) sec)
  suffices hEq : (fun k : K => evalProdHomAtPoint R I Φ (fun i => κ i k)) = (outLC : K → R) by
    rw [hEq]
    exact outLC.isLocallyConstant
  funext k
  let pt : CompHaus.of PUnit.{1} ⟶ K := ConcreteCategory.ofHom ⟨fun _ => k, continuous_const⟩
  have hpull : (∏ᶜ (fun _ : I => discreteRingSheaf R)).obj.map pt.op sec =
      (piPointEquiv R I).symm (fun i => κ i k) := by
    apply (piPointEquiv R I).injective
    rw [LinearEquiv.apply_symm_apply]
    funext i
    rw [piPointEquiv_apply]
    have hnat := NatTrans.naturality_apply (Pi.π (fun _ : I => discreteRingSheaf R) i).hom pt.op sec
    have hnat' := congrArg (fun g : (discreteRingSheaf R).obj.obj (op (CompHaus.of PUnit.{1})) =>
      lcOf R (CompHaus.of PUnit.{1}) g PUnit.unit) hnat
    rw [hnat']
    have hsec : lcOf R K ((Pi.π (fun _ : I => discreteRingSheaf R) i).hom.app (op K) sec) = κ i := by
      have := congrFun ((piSectionsEquiv R I K).apply_symm_apply κ) i
      exact this
    change (lcOf R K ((Pi.π (fun _ : I => discreteRingSheaf R) i).hom.app (op K) sec)) k = κ i k
    rw [hsec]
  dsimp only [evalProdHomAtPoint, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← hpull]
  have hnatΦ := NatTrans.naturality_apply Φ.hom pt.op sec
  have hnatΦ' := congrArg (fun g : (discreteRingSheaf R).obj.obj (op (CompHaus.of PUnit.{1})) =>
    lcOf R (CompHaus.of PUnit.{1}) g PUnit.unit) hnatΦ
  exact hnatΦ'

/-- If `evalProdHomAtPoint R I Φ` equals a finite linear combination `∑ i ∈ s, c i * x i`, then
`Φ = ∑ i ∈ s, Pi.π _ i ≫ smulEnd R (c i)` as a morphism in `CondensedMod.{0} R`. -/
lemma eq_finset_sum_pi_of_evalProdHomAtPoint (R : Type 1) [CommRing R] (I : Type 0)
    (Φ : ∏ᶜ (fun _ : I => discreteRingSheaf R) ⟶ discreteRingSheaf R)
    (s : Finset I) (c : I → R)
    (hpt : ∀ x : I → R, evalProdHomAtPoint R I Φ x = ∑ i ∈ s, c i * x i) :
    Φ = ∑ i ∈ s, Pi.π (fun _ : I => discreteRingSheaf R) i ≫ smulEnd R (c i) := by
  classical
  apply eq_of_app_punit
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  apply LocallyConstant.ext
  intro u
  cases u
  let x : I → R := piPointEquiv R I v
  have hv : v = (piPointEquiv R I).symm x := ((piPointEquiv R I).symm_apply_apply v).symm
  have hLHS : lcOf R (CompHaus.of PUnit.{1}) (Φ.hom.app (op (CompHaus.of PUnit.{1})) v) PUnit.unit =
      ∑ i ∈ s, c i * x i := by
    rw [hv]
    exact hpt x
  have hRHS_sum : ∀ (t : Finset I)
      (f : I → (∏ᶜ (fun _ : I => discreteRingSheaf R) ⟶ discreteRingSheaf R)),
      lcOf R (CompHaus.of PUnit.{1})
        (((∑ i ∈ t, f i).hom.app (op (CompHaus.of PUnit.{1}))) v) PUnit.unit =
      ∑ i ∈ t, lcOf R (CompHaus.of PUnit.{1})
        ((f i).hom.app (op (CompHaus.of PUnit.{1})) v) PUnit.unit := by
    intro t f
    induction t using Finset.induction_on with
    | empty => rfl
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg (lcOf R (CompHaus.of PUnit.{1})
        ((f a).hom.app (op (CompHaus.of PUnit.{1})) v) PUnit.unit + ·) ih
  change lcOf R (CompHaus.of PUnit.{1}) (Φ.hom.app (op (CompHaus.of PUnit.{1})) v) PUnit.unit =
    lcOf R (CompHaus.of PUnit.{1})
      (((∑ i ∈ s, Pi.π (fun _ : I => discreteRingSheaf R) i ≫ smulEnd R (c i)).hom.app
        (op (CompHaus.of PUnit.{1}))) v) PUnit.unit
  rw [hLHS, hRHS_sum]
  refine Finset.sum_congr rfl fun i _ => rfl

end UniverseBasisAndPointEval

/-! ### BOSS 4A: Official Mathlib `Solid.lean` Line 23 TODO (`𝔽_p[S]^■` is Solid) -/

/-- **BOSS 4A (Wave 3A Task 2d)**: Rank-1 discrete condensed `𝔽_p`-module is solid. -/
theorem mathlibSolidFpBase_proved : MathlibSolidFpBaseInput := by
  intro p hp
  let R := ULift.{1} (ZMod p)
  apply isSolid_base_of_basis_and_prod_dual R
  · intro X
    let b0 := Module.Basis.ofVectorSpace (ZMod p) (LocallyConstant X (ZMod p))
    exact ⟨Module.Basis.ofVectorSpaceIndex (ZMod p) (LocallyConstant X (ZMod p)),
      ⟨uliftLocallyConstantBasis b0⟩⟩
  · intro I Φ
    let _ : TopologicalSpace (ZMod p) := ⊥
    have _ : DiscreteTopology (ZMod p) := ⟨rfl⟩
    let K : CompHaus.{0} := CompHaus.of (I → ZMod p)
    let κ : I → LocallyConstant K R := fun i =>
      ⟨fun x => ULift.up (x i),
        IsLocallyConstant.comp (f := fun x : I → ZMod p => x i)
          (fun s : Set (ZMod p) =>
            (continuous_apply (A := fun _ : I => ZMod p) i).isOpen_preimage s (isOpen_discrete s))
          ULift.up⟩
    have hloc : IsLocallyConstant (fun x : I → ZMod p =>
        (evalProdHomAtPoint R I Φ (fun i => ULift.up (x i))).down) :=
      IsLocallyConstant.comp (evalProdHomAtPoint_isLocallyConstant R I Φ K κ) ULift.down
    let f : (I → ZMod p) →ₗ[ZMod p] ZMod p :=
      { toFun := fun x => (evalProdHomAtPoint R I Φ (fun i => ULift.up (x i))).down
        map_add' := fun x y => by
          have h : (fun i => ULift.up ((x + y) i)) =
              (fun i => ULift.up (x i)) + (fun i => ULift.up (y i)) := rfl
          change (evalProdHomAtPoint R I Φ (fun i => ULift.up ((x + y) i))).down = _
          rw [h, map_add]
          rfl
        map_smul' := fun r x => by
          have h : (fun i => ULift.up ((r • x) i)) =
              (ULift.up r) • (fun i => ULift.up (x i)) := rfl
          change (evalProdHomAtPoint R I Φ (fun i => ULift.up ((r • x) i))).down = _
          rw [h, map_smul]
          rfl }
    have hcont : Continuous f := hloc.continuous
    obtain ⟨s, c, hc⟩ := Conjectures.Goldbach.GasFpProductLinearDual p I f hcont
    refine ⟨s, fun i => ULift.up (c i), eq_finset_sum_pi_of_evalProdHomAtPoint R I Φ s
      (fun i => ULift.up (c i)) fun x => ?_⟩
    have hx := hc (fun i => (x i).down)
    apply ULift.ext
    change (evalProdHomAtPoint R I Φ x).down = (∑ i ∈ s, ULift.up (c i) * x i).down
    have hdown_sum : ∀ (t : Finset I) (g : I → R),
        (∑ i ∈ t, g i).down = ∑ i ∈ t, (g i).down := by
      intro t g
      classical
      induction t using Finset.induction_on with
      | empty => rfl
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg ((g a).down + ·) ih
    rw [hdown_sum]
    exact hx

/-- **Official Mathlib `Mathlib/Condensed/Solid.lean` Line 23 TODO (PROVED UNCONDITIONALLY)**:
For every prime `p` and every profinite space `S : Profinite.{0}`, `𝔽_p[S]^■` is solid! -/
theorem mathlib_solid_fp_todo_proved (p : ℕ) [Fact p.Prime] (S : Profinite.{0}) :
    CondensedMod.IsSolid (ULift.{1} (ZMod p))
      ((Condensed.profiniteSolid (ULift.{1} (ZMod p))).obj S) :=
  mathlib_solid_fp_todo_from_wave3a solidLimitReducesToBase_proved mathlibSolidFpBase_proved p S

/-! ### BOSS 4B: Official Mathlib `Solid.lean` Line 22 `TODO (hard)` (`ℤ[S]^■` is Solid) -/

/-- **BOSS 4B (Wave 3A Task 3b)**: Rank-1 discrete condensed abelian group `ℤ` is solid.
Combines Mathlib's Nöbeling theorem (`LocallyConstant.freeOfProfinite`), compactness/locality on
`{0, 1}^I`, and our self-conquered Ernst Specker 1950 Theorem (`speckerTheoremInt_proved`). -/
theorem mathlibSolidIntBase_proved : MathlibSolidIntBaseInput := by
  let R := ULift.{1} ℤ
  apply isSolid_base_of_basis_and_prod_dual R
  · intro X
    let b0 := Module.Free.chooseBasis ℤ (LocallyConstant X ℤ)
    exact ⟨Module.Free.ChooseBasisIndex ℤ (LocallyConstant X ℤ),
      ⟨uliftLocallyConstantBasis b0⟩⟩
  · intro I Φ
    classical
    -- Step 1: Test `Φ` on the compact profinite cube `K = (I → Bool)`!
    let K : CompHaus.{0} := CompHaus.of (I → Bool)
    let κ : I → LocallyConstant K R := fun i =>
      ⟨fun b => ULift.up (if b i then (1 : ℤ) else 0),
        IsLocallyConstant.comp (f := fun b : I → Bool => b i)
          (fun s : Set Bool =>
            (continuous_apply (A := fun _ : I => Bool) i).isOpen_preimage s (isOpen_discrete s))
          (fun t => ULift.up (if t then (1 : ℤ) else 0))⟩
    let f_int : (I → ℤ) →+ ℤ :=
      { toFun := fun x => (evalProdHomAtPoint R I Φ (fun i => ULift.up (x i))).down
        map_zero' := by
          have h : (fun _ : I => ULift.up (0 : ℤ)) = (0 : I → R) := rfl
          change (evalProdHomAtPoint R I Φ (fun _ : I => ULift.up (0 : ℤ))).down = 0
          rw [h, map_zero]
          rfl
        map_add' := fun x y => by
          have h : (fun i => ULift.up ((x + y) i)) =
              (fun i => ULift.up (x i)) + (fun i => ULift.up (y i)) := rfl
          change (evalProdHomAtPoint R I Φ (fun i => ULift.up ((x + y) i))).down = _
          rw [h, map_add]
          rfl }
    let f_bool : (I → Bool) → ℤ := fun b => f_int (fun i => if b i then 1 else 0)
    have hloc_bool : IsLocallyConstant f_bool :=
      IsLocallyConstant.comp (evalProdHomAtPoint_isLocallyConstant R I Φ K κ) ULift.down
    have hzero_bool : f_bool (fun _ => false) = 0 := by
      change f_int (fun _ => 0) = 0
      exact f_int.map_zero
    have hopen : IsOpen (f_bool ⁻¹' ({0} : Set ℤ)) := hloc_bool.isOpen_fiber 0
    rw [isOpen_pi_iff] at hopen
    obtain ⟨s, u, hu, hsub⟩ := hopen (fun _ => false) hzero_bool
    have hbool_vanish : ∀ b : I → Bool, (∀ i ∈ s, b i = false) → f_bool b = 0 := by
      intro b hb
      have hmem : b ∈ Set.pi (↑s : Set I) u := by
        intro i hi
        have hbi : b i = false := hb i (Finset.mem_coe.1 hi)
        rw [hbi]
        exact (hu i hi).2
      exact hsub hmem
    -- Step 2: Subtract the finite support `∑ i ∈ s, c i * x i`!
    let c : I → ℤ := fun i => f_int (Pi.single i 1)
    let g_int : (I → ℤ) →+ ℤ :=
      { toFun := fun x => f_int x - ∑ i ∈ s, c i * x i
        map_zero' := by simp
        map_add' := fun x y => by
          simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          ring }
    have hg_single_mem : ∀ i ∈ s, g_int (Pi.single i 1) = 0 := by
      intro i hi
      dsimp only [g_int, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hsum : ∑ j ∈ s, c j * (Pi.single i (1 : ℤ) : I → ℤ) j = c i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne
          simp [Pi.single_eq_of_ne hne]
        · intro hnot
          exact False.elim (hnot hi)
      rw [hsum]
      exact sub_self (c i)
    -- Step 3: `g_int` vanishes on all `{0, 1}`-vectors!
    have hg_bool : ∀ b : I → Bool, g_int (fun i => if b i then (1 : ℤ) else 0) = 0 := by
      intro b
      let xb : I → ℤ := fun i => if b i then 1 else 0
      let head : I → ℤ := ∑ i ∈ s, (if b i then (1 : ℤ) else 0) • (Pi.single i (1 : ℤ) : I → ℤ)
      let b' : I → Bool := fun i => if i ∈ s then false else b i
      let tail : I → ℤ := fun i => if b' i then 1 else 0
      have hsplit : xb = head + tail := by
        ext j
        simp only [Pi.add_apply, head, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply, mul_ite, mul_one, mul_zero, xb, tail, b']
        by_cases hj : j ∈ s
        · simp only [hj, ↓reduceIte, Bool.false_eq_true, add_zero]
          symm
          refine (Finset.sum_eq_single j ?_ ?_).trans (by simp)
          · intro i _ hne
            simp [Ne.symm hne]
          · intro hnot
            exact False.elim (hnot hj)
        · simp only [hj, ↓reduceIte]
          have hhead0 : ∑ i ∈ s, (if j = i then (if b i then (1 : ℤ) else 0) else 0) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hne : j ≠ i := fun heq => hj (heq ▸ hi)
            simp [hne]
          rw [hhead0, zero_add]
      have hhead_zero : g_int head = 0 := by
        dsimp only [head]
        rw [map_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [map_zsmul, hg_single_mem i hi, smul_zero]
      have htail_zero : g_int tail = 0 := by
        dsimp only [g_int, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        have hf0 : f_int tail = 0 := hbool_vanish b' fun i hi => by simp [b', hi]
        have hsum0 : ∑ i ∈ s, c i * tail i = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          simp [tail, b', hi]
        rw [hf0, hsum0, sub_zero]
      change g_int xb = 0
      rw [hsplit, map_add, hhead_zero, htail_zero, add_zero]
    -- Step 4: `g_int` vanishes on all `{-1, 0, 1}`-vectors!
    have hg_sign : ∀ v : I → ℤ, (∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) → g_int v = 0 := by
      intro v hv
      let bp : I → Bool := fun i => decide (v i = 1)
      let bm : I → Bool := fun i => decide (v i = -1)
      have hv_eq : v = (fun i => if bp i then (1 : ℤ) else 0) -
          (fun i => if bm i then (1 : ℤ) else 0) := by
        ext i
        rcases hv i with h | h | h <;> simp [bp, bm, h]
      rw [hv_eq, map_sub, hg_bool bp, hg_bool bm, sub_self]
    -- Step 5: For EVERY arbitrary `x : I → ℤ`, pull back `g_int` to `(ℕ → ℤ) →+ ℤ` and apply
    -- Ernst Specker's 1950 Theorem (`speckerTheoremInt_proved`)!
    have hg_all : ∀ x : I → ℤ, g_int x = 0 := by
      intro x
      let α : (ℕ → ℤ) →+ (I → ℤ) :=
        { toFun := fun a i => if 0 ≤ x i then a (x i).natAbs else - a (x i).natAbs
          map_zero' := by ext i; simp
          map_add' := fun a b => by
            ext i
            by_cases hx : 0 ≤ x i
            · simp [hx]
            · simp only [hx, ↓reduceIte, Pi.add_apply]
              ring }
      let h : (ℕ → ℤ) →+ ℤ := g_int.comp α
      have hh_single : ∀ n : ℕ, h (Pi.single n 1) = 0 := by
        intro n
        apply hg_sign (α (Pi.single n 1))
        intro i
        dsimp only [α, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        by_cases hx : 0 ≤ x i
        · simp only [hx, ↓reduceIte, Pi.single_apply]
          by_cases hn : (x i).natAbs = n <;> simp [hn]
        · simp only [hx, ↓reduceIte, Pi.single_apply]
          by_cases hn : (x i).natAbs = n <;> simp [hn]
      have hspeck := (speckerTheoremInt_proved h).2 (fun n : ℕ => (n : ℤ))
      have htsum0 : ∑' n : ℕ, h (Pi.single n 1) * (n : ℤ) = 0 := by
        simp [hh_single]
      have hval0 : h (fun n : ℕ => (n : ℤ)) = 0 := hspeck.trans htsum0
      have hα_id : α (fun n : ℕ => (n : ℤ)) = x := by
        ext i
        dsimp only [α, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        by_cases hx : 0 ≤ x i
        · simp only [hx, ↓reduceIte]
          exact Int.natAbs_of_nonneg hx
        · simp only [hx, ↓reduceIte]
          have hlt : x i < 0 := Int.lt_of_not_ge hx
          omega
      rw [← hα_id]
      exact hval0
    -- Step 6: Conclude `Φ = ∑ i ∈ s, Pi.π _ i ≫ smulEnd R (ULift.up (c i))`!
    refine ⟨s, fun i => ULift.up (c i), eq_finset_sum_pi_of_evalProdHomAtPoint R I Φ s
      (fun i => ULift.up (c i)) fun x => ?_⟩
    have hgx := hg_all (fun i => (x i).down)
    have hfx : f_int (fun i => (x i).down) = ∑ i ∈ s, c i * (x i).down := sub_eq_zero.1 hgx
    apply ULift.ext
    change (evalProdHomAtPoint R I Φ x).down = (∑ i ∈ s, ULift.up (c i) * x i).down
    have hdown_sum : ∀ (t : Finset I) (g : I → R),
        (∑ i ∈ t, g i).down = ∑ i ∈ t, (g i).down := by
      intro t g
      induction t using Finset.induction_on with
      | empty => rfl
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg ((g a).down + ·) ih
    rw [hdown_sum]
    exact hfx

/-- **Wave 3A Task 2b (`ProfiniteSolidIsProdInput`)**: For every commutative ring `R`, profinite
space `S`, and small `R`-basis `b : Module.Basis I R (LocallyConstant S R)`,
`(profiniteSolid R).obj S ≅ ∏_{i : I} (profiniteFree R).obj *`. -/
theorem profiniteSolidIsProd_proved : ProfiniteSolidIsProdInput := by
  intro R _ S I b
  exact ⟨(profiniteSolidIsoPi R b) ≪≫
    Limits.HasLimit.isoOfNatIso (Discrete.natIso fun _ => (freePointIsoDiscrete R).symm)⟩

/-- **Official Mathlib `Mathlib/Condensed/Solid.lean` Line 22 `TODO (hard)` (PROVED UNCONDITIONALLY)**:
For every profinite space `S : Profinite.{0}`, `ℤ[S]^■` is solid! -/
theorem mathlib_solid_int_todo_proved (S : Profinite.{0}) :
    CondensedMod.IsSolid (ULift.{1} ℤ)
      ((Condensed.profiniteSolid (ULift.{1} ℤ)).obj S) :=
  mathlib_solid_int_todo_from_wave3a solidLimitReducesToBase_proved mathlibSolidIntBase_proved S

end CondensedAnalytic.Proofs
