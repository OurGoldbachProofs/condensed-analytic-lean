import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Nuclear Modules, Trace-Class Morphisms, and Fredholm Foundations

Provides the closed symmetric monoidal categorical core for Clausen–Scholze's nuclear modules,
trace-class morphisms, and Fredholm analytic rings (`RealLocalLanglands.pdf` Ch. VI,
`Condensed Mathematics and Complex Geometry` `arXiv:2605.11731`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CondensedAnalytic

open CategoryTheory MonoidalCategory MonoidalClosed

section TraceClass

variable {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]

/-- The internal dual `X^∨ := (X ⟶[C] 𝟙_ C)` in a closed monoidal category. -/
noncomputable abbrev internalDual (X : C) : C :=
  (ihom X).obj (𝟙_ C)

/-- Canonical evaluation morphism `X ⊗ X^∨ ⟶ 𝟙_ C` (curried identity on `X^∨`). -/
noncomputable def internalEval (X : C) : X ⊗ internalDual X ⟶ 𝟙_ C :=
  MonoidalClosed.uncurry (𝟙 (internalDual X))

/-- Canonical morphism `(X^∨ ⊗ Y) ⟶ (X ⟶[C] Y)` assembling an element of `X^∨ ⊗ Y` into an internal
hom `X ⟶[C] Y`. -/
noncomputable def dualTensorToIhom (X Y : C) :
    internalDual X ⊗ Y ⟶ (ihom X).obj Y :=
  MonoidalClosed.curry <|
    (α_ X (internalDual X) Y).inv ≫ (internalEval X ▷ Y) ≫ (λ_ Y).hom

/-- A morphism `f : X ⟶ Y` in a closed monoidal category is **trace-class** (in the sense of
Clausen–Scholze, `RealLocalLanglands.pdf` Lemma III.1.6 / Prop. VI.1.5) if its curried form
`𝟙_ C ⟶ (X ⟶[C] Y)` factors through a witness `α : 𝟙_ C ⟶ X^∨ ⊗ Y`. -/
def IsTraceClass {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ α : 𝟙_ C ⟶ internalDual X ⊗ Y,
    α ≫ dualTensorToIhom X Y = MonoidalClosed.curry ((ρ_ X).hom ≫ f)

/-- Given a trace-class witness `α : 𝟙_ C ⟶ X^∨ ⊗ X` for an endomorphism `f : X ⟶ X` in a
symmetric monoidal closed category, its categorical trace is the scalar endomorphism `𝟙_ C ⟶ 𝟙_ C`
obtained by braiding and evaluating. -/
noncomputable def witnessTrace [SymmetricCategory C] {X : C}
    (α : 𝟙_ C ⟶ internalDual X ⊗ X) : 𝟙_ C ⟶ 𝟙_ C :=
  α ≫ (β_ (internalDual X) X).hom ≫ internalEval X

/-- Postcomposing a trace-class morphism `f : X ⟶ Y` with any `g : Y ⟶ Z` remains trace-class. -/
theorem isTraceClass_comp_right {X Y Z : C} {f : X ⟶ Y} (hf : IsTraceClass f) (g : Y ⟶ Z) :
    IsTraceClass (f ≫ g) := by
  rcases hf with ⟨α, hα⟩
  refine ⟨α ≫ (internalDual X ◁ g), ?_⟩
  rw [Category.assoc]
  have hnat : (internalDual X ◁ g) ≫ dualTensorToIhom X Z =
      dualTensorToIhom X Y ≫ (ihom X).map g := by
    unfold dualTensorToIhom
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_right]
    congr 1
    calc
      (X ◁ (internalDual X ◁ g)) ≫ (α_ X (internalDual X) Z).inv ≫ (internalEval X ▷ Z) ≫ (λ_ Z).hom
          = ((X ◁ (internalDual X ◁ g)) ≫ (α_ X (internalDual X) Z).inv) ≫ (internalEval X ▷ Z) ≫ (λ_ Z).hom := by
            simp only [Category.assoc]
      _ = ((α_ X (internalDual X) Y).inv ≫ ((X ⊗ internalDual X) ◁ g)) ≫ (internalEval X ▷ Z) ≫ (λ_ Z).hom := by
            rw [associator_inv_naturality_right]
      _ = (α_ X (internalDual X) Y).inv ≫ (((X ⊗ internalDual X) ◁ g) ≫ (internalEval X ▷ Z)) ≫ (λ_ Z).hom := by
            simp only [Category.assoc]
      _ = (α_ X (internalDual X) Y).inv ≫ ((internalEval X ▷ Y) ≫ (𝟙_ C ◁ g)) ≫ (λ_ Z).hom := by
            rw [← whisker_exchange]
      _ = (α_ X (internalDual X) Y).inv ≫ (internalEval X ▷ Y) ≫ ((𝟙_ C ◁ g) ≫ (λ_ Z).hom) := by
            simp only [Category.assoc]
      _ = (α_ X (internalDual X) Y).inv ≫ (internalEval X ▷ Y) ≫ (λ_ Y).hom ≫ g := by
            rw [leftUnitor_naturality]
      _ = ((α_ X (internalDual X) Y).inv ≫ (internalEval X ▷ Y) ≫ (λ_ Y).hom) ≫ g := by
            simp only [Category.assoc]
  rw [hnat, ← Category.assoc, hα, ← MonoidalClosed.curry_natural_right, Category.assoc]

end TraceClass

end CondensedAnalytic
