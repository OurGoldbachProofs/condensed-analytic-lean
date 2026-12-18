import Mathlib.Condensed.Light.Limits
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

open CategoryTheory CategoryTheory.Limits

theorem Conjectures.Goldbach.GasEilenbergSwindleK0 : ((∀ (R : Type) [CommRing R] (G : Type) [AddCommGroup G] (χ : LightCondMod R → G), (∀ X Y : LightCondMod R, Nonempty (X ≅ Y) → χ X = χ Y) → (∀ X Y : LightCondMod R, χ (CategoryTheory.Limits.biprod X Y) = χ X + χ Y) → ∀ X : LightCondMod R, χ X = 0) ∧ (∀ (R : Type) [CommRing R] [Nontrivial R] (m n : ℕ), Nonempty ((Fin m → R) ≃ₗ[R] (Fin n → R)) → m = n)) := by
  constructor
  · intro R _ G _ χ hi ha X
    let F : ℕ → LightCondMod R := fun _ => X
    let P := ∏ᶜ F
    let split : P ⟶ biprod X P :=
      biprod.lift (Pi.π F 0) (Pi.lift (f := F) fun n => Pi.π F (n + 1))
    let coords : ℕ → (biprod X P ⟶ X)
      | 0 => biprod.fst
      | n + 1 => biprod.snd ≫ Pi.π F n
    let join : biprod X P ⟶ P := Pi.lift (f := F) coords
    have e : Nonempty (P ≅ biprod X P) := by
      refine ⟨⟨split, join, ?_, ?_⟩⟩
      · apply Pi.hom_ext (f := F)
        intro n
        rw [Category.assoc, show join ≫ Pi.π F n = coords n from Pi.lift_comp_π _ _, Category.id_comp]
        cases n with
        | zero => exact biprod.lift_fst _ _
        | succ n =>
          change split ≫ biprod.snd ≫ Pi.π F n = _
          rw [← Category.assoc, show split ≫ biprod.snd = _ from biprod.lift_snd _ _]
          exact Pi.lift_comp_π _ _
      · apply biprod.hom_ext
        · rw [Category.assoc, Category.id_comp]
          unfold split
          rw [biprod.lift_fst]
          exact Pi.lift_comp_π coords 0
        · apply Pi.hom_ext (f := F)
          intro n
          simp only [split, Category.assoc, biprod.lift_snd_assoc, Pi.lift_comp_π, Category.id_comp]
          exact Pi.lift_comp_π coords (n + 1)
    exact add_right_cancel ((ha X P).symm.trans ((hi P _ e).symm.trans (zero_add _).symm))
  · intro R _ _ m n h
    exact eq_of_fin_equiv R h.some
