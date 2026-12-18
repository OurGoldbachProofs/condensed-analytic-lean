import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem Conjectures.Goldbach.GasProdzShiftIso : (let Z := CategoryTheory.MonoidalCategory.tensorUnit LightCondAb; let D := CategoryTheory.Discrete.functor (fun _ : ℕ => Z); let prodZ := CategoryTheory.Limits.limit D; let π (n : ℕ) : prodZ ⟶ Z := CategoryTheory.Limits.limit.π D ⟨n⟩; let R : prodZ ⟶ prodZ := CategoryTheory.Limits.limit.lift D (CategoryTheory.Limits.Cone.mk prodZ (CategoryTheory.Discrete.natTrans (fun n => match n.as with | 0 => 0 | k + 1 => π k))); CategoryTheory.IsIso (CategoryTheory.CategoryStruct.id prodZ - R)) := by
  dsimp only
  let Z := MonoidalCategory.tensorUnit LightCondAb
  let D := Discrete.functor (fun _ : ℕ => Z)
  let prodZ := limit D
  let π (n : ℕ) : prodZ ⟶ Z := limit.π D ⟨n⟩
  let R : prodZ ⟶ prodZ :=
    limit.lift D (Cone.mk prodZ (Discrete.natTrans (fun n => match n.as with | 0 => 0 | k + 1 => π k)))
  let S : prodZ ⟶ prodZ :=
    limit.lift D (Cone.mk prodZ (Discrete.natTrans (fun n => ∑ j ∈ Finset.range (n.as + 1), π j)))
  have hR0 : R ≫ π 0 = 0 := by
    simp [R, π]
  have hRsucc : ∀ k : ℕ, R ≫ π (k + 1) = π k := by
    intro k
    simp [R, π]
  have hS : ∀ n : ℕ, S ≫ π n = ∑ j ∈ Finset.range (n + 1), π j := by
    intro n
    simp [S, π]
  have htelescope : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), (𝟙 prodZ - R) ≫ π j) = π n := by
    intro n
    induction n with
    | zero =>
      rw [Finset.range_one, Finset.sum_singleton, Preadditive.sub_comp, Category.id_comp, hR0, sub_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Preadditive.sub_comp, Category.id_comp, hRsucc k, add_sub_cancel]
  refine ⟨⟨S, ?_, ?_⟩⟩
  · apply limit.hom_ext
    rintro ⟨n⟩
    change ((𝟙 prodZ - R) ≫ S) ≫ π n = 𝟙 prodZ ≫ π n
    rw [Category.assoc, Category.id_comp, hS n, Preadditive.comp_sum, htelescope n]
  · apply limit.hom_ext
    rintro ⟨n⟩
    change (S ≫ (𝟙 prodZ - R)) ≫ π n = 𝟙 prodZ ≫ π n
    rw [Category.assoc, Category.id_comp, Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub]
    cases n with
    | zero =>
      rw [hS 0, hR0, Limits.comp_zero, sub_zero, Finset.range_one, Finset.sum_singleton]
    | succ k =>
      rw [hS (k + 1), hRsucc k, hS k, Finset.sum_range_succ, add_sub_cancel_left]

