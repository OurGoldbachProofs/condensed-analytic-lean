import CondensedAnalytic.LightSolid

/-!
# First API for `IsLightSolid`

`CondensedAnalytic.IsLightSolid M` unfolds to `IsIso ((MonoidalClosed.pre (nullSeqSolidOp R)).app M)`.
Until now it was a *bare predicate* with no lemmas whatsoever — FACT_MAP §4.10 item 3 records this as
one of the four gaps blocking the universal-solidification theorem.

This module begins to close that gap by supplying the elementary API:

* `isLightSolid_iff_isIso_pre` — the defining characterisation, stated as an `iff`;
* `isLightSolid_isIso` / `isLightSolid_of_isIso` — unpacking and repacking the `IsIso` instance;
* `isLightSolid_iff_of_iso` — transfer across a module isomorphism, in `Iff` form.

These are deliberately weak but *usable*: they let downstream code treat `IsLightSolid` as the
`IsIso` statement it is, without unfolding by hand every time.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed

universe u

namespace CondensedAnalytic

variable {R : Type} [CommRing R]

/-- **Defining characterisation of light solidity.**

`M` is light solid exactly when precomposition with `1 - shift` is an isomorphism on `ihom P_R M`.
This is `Iff.rfl` after unfolding, but stating it makes `IsLightSolid` usable as a rewrite target
instead of forcing every caller to `unfold` the definition. -/
theorem isLightSolid_iff_isIso_pre (M : LightCondMod R) :
    IsLightSolid M ↔ IsIso ((MonoidalClosed.pre (nullSeqSolidOp R)).app M) :=
  Iff.rfl

/-- Unpack light solidity into the underlying `IsIso` instance. -/
theorem isLightSolid_isIso {M : LightCondMod R} (hM : IsLightSolid M) :
    IsIso ((MonoidalClosed.pre (nullSeqSolidOp R)).app M) :=
  hM

/-- Pack an `IsIso` instance into light solidity. -/
theorem isLightSolid_of_isIso {M : LightCondMod R}
    (h : IsIso ((MonoidalClosed.pre (nullSeqSolidOp R)).app M)) : IsLightSolid M :=
  h

/-- Light solidity transfers across isomorphisms of the module, in `Iff` form. -/
theorem isLightSolid_iff_of_iso {M N : LightCondMod R} (e : M ≅ N) :
    IsLightSolid M ↔ IsLightSolid N :=
  ⟨fun h => isLightSolid_of_iso h e, fun h => isLightSolid_of_iso h e.symm⟩

/-- **`pre` is contravariant in the first variable.**

`MonoidalClosed.pre_map` is the underlying fact; this is its `app`-level form, which is what the
solidity arguments actually consume (they always need the component at a fixed `M`). -/
theorem pre_comp_app {A₁ A₂ A₃ : LightCondMod R} [Closed A₁] [Closed A₂] [Closed A₃]
    (f : A₁ ⟶ A₂) (g : A₂ ⟶ A₃) (M : LightCondMod R) :
    (MonoidalClosed.pre (f ≫ g)).app M =
      (MonoidalClosed.pre g).app M ≫ (MonoidalClosed.pre f).app M := by
  rw [MonoidalClosed.pre_map]
  rfl

/-- **`pre` turns the identity into the identity.** -/
theorem pre_id_app {P : LightCondMod R} [Closed P] (M : LightCondMod R) :
    (MonoidalClosed.pre (𝟙 P)).app M = 𝟙 ((ihom P).obj M) := by
  rw [MonoidalClosed.pre_id]
  rfl

/-- **`pre` sends an isomorphism to an isomorphism.**

`pre` is not packaged as a functor in Mathlib, so this is proved by hand from `pre_map`: composing
`pre h.hom` with `pre h.inv` gives `pre (h.inv ≫ h.hom) = pre (𝟙 P) = 𝟙`. -/
theorem isIso_pre_of_iso {P : LightCondMod R} [Closed P] (h : P ≅ P) (M : LightCondMod R) :
    IsIso ((MonoidalClosed.pre (h.hom : P ⟶ P)).app M) := by
  have hunit : (MonoidalClosed.pre (h.hom : P ⟶ P)).app M ≫
      (MonoidalClosed.pre (h.inv : P ⟶ P)).app M = 𝟙 ((ihom P).obj M) := by
    rw [← pre_comp_app (f := h.inv) (g := h.hom), h.inv_hom_id, pre_id_app]
  have hcounit : (MonoidalClosed.pre (h.inv : P ⟶ P)).app M ≫
      (MonoidalClosed.pre (h.hom : P ⟶ P)).app M = 𝟙 ((ihom P).obj M) := by
    rw [← pre_comp_app (f := h.hom) (g := h.inv), h.hom_inv_id, pre_id_app]
  exact ⟨(MonoidalClosed.pre (h.inv : P ⟶ P)).app M, hunit, hcounit⟩
end CondensedAnalytic
