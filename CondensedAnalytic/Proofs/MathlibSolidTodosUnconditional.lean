import CondensedAnalytic.Wave3Assembly
import CondensedAnalytic.DischargedCore

/-!
# Unconditional Discharge of the Two Official Mathlib `Condensed/Solid.lean` TODOs

`Mathlib/Condensed/Solid.lean` carries two explicit `TODO`s at its head:

* line 23 — `TODO (slightly easier)`: `((profiniteSolid 𝔽ₚ).obj S).IsSolid` for `S : Profinite`;
* line 22 — `TODO (hard)`: `((profiniteSolid ℤ).obj S).IsSolid` for `S : Profinite`.

`Wave3Assembly` states both under the hypotheses `SolidLimitReducesToBaseInput` and a base case
(`MathlibSolidFpBaseInput` / `MathlibSolidIntBaseInput`). All three of those are discharged in
`CondensedAnalytic.DischargedCore`. This file records the **secondary consequences**: the two
official Mathlib TODOs, with no hypotheses left.
-/

namespace CondensedAnalytic

/-- **Official Mathlib `Condensed/Solid.lean` line 23 TODO, unconditionally.**

For every prime `p` and every profinite set `S`, the profinite solidification
`(profiniteSolid 𝔽ₚ).obj S` is solid. -/
theorem mathlib_solid_fp_todo_unconditional
    (p : ℕ) [Fact p.Prime] (S : Profinite.{0}) :
    CondensedMod.IsSolid (ULift.{1} (ZMod p))
      ((Condensed.profiniteSolid (ULift.{1} (ZMod p))).obj S) :=
  mathlib_solid_fp_todo_from_wave3a
    wave3a_solidLimitReducesToBase_discharged
    wave3a_mathlibSolidFpBase_discharged
    p S

/-- **Official Mathlib `Condensed/Solid.lean` line 22 `TODO (hard)`, unconditionally.**

For every profinite set `S`, the profinite solidification `(profiniteSolid ℤ).obj S` is solid. -/
theorem mathlib_solid_int_todo_unconditional
    (S : Profinite.{0}) :
    CondensedMod.IsSolid (ULift.{1} ℤ)
      ((Condensed.profiniteSolid (ULift.{1} ℤ)).obj S) :=
  mathlib_solid_int_todo_from_wave3a
    wave3a_solidLimitReducesToBase_discharged
    wave3a_mathlibSolidIntBase_discharged
    S

end CondensedAnalytic
