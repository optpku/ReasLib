/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Localization.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order

/-!
# Integer rationals and their real casts

A rational number is in the image of the localization map from the integers
if and only if its real cast is in the image of the integer cast into the reals.
-/

public section

open IsLocalization

namespace Rat

/-- A rational number is integral over `ℤ` exactly when its real image is an integer cast. -/
theorem cast_real_mem_intCast_range_iff (q : ℚ) :
    ((q : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ)) ↔ IsInteger ℤ q := by
  rw [Rat.isLocalizationIsInteger_iff]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, by exact_mod_cast hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by exact_mod_cast hz⟩

end Rat
