module

public import Mathlib.RingTheory.Localization.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order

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
