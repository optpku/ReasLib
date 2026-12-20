/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Principal representatives of angle differences

Subtracting the principal real representatives of two angles and coercing back to
`Real.Angle` gives their angle difference. If the difference of two real lifts is the
principal representative in one order, its absolute value also gives the magnitude of
the principal representative in the reverse order.
-/

public section

namespace Real.Angle

/-- Coercing the real difference of two principal angle representatives back to
`Real.Angle` gives the difference of the angles. -/
theorem coe_toReal_sub (θ ψ : Real.Angle) :
    ((θ.toReal - ψ.toReal : ℝ) : Real.Angle) = θ - ψ := by
  rw [Real.Angle.coe_sub, Real.Angle.coe_toReal θ, Real.Angle.coe_toReal ψ]

/-- The absolute principal representative of the angle obtained from the real
difference of two principal representatives equals that of the angle difference. -/
theorem abs_toReal_coe_toReal_sub (θ ψ : Real.Angle) :
    |((θ.toReal - ψ.toReal : ℝ) : Real.Angle).toReal| =
      |(θ - ψ).toReal| := by
  rw [coe_toReal_sub]

/-- If the real lift difference `L₂ - L₁` is the principal representative of
`θ₂ - θ₁`, the absolute principal representative of `θ₁ - θ₂` is
`|-(L₁ - L₂)|`. -/
theorem abs_toReal_sub_of_lift_sub
    {θ₁ θ₂ : Real.Angle} {L₁ L₂ : ℝ}
    (hsub : L₂ - L₁ = (θ₂ - θ₁).toReal) :
    |(θ₁ - θ₂).toReal| = |-(L₁ - L₂)| := by
  calc
    |(θ₁ - θ₂).toReal| = |(θ₂ - θ₁).toReal| := by
      rw [← neg_sub θ₂ θ₁, Real.Angle.abs_toReal_neg]
    _ = |L₂ - L₁| := by rw [hsub]
    _ = |-(L₁ - L₂)| := by rw [neg_sub]

end Real.Angle
