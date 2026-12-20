/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Bounds for a scaled floor quotient

If the positive divisor `x` is at most `u`, then `⌊u / x⌋ * x` is strictly
greater than `u / 2`. The module also bounds the remainder `u - ⌊u / x⌋ * x`
by `u / 2` and provides both bounds together.
-/

public section
namespace ReasLib.Optimization.IntegerProgramming

/-- If `x1Star` is positive and at most `u`, the floor of `u / x1Star`, scaled by
`x1Star`, is strictly greater than half of `u`. -/
theorem floorDivMulGtHalf (u x1Star : ℝ) (hx1Star_pos : 0 < x1Star) (hxu : x1Star ≤ u) :
    u / 2 < (⌊u / x1Star⌋ : ℝ) * x1Star := by
  have hquot_ge_one : 1 ≤ u / x1Star := by
    simpa using (one_le_div₀ hx1Star_pos).2 hxu
  have hfloor : u / x1Star / 2 < (⌊u / x1Star⌋ : ℝ) := by
    simpa using Int.div_two_lt_floor (a := u / x1Star) hquot_ge_one
  have hscaled := mul_lt_mul_of_pos_right hfloor hx1Star_pos
  have hnormalize : (u / x1Star / 2) * x1Star = u / 2 := by
    field_simp [hx1Star_pos.ne']
  calc
    u / 2 = (u / x1Star / 2) * x1Star := hnormalize.symm
    _ < (⌊u / x1Star⌋ : ℝ) * x1Star := hscaled

/-- If `x1Star` is positive and at most `u`, subtracting the scaled floor quotient
from `u` leaves a residual at most half of `u`. -/
theorem subFloorDivMulLeHalf (u x1Star : ℝ) (hx1Star_pos : 0 < x1Star) (hxu : x1Star ≤ u) :
    u - (⌊u / x1Star⌋ : ℝ) * x1Star ≤ u / 2 := by
  have hhalf := floorDivMulGtHalf u x1Star hx1Star_pos hxu
  linarith

/-- The floor quotient scaling bound and its residual bound hold together under
positivity of `x1Star` and the inequality `x1Star ≤ u`. -/
theorem floorDivMulGtHalfAndSubFloorDivMulLeHalf (u x1Star : ℝ) (hx1Star_pos : 0 < x1Star) (hxu : x1Star ≤ u) :
    u / 2 < (⌊u / x1Star⌋ : ℝ) * x1Star ∧
      u - (⌊u / x1Star⌋ : ℝ) * x1Star ≤ u / 2 := by
  constructor
  · exact floorDivMulGtHalf u x1Star hx1Star_pos hxu
  · exact subFloorDivMulLeHalf u x1Star hx1Star_pos hxu

end ReasLib.Optimization.IntegerProgramming
