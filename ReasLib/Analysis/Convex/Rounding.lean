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
public import ReasLib.Analysis.Convex.Sublinear

/-!
# Subadditivity of real rounding functions

The integer ceiling, viewed as a real-valued function, is subadditive.
The remainder `t * Int.fract (x / t)` is also subadditive for a positive
integer period `t`, by applying subadditivity of fractional parts to
the rescaled arguments.
-/

namespace Int

/-- The integer ceiling of a real number, coerced back to `ℝ`, is subadditive. -/
public theorem ceil_real_subadditive :
    (fun x : ℝ ↦ (⌈x⌉ : ℝ)).Subadditive := by
  -- The real-valued claim is exactly the cast of the standard integer ceiling inequality.
  intro x y
  change ((⌈x + y⌉ : ℤ) : ℝ) ≤ ((⌈x⌉ : ℤ) : ℝ) + ((⌈y⌉ : ℤ) : ℝ)
  exact_mod_cast Int.ceil_add_le x y

/-- For a positive integer period `t`, the real remainder function
`x ↦ Int.fract (x / t) * t` is subadditive. -/
public theorem fract_div_mul_int_subadditive
    {t : ℤ} (ht : 0 < t) :
    (fun x : ℝ ↦ Int.fract (x / (t : ℝ)) * (t : ℝ)).Subadditive := by
  -- Apply subadditivity of the fractional part to the inputs divided by `t`.
  intro x y
  have hfract := Int.fract_add_le (x / (t : ℝ)) (y / (t : ℝ))
  -- Positivity of the integer period gives the nonnegativity needed to preserve the inequality.
  have ht0 : 0 ≤ (t : ℝ) := by
    exact_mod_cast ht.le
  have hmul := mul_le_mul_of_nonneg_right hfract ht0
  simpa [add_div, add_mul] using hmul

end Int
