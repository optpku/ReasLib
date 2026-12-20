/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Three-decimal rounding tolerance

`Rat.roundsToThreeDecimals exact displayed` expresses that two rational
values differ by strictly less than `1 / 2000`. The strict inequality
excludes ties at half a thousandth.
-/

public section

/-- A rational number `exact` is compatible with a three-decimal display `displayed` when
the absolute difference between them is strictly less than one half-thousandth. -/
@[expose] def Rat.roundsToThreeDecimals (exact displayed : ℚ) : Prop :=
  |(exact : ℝ) - displayed| < (1 : ℝ) / 2000
