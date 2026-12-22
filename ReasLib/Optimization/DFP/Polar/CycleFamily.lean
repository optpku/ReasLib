/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Rational coordinates of the limiting DFP two-cycle

The limiting two-cycle family uses the base angle `a = 2π / 9` and a real
parameter `ν`. Its two coordinates `cycleZ ν` and `cycleW ν` are rational
functions with common denominator `2ν - a`. The module also defines their
associated rational normalization factor `cycleK ν`.
-/

public section

noncomputable section

namespace DFP.Polar

/- ReasLib/Optimization/DFP/Polar/CycleFamily.lean: The rational limiting two-cycle family
from DFP-ReasBook-4-32-1. -/
/-- The limiting-cycle angle `a = 2 * π / 9`. -/
def baseAngle : ℝ :=
  2 * Real.pi / 9

/-- The limiting-cycle angle equals `2 * π / 9`. -/
theorem baseAngle_def :
    baseAngle = 2 * Real.pi / 9 := by
  -- Unfolding `baseAngle` exposes the prescribed angle directly.
  rfl

/-- The fixed angle `a = 2π/9` is positive. -/
theorem AngularGeometry.baseAngle_pos : 0 < baseAngle := by
  rw [baseAngle_def]
  exact div_pos (mul_pos zero_lt_two Real.pi_pos) (by norm_num)

/-- The first rational coordinate `z(ν)` of the limiting two-cycle family. -/
def cycleZ (ν : ℝ) : ℝ :=
  ν * (2 * baseAngle - ν) / (2 * ν - baseAngle)

/-- The rational formula defining `cycleZ`. -/
theorem cycleZ_def (ν : ℝ) :
    cycleZ ν = ν * (2 * baseAngle - ν) / (2 * ν - baseAngle) := by
  -- Unfolding `cycleZ` exposes its defining rational expression.
  rfl

/-- The second rational coordinate `w(ν)` of the limiting two-cycle family. -/
def cycleW (ν : ℝ) : ℝ :=
  ν * (baseAngle + ν) / (2 * ν - baseAngle)

/-- The rational formula defining `cycleW`. -/
theorem cycleW_def (ν : ℝ) :
    cycleW ν = ν * (baseAngle + ν) / (2 * ν - baseAngle) := by
  -- Unfolding `cycleW` exposes its defining rational expression.
  rfl

/-- The rational normalization factor `K(ν)` of the limiting two-cycle family. -/
def cycleK (ν : ℝ) : ℝ :=
  (2 * ν - baseAngle) / (ν * (2 * baseAngle - ν) * (baseAngle + ν))

/-- The rational formula defining `cycleK`. -/
theorem cycleK_def (ν : ℝ) :
    cycleK ν =
      (2 * ν - baseAngle) / (ν * (2 * baseAngle - ν) * (baseAngle + ν)) := by
  -- Unfolding `cycleK` exposes its defining rational expression.
  rfl

end DFP.Polar
