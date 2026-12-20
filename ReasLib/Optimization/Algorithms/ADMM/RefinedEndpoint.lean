/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Rational test factors for the refined ADMM endpoint

This module defines the lower and upper test factors as exact rational numbers in
the reals and computes their difference. It proves that the lower factor exceeds
`377 / 200` and that the upper factor lies below both two and the period-48 threshold.
-/

@[expose] public section

namespace ADMM.RefinedEndpoint

/-- The exact lower ADMM test factor `L`. -/
noncomputable def lower : ℝ := 75475298801 / 40000000000

/-- The exact upper ADMM test factor `U`. -/
noncomputable def upper : ℝ := 47172066094067 / 25000000000000

/-- The exact width between the lower and upper ADMM test factors. -/
theorem width : upper - lower = (2171721 : ℝ) / 12500000000000 := by
  norm_num [upper, lower]

/-- The lower ADMM test factor strictly exceeds the classical bound `377 / 200`. -/
theorem classical_bound_lt_lower : (377 : ℝ) / 200 < lower := by
  norm_num [lower]

/-- The lower ADMM test factor is strictly positive. -/
theorem lower_pos : 0 < lower := by norm_num [lower]

/-- The lower ADMM test factor is strictly less than the upper test factor. -/
theorem lower_lt_upper : lower < upper := by norm_num [lower, upper]

/-- The upper ADMM test factor is strictly less than two. -/
theorem upper_lt_two : upper < 2 := by norm_num [upper]

/-- The refined upper ADMM test factor is strictly below the period-48 threshold. -/
theorem upper_lt_period48_factor : upper < (542407991247 : ℝ) / 287451196000 := by
  norm_num [upper]

end ADMM.RefinedEndpoint
