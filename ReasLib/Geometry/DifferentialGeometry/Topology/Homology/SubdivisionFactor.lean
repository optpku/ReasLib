/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Diameter contraction under barycentric subdivision -/

noncomputable section

namespace DifferentialGeometry.Topology

/-- The barycentric subdivision factor in dimension n. -/
def affineSubdivisionFactor (n : ℕ) : ℝ := (n : ℝ) / (n + 1)

/-- The factor is nonnegative in every dimension. -/
theorem affineSubdivisionFactor_nonneg (n : ℕ) : 0 ≤ affineSubdivisionFactor n := by
  unfold affineSubdivisionFactor
  positivity

/-- In each fixed finite dimension the factor is strictly below one. -/
theorem affineSubdivisionFactor_lt_one (n : ℕ) : affineSubdivisionFactor n < 1 := by
  unfold affineSubdivisionFactor
  rw [div_lt_one (by positivity)]
  linarith

end DifferentialGeometry.Topology

end
