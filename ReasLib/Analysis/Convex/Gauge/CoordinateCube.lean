/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.CoordinateExtrema
public import ReasLib.Analysis.Convex.Gauge

/-!
# Gauge of the coordinate cube

The cube cut out by the coordinate bounds `-1 ≤ x j ≤ 1` is the closed unit
ball for the supremum norm on a finite real product. Its gauge, the infimum of
the nonnegative dilation factors needed to contain a vector, is the supremum
of the absolute values of its coordinates.
-/

public section

/-- The gauge of the coordinate cube cut out by `-1 ≤ x j ≤ 1` in a finite real
product is the supremum of the absolute coordinate values. -/
theorem gauge_coordinateCube {ι : Type*} [Fintype ι] :
    gauge {x : ι → ℝ | ∀ j, -1 ≤ x j ∧ x j ≤ 1} =
      fun x => sSup (Set.range fun j => |x j|) := by
  have hcube : {x : ι → ℝ | ∀ j, -1 ≤ x j ∧ x j ≤ 1} =
      Metric.closedBall (0 : ι → ℝ) 1 := by
    ext x
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_le]
  rw [hcube]
  funext x
  rw [gauge_closedBall zero_le_one, div_one, pi_norm_eq_sSup_abs]
