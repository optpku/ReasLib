/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# An exponential product that fails convexity

For the function `(x₁, x₂) ↦ x₁ exp (-(x₁ + x₂))` on the Euclidean plane, the value at
the midpoint of `(1, 0)` and `(0, 0)` exceeds the mean of the endpoint values.
This violates the midpoint inequality for convex functions.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 1.
-/

namespace ReasLib.Analysis.Convex

/-- The exponential product `(x₁, x₂) ↦ x₁ * exp (-(x₁ + x₂))` on the Euclidean plane. -/
@[expose] public noncomputable def coordMulExpNegSum (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 * Real.exp (-(x 0 + x 1))

/-- At the midpoint of `(1, 0)` and `(0, 0)`, the exponential product exceeds the average
of its endpoint values. -/
private lemma coordMulExpNegSum_midpoint_violation :
    coordMulExpNegSum (((1 / 2 : ℝ) • !₂[(1 : ℝ), 0]) + ((1 / 2 : ℝ) • !₂[(0 : ℝ), 0])) >
      (1 / 2 : ℝ) * coordMulExpNegSum !₂[(1 : ℝ), 0] +
        (1 / 2 : ℝ) * coordMulExpNegSum !₂[(0 : ℝ), 0] := by
  -- The midpoint of `(1, 0)` and `(0, 0)` is `(1 / 2, 0)`.
  have hmid :
      (((1 / 2 : ℝ) • !₂[(1 : ℝ), 0]) + ((1 / 2 : ℝ) • !₂[(0 : ℝ), 0])) =
        !₂[(1 / 2 : ℝ), 0] := by
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [PiLp.toLp_apply, smul_eq_mul, Fin.sum_univ_succ]
  -- The exponential factor is larger at `-1 / 2` than at `-1`, so the midpoint value is larger
  -- than the midpoint of the endpoint values.
  have hexp : Real.exp (-1 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    exact Real.exp_lt_exp.mpr (by norm_num)
  have hmul :
      (1 / 2 : ℝ) * Real.exp (-1 : ℝ) < (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) := by
    exact mul_lt_mul_of_pos_left hexp (by norm_num)
  calc
    coordMulExpNegSum (((1 / 2 : ℝ) • !₂[(1 : ℝ), 0]) + ((1 / 2 : ℝ) • !₂[(0 : ℝ), 0]))
        = (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) := by
            rw [hmid]
            norm_num [coordMulExpNegSum, PiLp.toLp_apply]
    _ > (1 / 2 : ℝ) * Real.exp (-1 : ℝ) := by exact hmul
    _ = (1 / 2 : ℝ) * coordMulExpNegSum !₂[(1 : ℝ), 0] +
          (1 / 2 : ℝ) * coordMulExpNegSum !₂[(0 : ℝ), 0] := by
            norm_num [coordMulExpNegSum, PiLp.toLp_apply]

/-- The exponential product `(x₁, x₂) ↦ x₁ * exp (-(x₁ + x₂))` is not convex on the whole plane. -/
public theorem not_convexOn_coordMulExpNegSum :
    ¬ ConvexOn ℝ Set.univ coordMulExpNegSum := by
  intro hconv
  let x : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  let y : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 0]
  -- Convexity would force Jensen's midpoint inequality at the chosen endpoints.
  have hJensen := hconv.2
  have hmidpoint :
      coordMulExpNegSum (((1 / 2 : ℝ) • x) + ((1 / 2 : ℝ) • y)) ≤
        (1 / 2 : ℝ) * coordMulExpNegSum x + (1 / 2 : ℝ) * coordMulExpNegSum y := by
    simpa [x, y, smul_eq_mul] using
      hJensen (x := x) (by simp) (y := y) (by simp)
        (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  -- The explicit midpoint computation contradicts that inequality.
  have hstrict :
      coordMulExpNegSum (((1 / 2 : ℝ) • x) + ((1 / 2 : ℝ) • y)) >
        (1 / 2 : ℝ) * coordMulExpNegSum x + (1 / 2 : ℝ) * coordMulExpNegSum y := by
    simpa [x, y] using coordMulExpNegSum_midpoint_violation
  exact (not_lt_of_ge hmidpoint) hstrict

end ReasLib.Analysis.Convex
