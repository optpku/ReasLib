/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Path
import Mathlib.Tactic

/-!
# Standard loops on the unit circle

For an integer `n`, `standardLoop n` is the loop at `1` parametrized by
`t ↦ Circle.exp (2 * Real.pi * n * t)` on the unit interval. The straight-line
path from `0` to `n` lifts this loop through the normalized exponential
`Real.fourierChar`.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 1, Section 5.
-/

public section

noncomputable section

/-- The exponential parametrization underlying the standard loop is continuous on the unit interval. -/
theorem standardLoop_continuousOn (n : ℤ) :
    ContinuousOn
      (fun s : ℝ ↦ Circle.exp (2 * Real.pi * (n : ℝ) * s))
      unitInterval := by
  have hline : Continuous (fun s : ℝ ↦ 2 * Real.pi * (n : ℝ) * s) := by
    fun_prop
  exact (Circle.exp.continuous.comp hline).continuousOn

/-- The exponential parametrization defining the standard loop starts at the circle basepoint `1`. -/
theorem standardLoop_zero (n : ℤ) :
    Circle.exp (2 * Real.pi * (n : ℝ) * 0) = (1 : Circle) := by
  simp

/-- The exponential parametrization defining the standard loop ends at the circle basepoint `1`. -/
theorem standardLoop_one (n : ℤ) :
    Circle.exp (2 * Real.pi * (n : ℝ) * 1) = (1 : Circle) := by
  simpa [mul_assoc] using Circle.exp_two_pi_mul_int n

/-- For an integer winding number, the standard loop on the circle is the path traced by the exponential parametrization. -/
def standardLoop (n : ℤ) : Path (1 : Circle) 1 :=
  Path.ofLine (standardLoop_continuousOn n) (standardLoop_zero n) (standardLoop_one n)

/-- Evaluating the standard loop at a point of the unit interval gives its exponential formula. -/
@[simp] theorem standardLoop_apply (n : ℤ) (s : unitInterval) :
    standardLoop n s = Circle.exp (2 * Real.pi * (n : ℝ) * (s : ℝ)) :=
  by simp [standardLoop, Path.ofLine, Function.comp]

/-! The canonical straight-line lift of the standard loop and its factorization laws. -/

/-- The linear lift of the standard loop with integer winding number `n` is the path
from `0` to `n` given by the straight-line segment. -/
def standardLoopLift (n : ℤ) : Path (0 : ℝ) n :=
  Path.segment (0 : ℝ) n

/-- Evaluating the straight-line lift at `s` gives scalar multiplication by `n`. -/
theorem standardLoopLift_apply (n : ℤ) (s : Set.Icc (0 : ℝ) 1) :
    standardLoopLift n s = (n : ℝ) * (s : ℝ) := by
  rw [standardLoopLift, Path.segment_apply, AffineMap.lineMap_apply_module]
  simp
  ring

/-- The standard loop factors through `Real.fourierChar` using its straight-line lift. -/
theorem standardLoop_factors_through_fourierChar (n : ℤ) (s : Set.Icc (0 : ℝ) 1) :
    standardLoop n s = Real.fourierChar (standardLoopLift n s) := by
  rw [standardLoop_apply, standardLoopLift_apply, Real.fourierChar_apply']
  ring_nf

/-- The standard loop is the exponential of `2 * π` times its straight-line lift. -/
theorem standardLoop_factors_through_circle_exp (n : ℤ) (s : Set.Icc (0 : ℝ) 1) :
    standardLoop n s = Circle.exp (2 * Real.pi * standardLoopLift n s) := by
  rw [standardLoop_factors_through_fourierChar]
  simp [Real.fourierChar_apply']
