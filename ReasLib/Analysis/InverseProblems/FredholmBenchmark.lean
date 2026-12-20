/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A benchmark solution for Fredholm inversion

The benchmark input on the unit interval has two constant plateaus and a
fourth-power sine profile on the right half of the interval. It vanishes
outside the three open intervals. The module gives the pointwise evaluation
formula and specializes it to the first plateau and to points outside all
three intervals.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 1.
-/

public section

noncomputable section

namespace Fredholm1D

/-- The benchmark true solution for a one-dimensional Fredholm inverse problem is a
function `ℝ → ℝ` with value `0.75` on `(0.1, 0.25)`, value `0.25` on
`(0.3, 0.32)`, value `Real.sin (2 * Real.pi * x) ^ 4` on `(0.5, 1)`, and value
`0` elsewhere. -/
@[expose] def benchmarkSolution : ℝ → ℝ :=
  fun x ↦
    if x ∈ Set.Ioo (0.1 : ℝ) 0.25 then
      0.75
    else if x ∈ Set.Ioo (0.3 : ℝ) 0.32 then
      0.25
    else if x ∈ Set.Ioo (0.5 : ℝ) 1 then
      Real.sin (2 * Real.pi * x) ^ 4
    else
      0

/-- The benchmark solution at a real point is given by its two plateau values,
its oscillatory branch, and its zero value outside the three intervals. -/
theorem benchmarkSolution_apply (x : ℝ) :
    benchmarkSolution x =
      if x ∈ Set.Ioo (0.1 : ℝ) 0.25 then
        0.75
      else if x ∈ Set.Ioo (0.3 : ℝ) 0.32 then
        0.25
      else if x ∈ Set.Ioo (0.5 : ℝ) 1 then
        Real.sin (2 * Real.pi * x) ^ 4
      else
        0 := by
  rfl

/-- On the first plateau interval, the benchmark solution equals
`0.75`. -/
theorem benchmarkSolution_eq_of_mem_firstPlateau {x : ℝ}
    (hx : x ∈ Set.Ioo (0.1 : ℝ) 0.25) :
    benchmarkSolution x = 0.75 := by
  -- The first branch of the piecewise definition applies immediately on `(0.1, 0.25)`.
  simp [benchmarkSolution, hx]

/-- Outside the three active intervals, the benchmark solution
vanishes. -/
theorem benchmarkSolution_eq_zero_of_not_mem_intervals {x : ℝ}
    (hFirst : x ∉ Set.Ioo (0.1 : ℝ) 0.25)
    (hSecond : x ∉ Set.Ioo (0.3 : ℝ) 0.32)
    (hOscillatory : x ∉ Set.Ioo (0.5 : ℝ) 1) :
    benchmarkSolution x = 0 := by
  -- Once all three interval tests fail, only the fallback branch remains.
  simp [benchmarkSolution, hFirst, hSecond, hOscillatory]

end Fredholm1D
