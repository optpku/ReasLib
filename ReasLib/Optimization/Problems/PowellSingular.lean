/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Powell singular function

The Powell singular objective on four real coordinates is the sum of two
squared linear forms and two fourth powers of linear forms, with weights
five and ten on the second and fourth terms, respectively.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 5.
-/

@[expose] public section

noncomputable section

/-- The standard Powell singular objective
`x ↦ (x 0 + 10 * x 1)^2 + 5 * (x 2 - x 3)^2 + (x 1 - 2 * x 2)^4 + 10 * (x 0 - x 3)^4`
on `ℝ⁴`. -/
def powellSingularFunction (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (x 0 + (10 : ℝ) * x 1) ^ (2 : ℕ) +
    (5 : ℝ) * (x 2 - x 3) ^ (2 : ℕ) +
    (x 1 - (2 : ℝ) * x 2) ^ (4 : ℕ) +
    (10 : ℝ) * (x 0 - x 3) ^ (4 : ℕ)
