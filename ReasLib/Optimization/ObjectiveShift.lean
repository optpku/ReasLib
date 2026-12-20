/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Shifting an objective by a constant

`Optimization.shiftedObjective` subtracts the objective value at a base
point and adds `2 * L * R`. The resulting function takes that value at
the base point, and the same evaluation formulas apply after restriction
to a feasible set.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*
  (2018), Chapter 7.
-/

public section

universe u

namespace Optimization

variable {E : Type u}

/-- The shifted objective attached to a real-valued function `φ`, a base point `x₀`, and
constants `L` and `R` is the function `x ↦ φ x - φ x₀ + 2 * L * R`. On a feasible set it
is restricted along the subtype inclusion. -/
@[expose] def shiftedObjective (φ : E → ℝ) (x₀ : E) (L R : ℝ) : E → ℝ :=
  fun x ↦ φ x - φ x₀ + 2 * L * R

/-- Expanding `shiftedObjective φ x₀ L R` recovers the ambient function
`x ↦ φ x - φ x₀ + 2 * L * R`. -/
theorem shiftedObjective_def
    (φ : E → ℝ) (x₀ : E) (L R : ℝ) :
    shiftedObjective φ x₀ L R = fun x ↦ φ x - φ x₀ + 2 * L * R := by
  rfl

/-- Evaluating the shifted objective at `x` gives `φ x - φ x₀ + 2 * L * R`. The same formula
applies at feasible points by restriction. -/
@[simp] theorem shiftedObjective_apply
    (φ : E → ℝ) (x₀ x : E) (L R : ℝ) :
    shiftedObjective φ x₀ L R x = φ x - φ x₀ + 2 * L * R := by
  rfl

/-- At the base point `x₀` the shifted objective takes the value `2 * L * R`. This is also its
value at the corresponding subtype point whenever the feasible set contains `x₀`. -/
@[simp] theorem shiftedObjective_basePoint
    (φ : E → ℝ) (x₀ : E) (L R : ℝ) :
    shiftedObjective φ x₀ L R x₀ = 2 * L * R := by
  simp [shiftedObjective_apply]

end Optimization
