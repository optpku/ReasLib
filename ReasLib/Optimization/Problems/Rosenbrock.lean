/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.NormNum

/-!
# Rosenbrock test functions

The two-dimensional Rosenbrock objective is `100 (y - x²)² + (1 - x)²`, with
benchmark starting point `(-6/5, 1)`. Its terms are nonnegative and both vanish
at `(1, 1)`, giving a global minimizer. The extended objective sums the same
expression over independent coordinate pairs.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapters 3 and 4.
-/

@[expose] public section

noncomputable section

/-- The ambient carrier `ℝ²` for the standard Rosenbrock benchmark. -/
abbrev rosenbrockPoint := EuclideanSpace ℝ (Fin 2)

/-- The standard Rosenbrock objective
`f(x) = 100 * (x 1 - (x 0)^2)^2 + (1 - x 0)^2` on `ℝ²`. -/
def rosenbrockFunction (x : rosenbrockPoint) : ℝ :=
  (100 : ℝ) * (x 1 - (x 0) ^ (2 : ℕ)) ^ (2 : ℕ) + (1 - x 0) ^ (2 : ℕ)

/-- The standard extended Rosenbrock objective on `n` coordinate pairs is the sum
`∑ i, (100 * (x (i, 1) - (x (i, 0))^2)^2 + (1 - x (i, 0))^2)`. -/
def extendedRosenbrockFunction (n : ℕ) (x : EuclideanSpace ℝ (Fin n × Fin 2)) : ℝ :=
  ∑ i : Fin n,
    ((100 : ℝ) * (x (i, 1) - (x (i, 0)) ^ (2 : ℕ)) ^ (2 : ℕ) +
      (1 - x (i, 0)) ^ (2 : ℕ))

/-- The initial point `x^(0) = (-6 / 5, 1)` for the Rosenbrock test problem. -/
def rosenbrockInitialPoint : rosenbrockPoint :=
  !₂[-((6 : ℝ) / 5), 1]

/-- The reference minimizer `x* = (1, 1)` for the Rosenbrock test problem. -/
def rosenbrockMinimizer : rosenbrockPoint :=
  !₂[(1 : ℝ), 1]

/-- The Rosenbrock objective is nonnegative everywhere. -/
lemma rosenbrockFunction_nonneg (x : rosenbrockPoint) :
    0 ≤ rosenbrockFunction x := by
  -- Each summand in the Rosenbrock objective is nonnegative.
  have hsq₁ : 0 ≤ (x 1 - (x 0) ^ (2 : ℕ)) ^ (2 : ℕ) := sq_nonneg _
  have hsq₂ : 0 ≤ (1 - x 0) ^ (2 : ℕ) := sq_nonneg _
  have hHundred : 0 ≤ (100 : ℝ) := by
    norm_num
  -- Combine the two nonnegative summands after unfolding the objective once.
  simpa [rosenbrockFunction] using add_nonneg (mul_nonneg hHundred hsq₁) hsq₂

/-- The first coordinate of `rosenbrockMinimizer` is `1`. -/
lemma rosenbrockMinimizer_apply_zero :
    rosenbrockMinimizer 0 = 1 := by
  -- The benchmark minimizer is defined explicitly as `(1, 1)`.
  rfl

/-- The second coordinate of `rosenbrockMinimizer` is `1`. -/
lemma rosenbrockMinimizer_apply_one :
    rosenbrockMinimizer 1 = 1 := by
  -- The benchmark minimizer is defined explicitly as `(1, 1)`.
  rfl

/-- The Rosenbrock function attains the value `0` at the reference minimizer `(1, 1)`. -/
theorem rosenbrockFunction_minimizer_eq_zero :
    rosenbrockFunction rosenbrockMinimizer = 0 := by
  -- Rewrite the coordinates of the reference minimizer before normalizing the arithmetic.
  rw [rosenbrockFunction, rosenbrockMinimizer_apply_zero, rosenbrockMinimizer_apply_one]
  norm_num

/-- The reference point `(1, 1)` is a global minimizer of the
Rosenbrock function. -/
theorem rosenbrockFunction_isMinOn :
    IsMinOn rosenbrockFunction Set.univ rosenbrockMinimizer := by
  -- Reduce minimization on the whole space to a pointwise lower bound.
  rw [isMinOn_univ_iff]
  intro x
  -- The minimizing value is zero, so pointwise nonnegativity closes the comparison.
  rw [rosenbrockFunction_minimizer_eq_zero]
  exact rosenbrockFunction_nonneg x
