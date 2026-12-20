/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecialFunctions.Pow
public import Mathlib.Analysis.Real.Sqrt

/-!
# Nonuniqueness for a scalar initial-value problem

The continuous right-hand side of `f′ = 2 * √|f|` allows two distinct global solutions
with initial value `f 0 = 0`. One is the zero function and the other is the signed square
`x ↦ x * |x|`.

## References

* Jiří Lebl, *Basic Analysis I: Introduction to Real Analysis*, Section 6.3.
-/

public section

namespace ODE

/-- The continuous scalar equation `f′ x = 2 * √|f x|` with initial value `f 0 = 0`
has distinct global solutions, given by the signed square `x * |x|` and the zero function. -/
theorem exists_distinct_solutions_sqrt_abs :
    ∃ f g : ℝ → ℝ,
      f ≠ g ∧ f 0 = 0 ∧ g 0 = 0 ∧
        (∀ x, HasDerivAt f (2 * Real.sqrt (|f x|)) x) ∧
        (∀ x, HasDerivAt g (2 * Real.sqrt (|g x|)) x) := by
  refine ⟨fun x => x * |x|, fun _ => 0, ?_, by simp, rfl, ?_, ?_⟩
  · intro h
    have h1 : (1 : ℝ) = 0 := by
      simpa using congrFun h 1
    exact one_ne_zero h1
  · intro x
    have hsqrt : Real.sqrt (|x * (|x|)|) = |x| := by
      rw [abs_mul, abs_abs, Real.sqrt_mul_self (abs_nonneg x)]
    rw [hsqrt]
    exact Real.hasDerivAt_mul_abs x
  · intro x
    simpa using hasDerivAt_const x (0 : ℝ)

end ODE
