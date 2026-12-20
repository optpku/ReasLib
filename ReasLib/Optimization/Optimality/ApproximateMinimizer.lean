/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Approximate minimizers with additive error

A point approximately minimizes a real-valued function if a single finite
nonnegative error bounds how much its value can exceed the value at any
other point in the domain. The predicate quantifies over the error tolerance.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 10.
-/

@[expose] public section

/-- A point x is an approximate minimizer of the real-valued function f if there exists a
finite nonnegative additive error η such that f x ≤ f y + η for every point y. -/
def Function.IsApproximateMinimizer {α : Type*} (f : α → ℝ) (x : α) : Prop :=
  ∃ η : ℝ, 0 ≤ η ∧ ∀ y : α, f x ≤ f y + η

/-- Approximate minimization is equivalent to the existence of a nonnegative additive error
bounding the objective at the given point against every competitor. -/
theorem Function.isApproximateMinimizer_iff {α : Type*} (f : α → ℝ) (x : α) :
    f.IsApproximateMinimizer x ↔ ∃ η : ℝ, 0 ≤ η ∧ ∀ y : α, f x ≤ f y + η :=
  Iff.rfl
