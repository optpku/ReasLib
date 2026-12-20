/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Optimality.FeasibleDirection
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Order.Filter.Extr

/-!
# Feasible steepest descent directions

The slope per unit length of a direction is its inner product with the
gradient divided by its norm. A feasible steepest descent direction is
nonzero, lies in the closure of the feasible directions, and has slope
no greater than any feasible direction. The predicate includes
differentiability at the base point and implies feasibility of that
point.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 11.
-/

@[expose] public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The normalized first-order objective pairing of a direction `d` with the gradient
of `f` at `x` is their inner product divided by `‖d‖`. -/
noncomputable def normalized_gradient_pairing (f : E → ℝ) (x d : E) : ℝ :=
  inner ℝ d (gradient f x) / ‖d‖

/-- The defining formula for the normalized gradient pairing. -/
theorem normalized_gradient_pairing_eq (f : E → ℝ) (x d : E) :
    normalized_gradient_pairing f x d = inner ℝ d (gradient f x) / ‖d‖ :=
  rfl

/-- A feasible steepest descent direction `d` at `x` is nonzero, lies in the closure of
the feasible directions of `X` at `x`, and has a normalized gradient pairing minimal
among those feasible directions. The objective `f` must be differentiable at `x`. -/
def is_feasible_steepest_descent_direction (f : E → ℝ) (x : E) (X : Set E) (d : E) : Prop :=
  d ≠ 0 ∧ DifferentiableAt ℝ f x ∧ d ∈ closure (feasibleDirections x X) ∧
    IsMinOn (normalized_gradient_pairing f x) (feasibleDirections x X) d

/-- A feasible steepest descent direction is characterized by nonvanishing, differentiability
of the objective at the base point, closure membership, and the score inequality against every
feasible direction. -/
theorem is_feasible_steepest_descent_direction_iff
    (f : E → ℝ) (x d : E) (X : Set E) :
    is_feasible_steepest_descent_direction f x X d ↔
      d ≠ 0 ∧ DifferentiableAt ℝ f x ∧ d ∈ closure (feasibleDirections x X) ∧
        ∀ d' ∈ feasibleDirections x X,
          normalized_gradient_pairing f x d ≤ normalized_gradient_pairing f x d' := by
  rw [is_feasible_steepest_descent_direction, isMinOn_iff]

namespace is_feasible_steepest_descent_direction

/-- A feasible steepest descent direction is nonzero. -/
theorem ne_zero {f : E → ℝ} {x d : E} {X : Set E}
    (h : is_feasible_steepest_descent_direction f x X d) :
    d ≠ 0 :=
  ((is_feasible_steepest_descent_direction_iff f x d X).mp h).1

/-- A feasible steepest descent direction is based at a feasible point. -/
theorem mem_base {f : E → ℝ} {x d : E} {X : Set E}
    (h : is_feasible_steepest_descent_direction f x X d) :
    x ∈ X := by
  by_contra hx
  have h_empty : feasibleDirections x X = ∅ := by
    ext d'
    constructor
    · intro hd'
      exact False.elim (hx ((mem_feasibleDirections_iff x d' X).mp hd').mem)
    · intro hd'
      simp at hd'
  have hclosure := ((is_feasible_steepest_descent_direction_iff f x d X).mp h).2.2.1
  simp only [h_empty, closure_empty, Set.mem_empty_iff_false] at hclosure

/-- The normalized gradient pairing of a feasible steepest descent direction is at most the
pairing of any feasible direction. -/
theorem le_normalized_gradient_pairing {f : E → ℝ} {x d d' : E} {X : Set E}
    (h : is_feasible_steepest_descent_direction f x X d)
    (hd' : d' ∈ feasibleDirections x X) :
    normalized_gradient_pairing f x d ≤ normalized_gradient_pairing f x d' :=
  ((is_feasible_steepest_descent_direction_iff f x d X).mp h).2.2.2 d' hd'

end is_feasible_steepest_descent_direction
