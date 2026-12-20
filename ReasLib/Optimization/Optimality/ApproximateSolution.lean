/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.Violation

/-!
# Approximate optimality and feasibility

For a real-valued objective on a set `X`, an ε-optimal point belongs to
`X` and has objective gap at most ε relative to a supplied reference
value. Approximate feasibility for a finite system of inequalities
requires, in addition, that the Euclidean norm of the positive part of
the constraint vector be at most ε.

## References

* Amir Beck, *First-Order Methods in Optimization*
  (2017), Chapter 8.
-/

@[expose] public section

universe u

noncomputable section

section

variable {E : Type u} {m : ℕ}

/-- A point of `X` is `ε`-optimal for the objective `f` if its objective gap above the supplied reference
value `fOpt` is at most `ε`. -/
def is_epsilon_optimal_point
    (f : E → ℝ) (X : Set E) (fOpt ε : ℝ) (x : E) : Prop :=
  x ∈ X ∧ f x - fOpt ≤ ε

-- Proof sketch: unfold `is_epsilon_optimal_point`; this is definitionally the conjunction of
-- membership in `X` and the objective-gap bound `f x - fOpt ≤ ε`.
/-- Unfolding `is_epsilon_optimal_point` recovers membership in `X` together with the objective
gap bound `f x - fOpt ≤ ε`. -/
@[simp] theorem is_epsilon_optimal_point_iff
    {f : E → ℝ} {X : Set E} {fOpt ε : ℝ} {x : E} :
    is_epsilon_optimal_point f X fOpt ε x ↔ x ∈ X ∧ f x - fOpt ≤ ε := by
  -- The objective-side predicate is already defined as this conjunction.
  rfl

/-- A point `x ∈ X` is an `ε`-optimal and feasible solution of `min f(x)` subject to
`g(x) ≤ 0` and `x ∈ X` relative to the supplied reference value `fOpt` when its objective gap
is at most `ε` and the Euclidean norm of the positive part of `g x` is at most `ε`. -/
def is_epsilon_optimal_and_feasible_solution
    (f : E → ℝ) (X : Set E) (g : E → Fin m → ℝ) (fOpt ε : ℝ) (x : E) : Prop :=
  is_epsilon_optimal_point f X fOpt ε x ∧
    positive_constraint_violation g x ≤ ε

-- Proof sketch: unfold `is_epsilon_optimal_and_feasible_solution`; this is definitionally the
-- conjunction of `ε`-optimality in objective value and the residual bound
-- `positive_constraint_violation g x ≤ ε`.
/-- Unfolding `is_epsilon_optimal_and_feasible_solution` identifies it with the conjunction of
`is_epsilon_optimal_point f X fOpt ε x` and the bound on the positive-part constraint residual. -/
theorem is_epsilon_optimal_and_feasible_solution_def
    {f : E → ℝ} {X : Set E} {g : E → Fin m → ℝ} {fOpt ε : ℝ} {x : E} :
    is_epsilon_optimal_and_feasible_solution f X g fOpt ε x ↔
      is_epsilon_optimal_point f X fOpt ε x ∧
        positive_constraint_violation g x ≤ ε := by
  -- The main predicate is defined as the conjunction of the objective and feasibility pieces.
  rfl

-- Proof sketch: unfold `is_epsilon_optimal_and_feasible_solution`, then rewrite the first factor
-- with `is_epsilon_optimal_point_iff`.
/-- Unfolding `is_epsilon_optimal_and_feasible_solution` recovers the conditions
`x ∈ X`, `f x - fOpt ≤ ε`, and `‖[(g x)]_+‖₂ ≤ ε`. -/
@[simp] theorem is_epsilon_optimal_and_feasible_solution_iff
    {f : E → ℝ} {X : Set E} {g : E → Fin m → ℝ} {fOpt ε : ℝ} {x : E} :
    is_epsilon_optimal_and_feasible_solution f X g fOpt ε x ↔
      x ∈ X ∧
        f x - fOpt ≤ ε ∧
        positive_constraint_violation g x ≤ ε := by
  -- First unfold the conjunction-valued definition to expose the two governing conditions.
  rw [is_epsilon_optimal_and_feasible_solution_def]
  -- Then rewrite the objective-side predicate into textbook form and reassociate conjunctions.
  rw [is_epsilon_optimal_point_iff]
  rw [and_assoc]

end

end
