/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Order.Filter.Extr

/-!
# Global and feasible minimizers of a function

The sets of points at which a function into a preorder attains its minimum on the whole ambient
type or on a feasible set, together with their characterizations by `IsMinOn` and by pointwise
comparison.
-/

universe u v

variable {E : Type u} {α : Type v} [Preorder α]

/-- The set of global minimizers of `f : E → α`, that is, the points `x` such that `f x ≤ f y` for every `y`. -/
public def unconstrained_problem_solutions (f : E → α) : Set E :=
  {x | IsMinOn f Set.univ x}

/-- A point lies in the set of global minimizers of `f` exactly when it minimizes `f` on the whole type in the sense of `IsMinOn`. -/
public theorem mem_unconstrained_problem_solutions_iff {f : E → α} {x : E} :
    x ∈ unconstrained_problem_solutions f ↔ IsMinOn f Set.univ x := by
  rfl

/-- A point lies in the set of global minimizers of `f` exactly when `f` is at most `f` at every other point. -/
public theorem mem_unconstrained_problem_solutions_iff_forall_le {f : E → α} {x : E} :
    x ∈ unconstrained_problem_solutions f ↔ ∀ y, f x ≤ f y := by
  rw [mem_unconstrained_problem_solutions_iff]
  simpa using (isMinOn_univ_iff (f := f) (a := x))

/-- The set of feasible points that minimize `f` over `C`. -/
@[expose] public def constrained_problem_solutions (f : E → α) (C : Set E) : Set E :=
  {x | x ∈ C ∧ IsMinOn f C x}

/-- A point belongs to `constrained_problem_solutions f C` exactly when it is feasible for `C` and
minimizes `f` on `C`. -/
@[simp] public theorem mem_constrained_problem_solutions_iff {f : E → α} {C : Set E} {x : E} :
    x ∈ constrained_problem_solutions f C ↔ x ∈ C ∧ IsMinOn f C x := by
  -- Unfolding the solution-set definition exposes the feasibility and minimizer conditions.
  rfl

/-- A point solves the constrained problem exactly when it lies in `C` and its objective value is
less than or equal to that of every feasible point. -/
public theorem mem_constrained_problem_solutions_iff_mem_and_forall_le {f : E → α} {C : Set E} {x : E} :
    x ∈ constrained_problem_solutions f C ↔ x ∈ C ∧ ∀ y ∈ C, f x ≤ f y := by
  -- First rewrite solution-set membership, then expand `IsMinOn` to the pointwise order condition.
  rw [mem_constrained_problem_solutions_iff, isMinOn_iff]
