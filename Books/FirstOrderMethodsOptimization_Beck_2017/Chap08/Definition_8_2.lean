module


public import Mathlib.Order.Filter.Extr
public import ReasLib.Order.Minimizer

@[expose] public section

universe u v

/- Definition 8.2: the unconstrained problem `(P)` for an objective `f` is represented by the set of points that globally minimize `f` on the whole ambient space. -/
#check (unconstrained_problem_solutions : ∀ {E : Type u} {α : Type v} [Preorder α], (E → α) → Set E)

/- Definition 8.2: a point belongs to the solution set of the unconstrained problem exactly when it globally minimizes `f`. -/
#check (mem_unconstrained_problem_solutions_iff : ∀ {E : Type u} {α : Type v} [Preorder α] {f : E → α} {x : E}, x ∈ unconstrained_problem_solutions f ↔ IsMinOn f Set.univ x)

/- Definition 8.2: a point solves the unconstrained problem exactly when its objective value is less than or equal to the value at every other point. -/
#check (mem_unconstrained_problem_solutions_iff_forall_le : ∀ {E : Type u} {α : Type v} [Preorder α] {f : E → α} {x : E}, x ∈ unconstrained_problem_solutions f ↔ ∀ y, f x ≤ f y)
