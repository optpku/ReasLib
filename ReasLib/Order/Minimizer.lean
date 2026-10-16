module

public import Mathlib.Order.Filter.Extr

/-!
# Global minimizers of a function

The set of points at which a function into a preorder attains its minimum on the whole ambient
type, together with its characterizations by `IsMinOn` and by pointwise comparison.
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
