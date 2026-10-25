module

public import ReasLib.Order.Minimizer

universe u v

/- Definition 8.5: the constrained minimization model `min {f(x) : x ∈ C}` is represented by the
set of feasible points that minimize `f` over `C`. -/
#check (constrained_problem_solutions.{u, v} :
  ∀ {E : Type u} {α : Type v} [Preorder α], (E → α) → Set E → Set E)

/- Definition 8.5: a point belongs to the constrained solution set exactly when it is feasible and
minimizes the objective on the feasible set. -/
#check (mem_constrained_problem_solutions_iff.{u, v} :
  ∀ {E : Type u} {α : Type v} [Preorder α] {f : E → α} {C : Set E} {x : E},
    x ∈ constrained_problem_solutions f C ↔ x ∈ C ∧ IsMinOn f C x)

/- Definition 8.5: a point solves the constrained problem exactly when it lies in `C` and its objective value is
less than or equal to that of every feasible point. -/
#check (mem_constrained_problem_solutions_iff_mem_and_forall_le.{u, v} :
  ∀ {E : Type u} {α : Type v} [Preorder α] {f : E → α} {C : Set E} {x : E},
    x ∈ constrained_problem_solutions f C ↔ x ∈ C ∧ ∀ y ∈ C, f x ≤ f y)
