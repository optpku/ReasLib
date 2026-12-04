module

public import Mathlib.Data.Real.Basic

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
