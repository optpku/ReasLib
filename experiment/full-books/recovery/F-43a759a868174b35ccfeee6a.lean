import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_17
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_43a759a868174b35ccfeee6a



-- Declarations for this item will be appended below by the statement pipeline.

universe u v

section

variable {E : Type u} {m : ℕ}

/- Definition 8.17 is `source-facing`: it fixes the primal inequality-constrained optimization
problem with ambient set constraint `x ∈ X` and coordinatewise inequality constraint `g(x) ≤ 0`.
The canonical owner abstraction for optimality itself is mathlib's `IsMinOn`; the genuinely new
data here is the feasible set obtained by combining `X` with the coordinatewise inequalities. -/

/-  Definition 8.17: the feasible set of the problem `min f(x)` subject to `g(x) ≤ 0` and
`x ∈ X` consists of the points of `X` satisfying every coordinatewise inequality constraint
`g x i ≤ 0`. -/

def recovered_0
    (X : Set E) (g : E → Fin m → ℝ) : Set E :=
  {x | x ∈ X ∧ ∀ i : Fin m, g x i ≤ 0}

-- Proof sketch: unfold `inequality_constrained_primal_feasible_set`; membership is exactly the
-- conjunction of `x ∈ X` and the coordinatewise inequalities `g x i ≤ 0`.
/-  Helper for Definition 8.17: membership in
`inequality_constrained_primal_feasible_set X g` means belonging to `X` and satisfying all
inequalities `g x i ≤ 0`. -/

example : @recovered_0 = @_root_.inequality_constrained_primal_feasible_set := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    {X : Set E} {g : E → Fin m → ℝ} {x : E} :
    x ∈ inequality_constrained_primal_feasible_set X g ↔
      x ∈ X ∧ ∀ i : Fin m, g x i ≤ 0 := by
  first
  | exact _root_.mem_inequality_constrained_primal_feasible_set
  | solve | apply _root_.mem_inequality_constrained_primal_feasible_set <;> assumption

#print axioms recovered_1
section

variable {α : Type v} [Preorder α]

-- Proof sketch: `IsMinOn` only records the comparison inequalities on feasible points, so the
-- minimizer's own feasibility must be bundled separately to match the textbook constrained
-- problem statement.
/-  Helper for Definition 8.17: a feasible point `x` minimizes `f` on
`inequality_constrained_primal_feasible_set X g` exactly when `x` satisfies the inequality
constraints and beats every other feasible comparison point. -/

theorem recovered_2
    {f : E → α} {X : Set E} {g : E → Fin m → ℝ} {x : E} :
    x ∈ inequality_constrained_primal_feasible_set X g ∧
      IsMinOn f (inequality_constrained_primal_feasible_set X g) x ↔
      x ∈ X ∧
        (∀ i : Fin m, g x i ≤ 0) ∧
        ∀ y, y ∈ X → (∀ i : Fin m, g y i ≤ 0) → f x ≤ f y := by
  first
  | exact _root_.isMinOn_inequality_constrained_primal_feasible_set_iff
  | solve | apply _root_.isMinOn_inequality_constrained_primal_feasible_set_iff <;> assumption

#print axioms recovered_2
end

end



end Recovery_F_43a759a868174b35ccfeee6a
