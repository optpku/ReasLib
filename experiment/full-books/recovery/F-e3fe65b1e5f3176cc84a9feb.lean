import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_23
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e3fe65b1e5f3176cc84a9feb



-- Declarations for this item will be appended below by the statement pipeline.

universe u

noncomputable section

open WithLp (toLp)

section

variable {E : Type u} {m : ℕ}

/- Definition 8.23 is `source-facing`: the textbook introduces an approximate constrained-solution
notion with two components, objective-value suboptimality and Euclidean norm of the positive-part
constraint residual. Domain sampling against the surrounding optimization API shows that the
canonical owners are:
1. the point predicate `x ∈ X ∧ f x - fOpt ≤ ε` for the objective-value part;
2. the Euclidean bridge `toLp 2 ((g x)⁺)` for the inequality-residual vector.
The public API therefore keeps the source-facing point predicate directly, with a small reusable
helper for the objective-gap portion and the canonical Euclidean norm on the positive-part
residual. -/

/-  A point of `X` is `ε`-optimal for the objective `f` if its objective gap above `fOpt` is at
most `ε`. -/

def recovered_0
    (f : E → ℝ) (X : Set E) (fOpt ε : ℝ) (x : E) : Prop :=
  x ∈ X ∧ f x - fOpt ≤ ε

-- Proof sketch: unfold `is_epsilon_optimal_point`; this is definitionally the conjunction of
-- membership in `X` and the objective-gap bound `f x - fOpt ≤ ε`.
/-  Unfolding `is_epsilon_optimal_point` recovers membership in `X` together with the objective
gap bound `f x - fOpt ≤ ε`. -/

example : @recovered_0 = @_root_.is_epsilon_optimal_point := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    {f : E → ℝ} {X : Set E} {fOpt ε : ℝ} {x : E} :
    is_epsilon_optimal_point f X fOpt ε x ↔ x ∈ X ∧ f x - fOpt ≤ ε := by
  first
  | exact _root_.is_epsilon_optimal_point_iff
  | solve | apply _root_.is_epsilon_optimal_point_iff <;> assumption

#print axioms recovered_1

def recovered_2
    (g : E → Fin m → ℝ) (x : E) : ℝ :=
  ‖(toLp 2 ((g x)⁺) : EuclideanSpace ℝ (Fin m))‖

-- Proof sketch: unfold `positive_constraint_violation`; it is definitionally the Euclidean norm
-- of the positive-part vector `[(g x)]_+`.
/-  Evaluating `positive_constraint_violation g x` gives the Euclidean norm of the positive part
of the constraint vector `g x`. -/

example : @recovered_2 = @_root_.positive_constraint_violation := rfl
#print axioms recovered_2

@[simp] theorem recovered_3
    {g : E → Fin m → ℝ} {x : E} :
    positive_constraint_violation g x =
      ‖(toLp 2 ((g x)⁺) : EuclideanSpace ℝ (Fin m))‖ := by
  first
  | exact _root_.positive_constraint_violation_def
  | solve | apply _root_.positive_constraint_violation_def <;> assumption

#print axioms recovered_3

def recovered_4
    (f : E → ℝ) (X : Set E) (g : E → Fin m → ℝ) (fOpt ε : ℝ) (x : E) : Prop :=
  is_epsilon_optimal_point f X fOpt ε x ∧
    positive_constraint_violation g x ≤ ε

-- Proof sketch: unfold `is_epsilon_optimal_and_feasible_solution`; this is definitionally the
-- conjunction of `ε`-optimality in objective value and the residual bound
-- `positive_constraint_violation g x ≤ ε`.
/-  Unfolding `is_epsilon_optimal_and_feasible_solution` identifies it with the conjunction of
`is_epsilon_optimal_point f X fOpt ε x` and the bound on the positive-part constraint residual. -/

example : @recovered_4 = @_root_.is_epsilon_optimal_and_feasible_solution := rfl
#print axioms recovered_4

theorem recovered_5
    {f : E → ℝ} {X : Set E} {g : E → Fin m → ℝ} {fOpt ε : ℝ} {x : E} :
    is_epsilon_optimal_and_feasible_solution f X g fOpt ε x ↔
      is_epsilon_optimal_point f X fOpt ε x ∧
        positive_constraint_violation g x ≤ ε := by
  first
  | exact _root_.is_epsilon_optimal_and_feasible_solution_def
  | solve | apply _root_.is_epsilon_optimal_and_feasible_solution_def <;> assumption

#print axioms recovered_5

@[simp] theorem recovered_6
    {f : E → ℝ} {X : Set E} {g : E → Fin m → ℝ} {fOpt ε : ℝ} {x : E} :
    is_epsilon_optimal_and_feasible_solution f X g fOpt ε x ↔
      x ∈ X ∧
        f x - fOpt ≤ ε ∧
        positive_constraint_violation g x ≤ ε := by
  first
  | exact _root_.is_epsilon_optimal_and_feasible_solution_iff
  | solve | apply _root_.is_epsilon_optimal_and_feasible_solution_iff <;> assumption

#print axioms recovered_6
end


end


end Recovery_F_e3fe65b1e5f3176cc84a9feb
