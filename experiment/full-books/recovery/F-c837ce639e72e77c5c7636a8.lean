import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Definition_14_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c837ce639e72e77c5c7636a8



-- Declarations for this item will be appended below by the statement pipeline.

section

/- Definition 14.4 is `source-facing`: the textbook introduces a specific two-variable convex
objective by an explicit formula. Domain sampling in the local convex-analysis API points to the
following owner split.
- `core/canonical`: `ConvexOn` for the convexity statement;
- `core/canonical`: `convexOn_univ_norm` and `ConvexOn.comp_linearMap` for absolute values of
  linear forms;
- `core/canonical`: `ConvexOn.add` for the sum; and
- `bridge/view`: the Chapter 9 coercion `Function.toEReal` for downstream extended-real uses of the
  same objective.

The primitive data are only the displayed real-valued objective itself. Its evaluation formula,
convexity, and any later `EReal` view are derived API, so this file should reuse those owner
declarations directly instead of introducing local wrapper versions. -/

/-  Definition 14.4: Example 14.5 (failure of alternating minimization II) defines the convex
objective `F : ℝ × ℝ → ℝ` by `F(x₁, x₂) = |3x₁ + 4x₂| + |x₁ - 2x₂|`. -/

def recovered_0 : ℝ × ℝ → ℝ :=
  fun (x₁, x₂) ↦ |3 * x₁ + 4 * x₂| + |x₁ - 2 * x₂|

-- Proof sketch: unfold `alternating_minimization_failure_ii_objective`; evaluating it on the pair
-- `(x₁, x₂)` gives exactly the displayed formula from the source.
/-  Evaluating `alternating_minimization_failure_ii_objective` at `(x₁, x₂)` reproduces the
displayed formula `|3x₁ + 4x₂| + |x₁ - 2x₂|`. -/

example : @recovered_0 = @_root_.alternating_minimization_failure_ii_objective := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (x₁ x₂ : ℝ) :
    alternating_minimization_failure_ii_objective (x₁, x₂) =
      |3 * x₁ + 4 * x₂| + |x₁ - 2 * x₂| := by
  first
  | exact _root_.alternating_minimization_failure_ii_objective_apply
  | exact _root_.alternating_minimization_failure_ii_objective_apply (x₁ := x₁) (x₂ := x₂)
  | solve | apply _root_.alternating_minimization_failure_ii_objective_apply <;> assumption

#print axioms recovered_1

theorem recovered_2 :
    ConvexOn ℝ Set.univ alternating_minimization_failure_ii_objective := by
  first
  | exact _root_.alternating_minimization_failure_ii_objective_convex
  | solve | apply _root_.alternating_minimization_failure_ii_objective_convex <;> assumption

#print axioms recovered_2
end



end Recovery_F_c837ce639e72e77c5c7636a8
