import FirstOrderMethodsOptimization_Beck_2017.Chap13.Definition_13_4
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Text_13_2
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Order.Filter.Extr
import ReasLib.Optimization.Algorithms.ConditionalGradient.Basic
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- `prompt_add/` is absent in this workspace, so the domain sample is taken from the project
owners already used by Definition 13.4:

- `composite_model_objective` from Chapter 10 for the linearized objective sum;
- `unconstrained_problem_solutions` from Chapter 8 for the argmin set of that objective;
- `generalized_conditional_gradient_subproblem` from Definition 13.4 as the source-facing owner.

Text 13.2 is therefore a `bridge/view` item: it does not introduce a new optimization owner beyond
that subproblem, but records the canonical gap-function and supremum views derived from it. The
primitive data remains the subproblem `p ↦ ⟪p, ∇ f(x)⟫ + g(p)`, while the gap objective and norm
are derived API. -/

/- The generalized conditional-gradient gap objective at `x`, namely the function
`p ↦ ⟪∇ f(x), x - p⟫ + g(x) - g(p)`. -/
notation "S[" f ", " g "](" x ")" => generalized_conditional_gradient_norm f g x

-- Proof sketch: unfold `generalized_conditional_gradient_norm`; this is exactly the order-theoretic
-- supremum form of the textbook maximization problem defining `S(x)`.
/- The generalized conditional-gradient norm is exactly the supremum of the gap-objective values
over all search points. -/
lemma generalized_conditional_gradient_gap_objective_le_of_subproblem_le
    {f : E → ℝ} {g : E → EReal} {x y z : E}
    (hzy :
      generalized_conditional_gradient_subproblem f g x z ≤
        generalized_conditional_gradient_subproblem f g x y) :
    generalized_conditional_gradient_gap_objective f g x y ≤
      generalized_conditional_gradient_gap_objective f g x z := by
  -- Both gap values subtract from the same base value, so the smaller subproblem value gives the
  -- larger gap value.
  rw [generalized_conditional_gradient_gap_objective]
  rw [generalized_conditional_gradient_gap_objective]
  exact EReal.sub_le_sub le_rfl hzy

-- Proof sketch: expand the gap objective as a constant minus the linearized subproblem.
-- A minimizer of the subproblem therefore becomes a maximizer of the gap objective on `Set.univ`,
-- and hence yields a greatest element of its range.
/- Any minimizer of the generalized conditional-gradient linearized subproblem at `x` realizes a
global maximum of the gap objective. -/
end
