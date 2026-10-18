import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Text_13_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_40f10caeb4370414656aff21





-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : E → EReal} {Lf : NNReal}

/-  Minimizing `f + g` globally is equivalent to minimizing it on `effective_domain g` when
`f` never takes the value `-∞`. -/

private theorem recovered_0
    (hf_ne_bot : ∀ y, f y ≠ ⊥) {xStar : E} :
    IsMinOn (composite_model_objective f g) Set.univ xStar ↔
      IsMinOn (composite_model_objective f g) (effective_domain g) xStar := by
  first
  | exact _root_.isMinOn_composite_model_objective_univ_iff_isMinOn_effective_domain
  | exact _root_.isMinOn_composite_model_objective_univ_iff_isMinOn_effective_domain (hf_ne_bot := hf_ne_bot) (xStar := xStar)
  | solve | apply _root_.isMinOn_composite_model_objective_univ_iff_isMinOn_effective_domain <;> assumption

#print axioms recovered_0
namespace IsGeneralizedConditionalGradientProblem

/-  Under Assumption 13.1, the composite objective `F(x) = f(x) + g(x)` is lower semicontinuous on
the compact feasible core `effective_domain g`. -/

theorem recovered_1
    (h : IsGeneralizedConditionalGradientProblem f g Lf) :
    LowerSemicontinuousOn (composite_model_objective f g) (effective_domain g) := by
  first
  | exact _root_.IsGeneralizedConditionalGradientProblem.composite_model_objective_lowerSemicontinuousOn_effective_domain
  | exact _root_.IsGeneralizedConditionalGradientProblem.composite_model_objective_lowerSemicontinuousOn_effective_domain (h := h)
  | solve | apply _root_.IsGeneralizedConditionalGradientProblem.composite_model_objective_lowerSemicontinuousOn_effective_domain <;> assumption

#print axioms IsGeneralizedConditionalGradientProblem.recovered_1
end IsGeneralizedConditionalGradientProblem

-- Proof sketch: use compactness and nonemptiness of `effective_domain g` from properness of `g`,
-- continuity of `f.toReal` on `effective_domain g` from the smoothness hypothesis and domain
-- inclusion, and lower semicontinuity of `g`; then `x ↦ f x + g x` is lower semicontinuous on the
-- nonempty compact set `effective_domain g`, so a generalized Weierstrass theorem yields a global
-- minimizer.
/-  Text 13.1: under Assumption 13.1 (A) and (B), the optimal set `X^*` of the composite
optimization problem `min_x {F(x) ≡ f(x) + g(x)}` is nonempty. -/

theorem recovered_2
    (h : IsGeneralizedConditionalGradientProblem f g Lf) :
    (unconstrained_problem_solutions (composite_model_objective f g)).Nonempty := by
  first
  | exact _root_.generalized_conditional_gradient_optimal_set_nonempty
  | exact _root_.generalized_conditional_gradient_optimal_set_nonempty (h := h)
  | solve | apply _root_.generalized_conditional_gradient_optimal_set_nonempty <;> assumption

#print axioms recovered_2
end



end Recovery_F_40f10caeb4370414656aff21
