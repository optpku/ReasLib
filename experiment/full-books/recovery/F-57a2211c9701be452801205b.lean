import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Assumption_13_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_57a2211c9701be452801205b









-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u}

/-  The optimal value of the generalized conditional-gradient model is the infimum of the attained
composite objective values. -/

noncomputable def recovered_0 (f g : E → EReal) : EReal :=
  sInf (Set.range (composite_model_objective f g))

-- Proof sketch: unfold `generalized_conditional_gradient_optimal_value`; the statement is the
-- defining `sInf` formula for the composite objective values.
/-  Expanding the generalized conditional-gradient optimal value gives the `sInf` of the range of
the composite objective. -/

example : @recovered_0 = @_root_.generalized_conditional_gradient_optimal_value := rfl
#print axioms recovered_0

theorem recovered_1
    (f g : E → EReal) :
    generalized_conditional_gradient_optimal_value f g =
      sInf (Set.range (composite_model_objective f g)) := by
  first
  | exact _root_.generalized_conditional_gradient_optimal_value_eq_sInf
  | exact _root_.generalized_conditional_gradient_optimal_value_eq_sInf (f := f) (g := g)
  | solve | apply _root_.generalized_conditional_gradient_optimal_value_eq_sInf <;> assumption

#print axioms recovered_1
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Assumption 13.1 is `source-facing`: it fixes the standing hypotheses for the generalized
conditional-gradient model `min_x (f x + g x)`. Domain sampling identifies the relevant
`core/canonical` owners already present in the project:
- `composite_model_objective` and `unconstrained_problem_solutions` for the optimization object;
- `IsProperExtendedRealFunction`, `LowerSemicontinuous`, and `is_convex_function` for the
  extended-real regularity data;
- `effective_domain` and `is_l_smooth_on` for the domain-compatibility and smoothness clauses.

Primitive data are exactly the regularity and domain-compatibility clauses `(A)` and `(B)`.
Text 13.1 proves optimizer existence from those clauses, so optimal-set nonemptiness is derived
API and should not be stored as an extra primitive field in a second wrapper owner. -/

/-  Assumption 13.1: clauses `(A)` and `(B)` for the generalized conditional-gradient method mean
that `g : E → (-∞, ∞]` is proper, closed, and convex with compact effective domain, while
`f : E → (-∞, ∞]` never takes the value `-∞`, has open convex effective domain containing
`effective_domain g`, and `(fun x ↦ (f x).toReal)` is `L_f`-smooth on `effective_domain f` with
`L_f > 0`. Text 13.1 later derives the nonemptiness of the optimal set `X^*` from these
primitive assumptions. -/


theorem IsGeneralizedConditionalGradientProblem.recovered_3
    {f g : E → EReal} {Lf : NNReal}
    (h : IsGeneralizedConditionalGradientProblem f g Lf) :
    (effective_domain f).Nonempty := by
  first
  | exact _root_.IsGeneralizedConditionalGradientProblem.f_effective_domain_nonempty
  | exact _root_.IsGeneralizedConditionalGradientProblem.f_effective_domain_nonempty (f := f) (g := g) (Lf := Lf) (h := h)
  | solve | apply _root_.IsGeneralizedConditionalGradientProblem.f_effective_domain_nonempty <;> assumption

#print axioms IsGeneralizedConditionalGradientProblem.recovered_3

theorem IsGeneralizedConditionalGradientProblem.recovered_4
    {f g : E → EReal} {Lf : NNReal}
    (h : IsGeneralizedConditionalGradientProblem f g Lf) :
    IsProperExtendedRealFunction f := by
  first
  | exact _root_.IsGeneralizedConditionalGradientProblem.f_proper
  | exact _root_.IsGeneralizedConditionalGradientProblem.f_proper (f := f) (g := g) (Lf := Lf) (h := h)
  | solve | apply _root_.IsGeneralizedConditionalGradientProblem.f_proper <;> assumption

#print axioms IsGeneralizedConditionalGradientProblem.recovered_4

instance {f g : E → EReal} {Lf : NNReal}
    (h : IsGeneralizedConditionalGradientProblem f g Lf) :
    IsProperExtendedRealFunction f :=
  h.f_proper

-- Proof sketch: `effective_domain f` is open, so each `x ∈ effective_domain f` lies in its
-- interior; then apply the Chapter 10 interior-domain differentiability bridge to the smoothness
-- field of `h`.
/-  Under Assumption 13.1, every point of `effective_domain f` is a Chapter 3 differentiability
point of `f`. -/

theorem IsGeneralizedConditionalGradientProblem.recovered_6
    {f g : E → EReal} {Lf : NNReal}
    (h : IsGeneralizedConditionalGradientProblem f g Lf) (x : effective_domain f) :
    is_differentiable_at f x := by
  first
  | exact _root_.IsGeneralizedConditionalGradientProblem.is_differentiable_at
  | exact _root_.IsGeneralizedConditionalGradientProblem.is_differentiable_at (f := f) (g := g) (Lf := Lf) (h := h) (x := x)
  | solve | apply _root_.IsGeneralizedConditionalGradientProblem.is_differentiable_at <;> assumption

#print axioms IsGeneralizedConditionalGradientProblem.recovered_6
end



end Recovery_F_57a2211c9701be452801205b
