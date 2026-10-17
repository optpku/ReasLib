import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d64b11e60b7a13d1c59e9260








-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Definition 10.3 is `source-facing`: it fixes the standing hypotheses for the composite model
`min_x {F(x) = f(x) + g(x)}` used by the proximal gradient method. Domain sampling points to the
Chapter 2 owner `IsProperExtendedRealFunction` for extended-real properness, Chapter 8's
`unconstrained_problem_solutions` for the optimizer set, and Chapter 10's
`composite_model_objective` for the objective itself. Primitive data here are the closedness,
convexity, domain-compatibility, smoothness, and optimizer-value clauses, together with the
genuinely needed non-`⊥` hypothesis on `f`; full properness of `f` is derived from `g_proper`
plus `effective_domain g ⊆ interior (effective_domain f)`, so it should not remain primitive
public data. -/

/-  Definition 10.3: clauses (A)-(C) for the composite model
`min_x {F(x) = f(x) + g(x)}` mean that `g` is proper, closed, and convex; `f` never takes the
value `-∞`, is closed, `effective_domain f` is convex, `effective_domain g ⊆
interior (effective_domain f)`, and `(fun x ↦ (f x).toReal)` is `L_f`-smooth on
`interior (effective_domain f)`; these clauses therefore imply that `f` is proper; and
`XStar = X^*` is the nonempty optimal set with optimal value `FOpt = F_opt`. -/

namespace IsCompositeSmoothMinimizationProblem

variable {f g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}

/-  The compatibility hypothesis `effective_domain g ⊆ interior (effective_domain f)` and
properness of `g` force `effective_domain f` to be nonempty. -/

theorem recovered_1
    (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    (effective_domain f).Nonempty := by
  first
  | exact _root_.IsCompositeSmoothMinimizationProblem.f_effective_domain_nonempty
  | exact _root_.IsCompositeSmoothMinimizationProblem.f_effective_domain_nonempty (h := h)
  | solve | apply _root_.IsCompositeSmoothMinimizationProblem.f_effective_domain_nonempty <;> assumption

#print axioms IsCompositeSmoothMinimizationProblem.recovered_1

theorem recovered_2
    (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    IsProperExtendedRealFunction f := by
  first
  | exact _root_.IsCompositeSmoothMinimizationProblem.f_proper
  | exact _root_.IsCompositeSmoothMinimizationProblem.f_proper (h := h)
  | solve | apply _root_.IsCompositeSmoothMinimizationProblem.f_proper <;> assumption

#print axioms IsCompositeSmoothMinimizationProblem.recovered_2

instance recovered_3
    (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    IsProperExtendedRealFunction f :=
  h.f_proper

/-  The nonsmooth term of a composite smooth minimization problem is proper. -/

example : @IsCompositeSmoothMinimizationProblem.recovered_3 = @_root_.IsCompositeSmoothMinimizationProblem.instIsProperExtendedRealFunctionOfIsCompositeSmoothMinimizationProblem := rfl
#print axioms IsCompositeSmoothMinimizationProblem.recovered_3

instance recovered_4
    (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    IsProperExtendedRealFunction g :=
  h.g_proper

/-  The nonsmooth term of a composite smooth minimization problem yields a `Fact` witness for
lower semicontinuity. -/

example : @IsCompositeSmoothMinimizationProblem.recovered_4 = @_root_.IsCompositeSmoothMinimizationProblem.instIsProperExtendedRealFunctionRight := rfl
#print axioms IsCompositeSmoothMinimizationProblem.recovered_4

instance recovered_5
    (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    Fact (LowerSemicontinuous g) :=
  ⟨h.g_closed⟩

/-  The nonsmooth term of a composite smooth minimization problem yields a `Fact` witness for
convexity. -/

example : @IsCompositeSmoothMinimizationProblem.recovered_5 = @_root_.IsCompositeSmoothMinimizationProblem.instFactLowerSemicontinuousRightOfIsCompositeSmoothMinimizationProblem := rfl
#print axioms IsCompositeSmoothMinimizationProblem.recovered_5

instance recovered_6
    (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    Fact (is_convex_function g) :=
  ⟨h.g_convex⟩


example : @IsCompositeSmoothMinimizationProblem.recovered_6 = @_root_.IsCompositeSmoothMinimizationProblem.instFactIsConvexFunctionRightOfIsCompositeSmoothMinimizationProblem := rfl
#print axioms IsCompositeSmoothMinimizationProblem.recovered_6
end IsCompositeSmoothMinimizationProblem

end



end Recovery_F_d64b11e60b7a13d1c59e9260
