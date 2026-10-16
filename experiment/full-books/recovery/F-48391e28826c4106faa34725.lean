import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Assumption_8_7
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_48391e28826c4106faa34725





-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Assumption 8.7 is `source-facing`: it fixes the standing convex-optimization hypotheses for the
constrained problem `min {f x : x ∈ C}` used later by the projected subgradient method. The
canonical owners already present in the project are `IsProperExtendedRealFunction`,
`LowerSemicontinuous`, `is_convex_function`, `constrained_problem_solutions`, and `IsGLB`, so the
assumption is recorded directly as a Prop-valued class on the objective, feasible set, optimal
set, and optimal value, with no surrogate algorithm-branded wrapper. -/

/-  Assumption 8.7: clauses (A)-(D) hold for the constrained convex problem `min {f x : x ∈ C}`,
namely `f` is
proper, closed, and convex, `C` is a nonempty closed convex subset of `interior (dom(f))`,
`XStar` is the nonempty optimal set of the constrained problem `min {f x : x ∈ C}`, and `fOpt`
is its optimal value. -/


instance recovered_1
    {f : E → EReal} {C XStar : Set E} {fOpt : ℝ}
    [h : IsConstrainedConvexProblem f C XStar fOpt] :
    Fact (XStar.Nonempty ∧ IsGLB (f '' C) (fOpt : EReal)) where
  out := ⟨h.optimal_set_nonempty, h.optimal_value_isGLB⟩


example : @recovered_1 = @_root_.instFactConstrainedConvexOptimalSetNonemptyAndOptimalValueIsGLB := rfl
#print axioms recovered_1
end



end Recovery_F_48391e28826c4106faa34725
