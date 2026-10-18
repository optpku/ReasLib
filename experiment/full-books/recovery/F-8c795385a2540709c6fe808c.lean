import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_4_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_8c795385a2540709c6fe808c






-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

section

variable {E : Type u}

/- Definition 10.4.2 is `source-facing`, but its owner abstractions already live upstream:

- `IsConstrainedConvexProblem` from Chapter 8 owns the constrained problem data
  `min {f x : x ∈ C}`;
- `is_l_smooth_on` from Chapter 5 owns the smoothness clause on `f.toReal`;
- `IsCompositeSmoothMinimizationProblem` from Definition 10.3 is the Chapter 10 canonical owner
  after specializing the nonsmooth term to `extendedIndicator C`.

The public surface here should therefore be a bridge between those owners, not a parallel wrapper
class. In this bridge layer the primitive data are only `f`, `C`, and the domain/nonemptiness
side conditions needed to compare the upstream solution-set owners; no normed-space structure is
mathematically active. Because `IsMinOn f C x` does not itself encode feasibility, the faithful
minimizer comparison is at the Chapter 8 solution-set level. -/

/-  If `C` contains a feasible point in the effective domain of `f`, then the ambient minimizers
of the constrained objective are exactly the constrained minimizers of `f` on `C`. -/

theorem recovered_0
    (f : E → EReal) (C : Set E) (hC_dom : (C ∩ effective_domain f).Nonempty) :
    unconstrained_problem_solutions (constrained_problem_objective f C) =
      constrained_problem_solutions f C := by
  first
  | exact _root_.unconstrained_problem_solutions_constrained_problem_objective_eq
  | exact _root_.unconstrained_problem_solutions_constrained_problem_objective_eq (f := f) (C := C) (hC_dom := hC_dom)
  | solve | apply _root_.unconstrained_problem_solutions_constrained_problem_objective_eq <;> assumption

#print axioms recovered_0

theorem recovered_1
    (f : E → EReal) (C : Set E) (hC_dom : (C ∩ effective_domain f).Nonempty)
    (h_ne_bot : ∀ y ∉ C, f y ≠ ⊥) :
    unconstrained_problem_solutions (composite_model_objective f (extendedIndicator C)) =
      constrained_problem_solutions f C := by
  first
  | exact _root_.unconstrained_problem_solutions_composite_indicator_eq
  | exact _root_.unconstrained_problem_solutions_composite_indicator_eq (f := f) (C := C) (hC_dom := hC_dom) (h_ne_bot := h_ne_bot)
  | solve | apply _root_.unconstrained_problem_solutions_composite_indicator_eq <;> assumption

#print axioms recovered_1
end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (f : E → EReal) (C XStar : Set E) (fOpt : ℝ) (Lf : NNReal)

/- Definition 10.4.2 itself is the Chapter 8 constrained convex owner together with the Chapter 5
smoothness clause on `f.toReal`; its Chapter 10 content is the canonical indicator specialization
to `IsCompositeSmoothMinimizationProblem`, not a second root owner. -/

/- Definition 10.4.2: the constrained problem itself is the Chapter 8 owner
`IsConstrainedConvexProblem f C XStar fOpt`. -/
#check IsConstrainedConvexProblem f C XStar fOpt

/- Definition 10.4.2: the smoothness clause is the Chapter 5 condition on `f.toReal` over
`interior (effective_domain f)`. -/
#check is_l_smooth_on (fun x ↦ (f x).toReal) (interior (effective_domain f)) Lf

/-  A Chapter 8 constrained convex problem together with the Chapter 5 smoothness clause on
`f.toReal` canonically induces the Chapter 10 composite smooth minimization owner with
`g = extendedIndicator C`. -/

theorem IsConstrainedConvexProblem.recovered_2
    {f : E → EReal} {C XStar : Set E} {fOpt : ℝ} {Lf : NNReal}
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (h_smooth : is_l_smooth_on (fun x ↦ (f x).toReal) (interior (effective_domain f)) Lf) :
    IsCompositeSmoothMinimizationProblem f (extendedIndicator C) XStar fOpt Lf := by
  first
  | exact _root_.IsConstrainedConvexProblem.toIsCompositeSmoothMinimizationProblem
  | exact _root_.IsConstrainedConvexProblem.toIsCompositeSmoothMinimizationProblem (f := f) (C := C) (XStar := XStar) (fOpt := fOpt) (Lf := Lf) (h_problem := h_problem) (h_smooth := h_smooth)
  | solve | apply _root_.IsConstrainedConvexProblem.toIsCompositeSmoothMinimizationProblem <;> assumption

#print axioms IsConstrainedConvexProblem.recovered_2
end


end


end Recovery_F_8c795385a2540709c6fe808c
