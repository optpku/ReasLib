import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Assumption_13_25
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d13ce216c49c156d6dc23990











-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- `prompt_add/` is absent in this workspace, so the statement design is sampled directly from the
nearby Chapter 5, Chapter 8, and Chapter 13 owners.

This item is `source-facing`: it fixes the standing hypotheses for the constrained conditional-
gradient regime with a strongly convex feasible set. The canonical owners already present in the
project are:

- `IsConditionalGradientProblem` for the baseline constrained conditional-gradient data;
- `Set.StrongConvex` for the primitive `σ`-strong convexity of the feasible set `C`, together with
  the separate positivity clause `0 < σ`;
- `is_l_smooth_on` for the `L_f`-smoothness of the finite-valued restriction of `f`;
- `constrained_problem_solutions` for the optimal set `X^*` of Definition 13.15; and
- `generalized_conditional_gradient_optimal_value f (extendedIndicator C)` for the canonical
  constrained optimal value, obtained by specializing the Chapter 13 generalized owner to the
  indicator model.

The clean public API is therefore one Prop-valued assumption class carrying only the primitive
source-facing clauses. The baseline Chapter 13 owner `IsConditionalGradientProblem f C` is
recovered below as `bridge/view` API rather than inherited as primitive data, because two of its
fields are redundant here: `constraint_convex` already follows from `0 < σ` together with
`Set.StrongConvex C σ`, and `f_toReal_differentiableOn_effective_domain` already follows from the
owner smoothness clause
`is_l_smooth_on (fun x ↦ (f x).toReal) (effective_domain f) Lf`. The source-facing wrapper
`Set.StronglyConvexWith C σ` is likewise recovered below as derived bridge API rather than stored
redundantly. The constrained argmin, optimal-value, and gap quantities already live downstream as
the Chapter 13 owners `generalized_conditional_gradient_argmin`,
`generalized_conditional_gradient_optimal_value`, and `S`, specialized to
`g = extendedIndicator C`; they should not be rebuilt here as parallel constrained-only wrappers.
The optimizer set itself is already the Chapter 8 owner `constrained_problem_solutions f C`, so it
should remain on the public surface directly rather than being passed through a second parameter
`XStar` plus an equality field, and optimizer attainment / optimal-value characterization are
recovered below as bridge theorems from the canonical indicator specialization. -/

/-  Assumption 13.25 (1): clauses (A)-(D) for the strongly convex conditional-gradient setting mean
that `f` never takes the value `⊥`, the constrained feasible set `C` is nonempty and compact,
`f` is convex with `C ⊆ dom(f)` and open effective domain, `σ > 0`, `C` is `σ`-strongly convex
in the primitive sense `Set.StrongConvex C σ`, `x ↦ (f x).toReal` is `L_f`-smooth on `dom(f)`
with `L_f > 0`, and the gradient norm on `C` is bounded below by `δ > 0`, for the constrained
problem `min {f x : x ∈ C}`. The baseline owner `IsConditionalGradientProblem f C` is derived
below as bridge API rather than inherited. The canonical optimizer set
`constrained_problem_solutions f C` and optimal value
`generalized_conditional_gradient_optimal_value f (extendedIndicator C)` are derived below rather
than stored as primitive fields. -/

namespace IsStronglyConvexConditionalGradientProblem


theorem recovered_1
    {f : E → EReal} {C : Set E} {σ δ : ℝ} {Lf : NNReal}
    (h : IsStronglyConvexConditionalGradientProblem f C σ δ Lf) :
    Convex ℝ C := by
  first
  | exact _root_.IsStronglyConvexConditionalGradientProblem.constraint_convex
  | exact _root_.IsStronglyConvexConditionalGradientProblem.constraint_convex (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (h := h)
  | solve | apply _root_.IsStronglyConvexConditionalGradientProblem.constraint_convex <;> assumption

#print axioms IsStronglyConvexConditionalGradientProblem.recovered_1

theorem recovered_2
    {f : E → EReal} {C : Set E} {σ δ : ℝ} {Lf : NNReal}
    (h : IsStronglyConvexConditionalGradientProblem f C σ δ Lf) :
    DifferentiableOn ℝ (fun x ↦ (f x).toReal) (effective_domain f) := by
  first
  | exact _root_.IsStronglyConvexConditionalGradientProblem.f_toReal_differentiableOn_effective_domain
  | exact _root_.IsStronglyConvexConditionalGradientProblem.f_toReal_differentiableOn_effective_domain (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (h := h)
  | solve | apply _root_.IsStronglyConvexConditionalGradientProblem.f_toReal_differentiableOn_effective_domain <;> assumption

#print axioms IsStronglyConvexConditionalGradientProblem.recovered_2

theorem recovered_3
    {f : E → EReal} {C : Set E} {σ δ : ℝ} {Lf : NNReal}
    (h : IsStronglyConvexConditionalGradientProblem f C σ δ Lf) :
    IsConditionalGradientProblem f C := by
  first
  | exact _root_.IsStronglyConvexConditionalGradientProblem.toIsConditionalGradientProblem
  | exact _root_.IsStronglyConvexConditionalGradientProblem.toIsConditionalGradientProblem (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (h := h)
  | solve | apply _root_.IsStronglyConvexConditionalGradientProblem.toIsConditionalGradientProblem <;> assumption

#print axioms IsStronglyConvexConditionalGradientProblem.recovered_3

theorem recovered_4
    {f : E → EReal} {C : Set E} {σ δ : ℝ} {Lf : NNReal}
    (h : IsStronglyConvexConditionalGradientProblem f C σ δ Lf) :
    IsGeneralizedConditionalGradientProblem f (extendedIndicator C) Lf := by
  first
  | exact _root_.IsStronglyConvexConditionalGradientProblem.toIsGeneralizedConditionalGradientProblem
  | exact _root_.IsStronglyConvexConditionalGradientProblem.toIsGeneralizedConditionalGradientProblem (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (h := h)
  | solve | apply _root_.IsStronglyConvexConditionalGradientProblem.toIsGeneralizedConditionalGradientProblem <;> assumption

#print axioms IsStronglyConvexConditionalGradientProblem.recovered_4

theorem recovered_5
    {f : E → EReal} {C : Set E} {σ δ : ℝ} {Lf : NNReal}
    (h : IsStronglyConvexConditionalGradientProblem f C σ δ Lf) :
    Set.StronglyConvexWith C σ := by
  first
  | exact _root_.IsStronglyConvexConditionalGradientProblem.stronglyConvexWith
  | exact _root_.IsStronglyConvexConditionalGradientProblem.stronglyConvexWith (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (h := h)
  | solve | apply _root_.IsStronglyConvexConditionalGradientProblem.stronglyConvexWith <;> assumption

#print axioms IsStronglyConvexConditionalGradientProblem.recovered_5

instance recovered_6
    {f : E → EReal} {C : Set E} {σ δ : ℝ} {Lf : NNReal}
    : Subsingleton (IsStronglyConvexConditionalGradientProblem f C σ δ Lf) :=
  inferInstance

/-  The feasible set of Assumption 13.25 meets the effective domain of `f`. -/

example : @IsStronglyConvexConditionalGradientProblem.recovered_6 = @_root_.IsStronglyConvexConditionalGradientProblem.instSubsingleton := rfl
#print axioms IsStronglyConvexConditionalGradientProblem.recovered_6

theorem recovered_7
    {f : E → EReal} {C : Set E} {σ δ : ℝ} {Lf : NNReal}
    (h : IsStronglyConvexConditionalGradientProblem f C σ δ Lf) :
    (C ∩ effective_domain f).Nonempty := by
  first
  | exact _root_.IsStronglyConvexConditionalGradientProblem.constraint_inter_effective_domain_nonempty
  | exact _root_.IsStronglyConvexConditionalGradientProblem.constraint_inter_effective_domain_nonempty (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (h := h)
  | solve | apply _root_.IsStronglyConvexConditionalGradientProblem.constraint_inter_effective_domain_nonempty <;> assumption

#print axioms IsStronglyConvexConditionalGradientProblem.recovered_7

theorem recovered_8
    {f : E → EReal} {C : Set E} {σ δ : ℝ} {Lf : NNReal}
    (h : IsStronglyConvexConditionalGradientProblem f C σ δ Lf) :
    LowerSemicontinuousOn f C := by
  first
  | exact _root_.IsStronglyConvexConditionalGradientProblem.lowerSemicontinuousOn_constraint
  | exact _root_.IsStronglyConvexConditionalGradientProblem.lowerSemicontinuousOn_constraint (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (h := h)
  | solve | apply _root_.IsStronglyConvexConditionalGradientProblem.lowerSemicontinuousOn_constraint <;> assumption

#print axioms IsStronglyConvexConditionalGradientProblem.recovered_8

theorem recovered_9
    {f : E → EReal} {C : Set E} {σ δ : ℝ} {Lf : NNReal}
    (h : IsStronglyConvexConditionalGradientProblem f C σ δ Lf) :
    (constrained_problem_solutions f C).Nonempty := by
  first
  | exact _root_.IsStronglyConvexConditionalGradientProblem.constrained_problem_solutions_nonempty
  | exact _root_.IsStronglyConvexConditionalGradientProblem.constrained_problem_solutions_nonempty (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (h := h)
  | solve | apply _root_.IsStronglyConvexConditionalGradientProblem.constrained_problem_solutions_nonempty <;> assumption

#print axioms IsStronglyConvexConditionalGradientProblem.recovered_9

theorem recovered_10
    {f : E → EReal} {C : Set E} {σ δ : ℝ} {Lf : NNReal} {xStar : E}
    (h : IsStronglyConvexConditionalGradientProblem f C σ δ Lf)
    (hxStar : xStar ∈ constrained_problem_solutions f C) :
    generalized_conditional_gradient_optimal_value f (extendedIndicator C) = f xStar := by
  first
  | exact _root_.IsStronglyConvexConditionalGradientProblem.optimal_value_eq_of_mem_constrained_problem_solutions
  | exact _root_.IsStronglyConvexConditionalGradientProblem.optimal_value_eq_of_mem_constrained_problem_solutions (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (xStar := xStar) (h := h) (hxStar := hxStar)
  | solve | apply _root_.IsStronglyConvexConditionalGradientProblem.optimal_value_eq_of_mem_constrained_problem_solutions <;> assumption

#print axioms IsStronglyConvexConditionalGradientProblem.recovered_10

theorem recovered_11
    {f : E → EReal} {C : Set E} {σ δ : ℝ} {Lf : NNReal}
    (h : IsStronglyConvexConditionalGradientProblem f C σ δ Lf) :
    IsGLB (f '' C) (generalized_conditional_gradient_optimal_value f (extendedIndicator C)) := by
  first
  | exact _root_.IsStronglyConvexConditionalGradientProblem.optimal_value_isGLB
  | exact _root_.IsStronglyConvexConditionalGradientProblem.optimal_value_isGLB (f := f) (C := C) (σ := σ) (δ := δ) (Lf := Lf) (h := h)
  | solve | apply _root_.IsStronglyConvexConditionalGradientProblem.optimal_value_isGLB <;> assumption

#print axioms IsStronglyConvexConditionalGradientProblem.recovered_11
end IsStronglyConvexConditionalGradientProblem

end


end


end Recovery_F_d13ce216c49c156d6dc23990
