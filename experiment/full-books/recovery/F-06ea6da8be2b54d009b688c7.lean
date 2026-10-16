import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Definition_13_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_06ea6da8be2b54d009b688c7





-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Definition 13.4 is `source-facing`: the textbook introduces the chapter notation
`p(x) ∈ arg min_p {⟪p, ∇ f(x)⟫ + g(p)}` for the linearized composite subproblem.

Domain sampling in the surrounding project points to:
- Chapter 10's `composite_model_objective` as the canonical owner for pointwise objective sums;
- Chapter 8's `unconstrained_problem_solutions` as the canonical owner for global argmin sets;
- Chapter 6's `prox` and Chapter 13's later block analogue `partial_conditional_gradient_argmin`
  as the local style for source-facing set-valued minimization owners built from those canonical
  components.

The primitive source-facing data is therefore just the linearized objective. Its argmin set is a
derived source-facing view obtained by applying the Chapter 8 solution-set owner to that
subproblem, since the source does not choose a canonical minimizer. -/

/-  The generalized conditional-gradient linearized subproblem at `x`, namely the objective
`p ↦ ⟪p, ∇ f(x)⟫ + g(p)`. This is the Chapter 10 composite objective specialized to the affine
linearization term `p ↦ ⟪p, ∇ f(x)⟫`. -/

abbrev recovered_0
    (f : E → ℝ) (g : E → EReal) (x : E) : E → EReal :=
  composite_model_objective (fun p ↦ ((inner ℝ p (∇ f x) : ℝ) : EReal)) g

-- Proof sketch: unfold `generalized_conditional_gradient_subproblem`; evaluation at `p` is
-- exactly the displayed linearized objective value.
/-  Evaluating the generalized conditional-gradient subproblem at `p` gives
`⟪p, ∇ f(x)⟫ + g(p)`. -/

example : @recovered_0 = @_root_.generalized_conditional_gradient_subproblem := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (f : E → ℝ) (g : E → EReal) (x p : E) :
    generalized_conditional_gradient_subproblem f g x p =
      ((inner ℝ p (∇ f x) : ℝ) : EReal) + g p := by
  first
  | exact _root_.generalized_conditional_gradient_subproblem_apply
  | exact _root_.generalized_conditional_gradient_subproblem_apply (f := f) (g := g) (x := x) (p := p)
  | solve | apply _root_.generalized_conditional_gradient_subproblem_apply <;> assumption

#print axioms recovered_1

abbrev recovered_2
    (f : E → ℝ) (g : E → EReal) (x : E) : Set E :=
  unconstrained_problem_solutions (generalized_conditional_gradient_subproblem f g x)

-- Proof sketch: Definition 13.4's argmin set is exactly the Chapter 8 unconstrained solution-set
-- owner applied to the linearized subproblem.
/-  The Chapter 13 argmin set is exactly the Chapter 8 unconstrained solution set of the
generalized conditional-gradient linearized subproblem. -/

example : @recovered_2 = @_root_.generalized_conditional_gradient_argmin := rfl
#print axioms recovered_2

theorem recovered_3
    (f : E → ℝ) (g : E → EReal) (x : E) :
    generalized_conditional_gradient_argmin f g x =
      unconstrained_problem_solutions (generalized_conditional_gradient_subproblem f g x) := by
  first
  | exact _root_.generalized_conditional_gradient_argmin_def
  | exact _root_.generalized_conditional_gradient_argmin_def (f := f) (g := g) (x := x)
  | solve | apply _root_.generalized_conditional_gradient_argmin_def <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4
    {f : E → ℝ} {g : E → EReal} {x p : E} :
    p ∈ generalized_conditional_gradient_argmin f g x ↔
      IsMinOn (generalized_conditional_gradient_subproblem f g x) Set.univ p := by
  first
  | exact _root_.mem_generalized_conditional_gradient_argmin_iff
  | exact _root_.mem_generalized_conditional_gradient_argmin_iff (f := f) (g := g) (x := x) (p := p)
  | solve | apply _root_.mem_generalized_conditional_gradient_argmin_iff <;> assumption

#print axioms recovered_4
end


end


end Recovery_F_06ea6da8be2b54d009b688c7
