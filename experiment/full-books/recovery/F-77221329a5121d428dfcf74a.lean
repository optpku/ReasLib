import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Text_13_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_77221329a5121d428dfcf74a




-- Declarations for this item will be appended below by the statement pipeline.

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

/-  The generalized conditional-gradient gap objective at `x`, namely the function
`p ↦ ⟪∇ f(x), x - p⟫ + g(x) - g(p)`. -/

def recovered_0
    (f : E → ℝ) (g : E → EReal) (x : E) : E → EReal :=
  fun p ↦
    generalized_conditional_gradient_subproblem f g x x -
      generalized_conditional_gradient_subproblem f g x p

-- Proof sketch: unfold `generalized_conditional_gradient_gap_objective` as the value of the
-- linearized subproblem at `x` minus its value at `p`, then expand both subproblem values and
-- regroup the inner-product terms to obtain
-- `⟪∇ f(x), x - p⟫ + g(x) - g(p)`.
/-  Evaluating the generalized conditional-gradient gap objective at `p` gives the displayed
formula `⟪∇ f(x), x - p⟫ + g(x) - g(p)`. -/

example : @recovered_0 = @_root_.generalized_conditional_gradient_gap_objective := rfl
#print axioms recovered_0

theorem recovered_1
    (f : E → ℝ) (g : E → EReal) (x p : E) :
    generalized_conditional_gradient_gap_objective f g x p =
      ((inner ℝ (∇ f x) (x - p) : ℝ) : EReal) + g x - g p := by
  first
  | exact _root_.generalized_conditional_gradient_gap_objective_apply
  | exact _root_.generalized_conditional_gradient_gap_objective_apply (f := f) (g := g) (x := x) (p := p)
  | solve | apply _root_.generalized_conditional_gradient_gap_objective_apply <;> assumption

#print axioms recovered_1

def recovered_2
    (f : E → ℝ) (g : E → EReal) (x : E) : EReal :=
  sSup (Set.range (generalized_conditional_gradient_gap_objective f g x))

/- Textbook notation for the generalized conditional-gradient norm `S(x)` with ambient smooth term
`f` and nonsmooth term `g`. -/

example : @recovered_2 = @_root_.generalized_conditional_gradient_norm := rfl
#print axioms recovered_2

-- Proof sketch: unfold `generalized_conditional_gradient_norm`; this is exactly the order-theoretic
-- supremum form of the textbook maximization problem defining `S(x)`.
/-  The generalized conditional-gradient norm is exactly the supremum of the gap-objective values
over all search points. -/

theorem recovered_3
    (f : E → ℝ) (g : E → EReal) (x : E) :
    S[f, g](x) = sSup (Set.range (generalized_conditional_gradient_gap_objective f g x)) := by
  first
  | exact _root_.generalized_conditional_gradient_norm_eq_sSup_gap_objective
  | exact _root_.generalized_conditional_gradient_norm_eq_sSup_gap_objective (f := f) (g := g) (x := x)
  | solve | apply _root_.generalized_conditional_gradient_norm_eq_sSup_gap_objective <;> assumption

#print axioms recovered_3

theorem recovered_4
    (f : E → ℝ) (g : E → EReal) (x : E) :
    S[f, g](x) =
      sSup (Set.range (fun p ↦ ((inner ℝ (∇ f x) (x - p) : ℝ) : EReal) + g x - g p)) := by
  first
  | exact _root_.generalized_conditional_gradient_norm_eq_sSup_inner_sub_add_sub
  | exact _root_.generalized_conditional_gradient_norm_eq_sSup_inner_sub_add_sub (f := f) (g := g) (x := x)
  | solve | apply _root_.generalized_conditional_gradient_norm_eq_sSup_inner_sub_add_sub <;> assumption

#print axioms recovered_4

lemma recovered_5
    {f : E → ℝ} {g : E → EReal} {x y z : E}
    (hzy :
      generalized_conditional_gradient_subproblem f g x z ≤
        generalized_conditional_gradient_subproblem f g x y) :
    generalized_conditional_gradient_gap_objective f g x y ≤
      generalized_conditional_gradient_gap_objective f g x z := by
  first
  | exact _root_.generalized_conditional_gradient_gap_objective_le_of_subproblem_le
  | exact _root_.generalized_conditional_gradient_gap_objective_le_of_subproblem_le (f := f) (g := g) (x := x) (y := y) (z := z) (hzy := hzy)
  | solve | apply _root_.generalized_conditional_gradient_gap_objective_le_of_subproblem_le <;> assumption

#print axioms recovered_5

theorem recovered_6
    {f : E → ℝ} {g : E → EReal} {x p : E}
    (hp : p ∈ generalized_conditional_gradient_argmin f g x) :
    IsGreatest (Set.range (generalized_conditional_gradient_gap_objective f g x))
      (generalized_conditional_gradient_gap_objective f g x p) := by
  first
  | exact _root_.generalized_conditional_gradient_gap_objective_isGreatest_of_mem_argmin
  | exact _root_.generalized_conditional_gradient_gap_objective_isGreatest_of_mem_argmin (f := f) (g := g) (x := x) (p := p) (hp := hp)
  | solve | apply _root_.generalized_conditional_gradient_gap_objective_isGreatest_of_mem_argmin <;> assumption

#print axioms recovered_6

theorem recovered_7
    {f : E → ℝ} {g : E → EReal} {x p : E}
    (hp : p ∈ generalized_conditional_gradient_argmin f g x) :
    S[f, g](x) = generalized_conditional_gradient_gap_objective f g x p := by
  first
  | exact _root_.generalized_conditional_gradient_norm_eq_of_mem_argmin
  | exact _root_.generalized_conditional_gradient_norm_eq_of_mem_argmin (f := f) (g := g) (x := x) (p := p) (hp := hp)
  | solve | apply _root_.generalized_conditional_gradient_norm_eq_of_mem_argmin <;> assumption

#print axioms recovered_7
end


end


end Recovery_F_77221329a5121d428dfcf74a
