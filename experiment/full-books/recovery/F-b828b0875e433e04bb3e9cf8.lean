import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Algorithm_13_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b828b0875e433e04bb3e9cf8




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- `prompt_add/` is absent in this workspace, so the local API guidance comes from the nearby
Chapter 10--13 algorithm and definition files. Algorithm 13.2 is `source-facing` in the
generalized conditional-gradient domain.

Domain sampling against the existing owners identifies:
- `effective_domain` for the initialization clause `x⁰ ∈ dom(g)`;
- `generalized_conditional_gradient_subproblem` from Definition 13.4 as the primitive linearized
  objective `p ↦ ⟪p, ∇ f(xᵏ)⟫ + g(p)`;
- `generalized_conditional_gradient_argmin` from Definition 13.4 as the canonical owner of the
  admissible search points;
- `∇` and the ambient inner product for the linearization term inside that subproblem.

Since the linear minimization oracle and the line-search parameter are both chosen at each
iteration, the faithful public API is therefore the trajectory predicate on explicit sequences
`xᵏ`, `pᵏ`, and `tₖ`, stated directly in terms of the existing Definition 13.4 argmin owner
rather than via a parallel local copy. -/

/-  Algorithm 13.2: a triple of sequences `(xᵏ, pᵏ, tₖ)` follows the generalized conditional
gradient method for the composite objective `f + g` when `x⁰ ∈ dom(g)`, each
`pᵏ ∈ argmin_p {⟪p, ∇ f(xᵏ)⟫ + g(p)}`, each `tₖ ∈ [0, 1]`, and
`xᵏ⁺¹ = xᵏ + tₖ (pᵏ - xᵏ)`. The primitive trajectory data are the initial-domain condition, the
chosen argmin point at each step, and the affine update equality; the paired step statement is
derived API. -/


theorem recovered_1
    {f : E → ℝ} {g : E → EReal} {x p : ℕ → E}
    {t : ℕ → Set.Icc (0 : ℝ) 1}
    (h : is_generalized_conditional_gradient_trajectory f g x p t) :
    x 0 ∈ effective_domain g := by
  first
  | exact _root_.is_generalized_conditional_gradient_trajectory_zero
  | exact _root_.is_generalized_conditional_gradient_trajectory_zero (f := f) (g := g) (x := x) (p := p) (t := t) (h := h)
  | solve | apply _root_.is_generalized_conditional_gradient_trajectory_zero <;> assumption

#print axioms recovered_1

theorem recovered_2
    {f : E → ℝ} {g : E → EReal} {x p : ℕ → E}
    {t : ℕ → Set.Icc (0 : ℝ) 1}
    (h : is_generalized_conditional_gradient_trajectory f g x p t) (k : ℕ) :
    p k ∈ generalized_conditional_gradient_argmin f g (x k) := by
  first
  | exact _root_.is_generalized_conditional_gradient_trajectory_argmin
  | exact _root_.is_generalized_conditional_gradient_trajectory_argmin (f := f) (g := g) (x := x) (p := p) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_generalized_conditional_gradient_trajectory_argmin <;> assumption

#print axioms recovered_2

theorem recovered_3
    {f : E → ℝ} {g : E → EReal} {x p : ℕ → E}
    {t : ℕ → Set.Icc (0 : ℝ) 1}
    (h : is_generalized_conditional_gradient_trajectory f g x p t) (k : ℕ) :
    p k ∈ generalized_conditional_gradient_argmin f g (x k) ∧
      x (k + 1) = x k + (t k : ℝ) • (p k - x k) := by
  first
  | exact _root_.is_generalized_conditional_gradient_trajectory_step
  | exact _root_.is_generalized_conditional_gradient_trajectory_step (f := f) (g := g) (x := x) (p := p) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_generalized_conditional_gradient_trajectory_step <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_b828b0875e433e04bb3e9cf8
