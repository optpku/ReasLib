import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Remark_10_20
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_fb66a38f3045797084ac6fd3




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Remark 10.20 is `bridge/view` in the Chapter 10 proximal-gradient API.

Domain sampling in the proximal-gradient layer identifies:
- `is_proximal_gradient_trajectory` from Algorithm 10.1 as the source-facing owner for the
  iterate sequence `x^k`;
- `mem_proximal_gradient_step_iff_isMinOn_curvature_model` from Algorithm 10.66 as the canonical
  curvature-model bridge for one proximal-gradient step in the complete inner-product setting;
- `composite_model_objective` from Definition 10.2 as the chapter owner for the composite value
  `F = f + g`;
- the stronger `ProperSpace`/single-valued bridge
  `prox_grad_sufficient_decrease_of_upper_model` as the packaged descendant of the same
  upper-model mechanism once `g` is upgraded to the prox-gradient operator setting.

Primitive data here are therefore just:
- a proximal-gradient trajectory `x`;
- Chapter 3 differentiability of `f` at the current iterate `x^k`, ensuring that the displayed
  gradient is the genuine textbook gradient;
- the explicit upper-model inequality at the realized successor iterate `x^(k+1)`.

The curvature-model comparison and the resulting monotonicity consequence are derived API from
that source-facing data, so this file keeps the weaker trajectory-level monotonicity formulation
as the main entry rather than strengthening it to the single-valued B2 owner. In particular, the
owner `is_proximal_gradient_trajectory` already lives over `[CompleteSpace E]`, so
finite-dimensionality would be non-primitive ambient data here and is intentionally not part of
the public API. -/

section

variable {f g : E → EReal} {x : ℕ → E} {L : ℕ → PosReal}

local notation "F" => composite_model_objective f g

-- Proof sketch: use `is_proximal_gradient_trajectory_step` together with the canonical
-- curvature-model bridge from Algorithm 10.66 to view `x (k + 1)` as a minimizer of the one-step
-- quadratic model at `x k`. Testing that minimizing property against `x k` bounds the curvature
-- model at `x (k + 1)` by `F (x k)`.
/-  Along a proximal-gradient trajectory, the one-step curvature model at `x^k` evaluated at the
realized successor iterate `x^(k+1)` is bounded above by the current composite objective
`F(x^k)`. -/

lemma recovered_0
    (htraj : is_proximal_gradient_trajectory f g x L) (k : ℕ)
    (hfxk : is_differentiable_at f (x k)) :
    proximal_gradient_curvature_model f g (x k) (L k) (x (k + 1)) ≤ F (x k) := by
  first
  | exact _root_.proximal_gradient_curvature_model_next_le_current
  | exact _root_.proximal_gradient_curvature_model_next_le_current (htraj := htraj) (k := k) (hfxk := hfxk)
  | solve | apply _root_.proximal_gradient_curvature_model_next_le_current <;> assumption

#print axioms recovered_0

theorem recovered_1
    (htraj : is_proximal_gradient_trajectory f g x L) (k : ℕ)
    (hfxk : is_differentiable_at f (x k))
    (hmodel :
      f (x (k + 1)) ≤
        (((f (x k)).toReal +
            inner ℝ (∇ (fun y ↦ (f y).toReal) (x k)) (x (k + 1) - x k) +
            ((L k : ℝ) / 2) * ‖x (k + 1) - x k‖ ^ (2 : ℕ) : ℝ) : EReal)) :
    F (x (k + 1)) ≤ F (x k) := by
  first
  | exact _root_.composite_model_objective_monotone_of_upper_model
  | exact _root_.composite_model_objective_monotone_of_upper_model (htraj := htraj) (k := k) (hfxk := hfxk) (hmodel := hmodel)
  | solve | apply _root_.composite_model_objective_monotone_of_upper_model <;> assumption

#print axioms recovered_1
end

section

variable {E : Type u} [NormedAddCommGroup E]
variable {f g : E → EReal} {x : ℕ → E} {L : ℕ → PosReal}

local notation "F" => composite_model_objective f g

-- Proof sketch: the correction term in the descent inequality is nonnegative because `L k > 0`
-- by definition of `PosReal` and squared norms are nonnegative. Dropping this term gives the
-- monotonicity of the composite objective values.
/-  Helper for Remark 10.20: the quadratic correction term appearing in the descent estimate is
always nonnegative. -/

lemma recovered_2 (k : ℕ) :
    0 ≤ ((((L k : ℝ) / 2) * ‖x (k + 1) - x k‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  first
  | exact _root_.proximal_gradient_quadratic_term_nonneg
  | exact _root_.proximal_gradient_quadratic_term_nonneg (k := k)
  | solve | apply _root_.proximal_gradient_quadratic_term_nonneg <;> assumption

#print axioms recovered_2

theorem recovered_3
    {k : ℕ}
    (hdescent :
      F (x (k + 1)) +
          ((((L k : ℝ) / 2) * ‖x (k + 1) - x k‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
        F (x k)) :
    F (x (k + 1)) ≤ F (x k) := by
  first
  | exact _root_.composite_model_objective_monotone_of_descent_ineq
  | exact _root_.composite_model_objective_monotone_of_descent_ineq (k := k) (hdescent := hdescent)
  | solve | apply _root_.composite_model_objective_monotone_of_descent_ineq <;> assumption

#print axioms recovered_3
end

end


end


end Recovery_F_fb66a38f3045797084ac6fd3
