import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_62
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ff42c294cf4bf546f2bae648






-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open Asymptotics

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Example 6.62 splits across the established chapter owners.

- `source-facing`: the Huber owner `H[μ]` from `Definition_6_8`;
- `core/canonical`: the completion-free differential owner `HasFDerivAt` together with the
  smoothness owner `is_l_smooth_on`;
- `bridge/view`: the Moreau-envelope, gradient, and proximal formulas upstream in Chapter 6.

The public gradient API in this file should stay on the source-facing Huber owner. The radial
singleton formula from `Example_6_19` is only internal bridge data used to remove auxiliary
singleton witnesses. Since `HasGradientAt` in mathlib is completion-dependent, the pointwise
formula is exposed through `HasFDerivAt` and the completion-free Riesz embedding
`InnerProductSpace.toDualMap ℝ E`, which carries the same vector formula without adding a public
`[CompleteSpace E]` assumption. -/

/-  Helper for Example 6.62: `radial_ball_clip μ x` is the radial projection of `x` onto the
closed ball of radius `μ`. -/

def recovered_0 (μ : PosReal) (x : E) : E :=
  if ‖x‖ ≤ μ then x else ((μ : ℝ) / ‖x‖) • x

/-  Helper for Example 6.62: the clipping map is the usual radial retraction written with
`max ‖x‖ μ`. -/

example : @recovered_0 = @_root_.radial_ball_clip := rfl
#print axioms recovered_0

lemma recovered_1 (μ : PosReal) (x : E) :
    radial_ball_clip μ x = ((μ : ℝ) / max ‖x‖ μ) • x := by
  first
  | exact _root_.radial_ball_clip_eq_radial_retraction
  | exact _root_.radial_ball_clip_eq_radial_retraction (μ := μ) (x := x)
  | solve | apply _root_.radial_ball_clip_eq_radial_retraction <;> assumption

#print axioms recovered_1

lemma recovered_2 (μ : PosReal) (x : E) :
    radial_ball_clip μ x = x - (1 - (μ : ℝ) / max ‖x‖ μ) • x := by
  first
  | exact _root_.radial_ball_clip_eq_sub_shrinkage
  | exact _root_.radial_ball_clip_eq_sub_shrinkage (μ := μ) (x := x)
  | solve | apply _root_.radial_ball_clip_eq_sub_shrinkage <;> assumption

#print axioms recovered_2

lemma recovered_3 (x y : E) (hx : x ≠ 0) :
    ‖‖y‖ - ‖x‖
        - (InnerProductSpace.toDualMap ℝ E (((1 / ‖x‖ : ℝ) • x))) (y - x)‖ ≤
      (1 / (2 * ‖x‖ : ℝ)) * ‖y - x‖ ^ (2 : ℕ) := by
  first
  | exact _root_.norm_linearization_bound
  | exact _root_.norm_linearization_bound (x := x) (y := y) (hx := hx)
  | solve | apply _root_.norm_linearization_bound <;> assumption

#print axioms recovered_3

lemma recovered_4 (x : E) (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖)
      (InnerProductSpace.toDualMap ℝ E (((1 / ‖x‖ : ℝ) • x))) x := by
  first
  | exact _root_.hasFDerivAt_norm_of_ne_zero
  | exact _root_.hasFDerivAt_norm_of_ne_zero (x := x) (hx := hx)
  | solve | apply _root_.hasFDerivAt_norm_of_ne_zero <;> assumption

#print axioms recovered_4

lemma recovered_5 (μ : PosReal) (x : E) :
    HasFDerivAt (fun y : E ↦ (1 / (2 * μ : ℝ)) * ‖y‖ ^ (2 : ℕ))
      (InnerProductSpace.toDualMap ℝ E (((1 / μ : ℝ) • x))) x := by
  first
  | exact _root_.hasFDerivAt_huber_quadratic_branch
  | exact _root_.hasFDerivAt_huber_quadratic_branch (μ := μ) (x := x)
  | solve | apply _root_.hasFDerivAt_huber_quadratic_branch <;> assumption

#print axioms recovered_5

lemma recovered_6 (μ : PosReal) (x y : E) (hx : ‖x‖ = μ) :
    ‖H[μ] y - H[μ] x
        - (InnerProductSpace.toDualMap ℝ E (((1 / μ : ℝ) • x))) (y - x)‖ ≤
      (1 / (2 * μ : ℝ)) * ‖y - x‖ ^ (2 : ℕ) := by
  first
  | exact _root_.huber_boundary_remainder_bound
  | exact _root_.huber_boundary_remainder_bound (μ := μ) (x := x) (y := y) (hx := hx)
  | solve | apply _root_.huber_boundary_remainder_bound <;> assumption

#print axioms recovered_6

lemma recovered_7 (μ : PosReal) (x : E) :
    HasFDerivAt (H[μ] : E → ℝ)
      (InnerProductSpace.toDualMap ℝ E (((1 / μ : ℝ) • radial_ball_clip μ x))) x := by
  first
  | exact _root_.hasFDerivAt_huber_function_radial_ball_clip
  | exact _root_.hasFDerivAt_huber_function_radial_ball_clip (μ := μ) (x := x)
  | solve | apply _root_.hasFDerivAt_huber_function_radial_ball_clip <;> assumption

#print axioms recovered_7

lemma recovered_8 (μ : PosReal) (x : E) :
    P[Metric.closedBall (0 : E) μ] x = {radial_ball_clip μ x} := by
  first
  | exact _root_.projection_mapping_closedBall_eq_singleton_radial_ball_clip
  | exact _root_.projection_mapping_closedBall_eq_singleton_radial_ball_clip (μ := μ) (x := x)
  | solve | apply _root_.projection_mapping_closedBall_eq_singleton_radial_ball_clip <;> assumption

#print axioms recovered_8

lemma recovered_9 (μ : PosReal) (x y : E) :
    inner ℝ (radial_ball_clip μ x - radial_ball_clip μ y) (x - y) ≥
      ‖radial_ball_clip μ x - radial_ball_clip μ y‖ ^ (2 : ℕ) := by
  first
  | exact _root_.radial_ball_clip_firmly_nonexpansive
  | exact _root_.radial_ball_clip_firmly_nonexpansive (μ := μ) (x := x) (y := y)
  | solve | apply _root_.radial_ball_clip_firmly_nonexpansive <;> assumption

#print axioms recovered_9

lemma recovered_10 (μ : PosReal) :
    LipschitzWith 1 (radial_ball_clip μ : E → E) := by
  first
  | exact _root_.radial_ball_clip_nonexpansive
  | exact _root_.radial_ball_clip_nonexpansive (μ := μ)
  | solve | apply _root_.radial_ball_clip_nonexpansive <;> assumption

#print axioms recovered_10
section Smooth

-- Proof sketch: prove differentiability and the `(1 / μ)`-Lipschitz derivative bound for `H[μ]`
-- using the explicit clipped-ball derivative field, then unfold `is_l_smooth_on`.
/-  Example 6.62: for a positive parameter `μ`, the Huber function `H[μ]` is globally
`(1 / μ)`-smooth. -/

theorem recovered_11 (μ : PosReal) :
    is_l_smooth_on (H[μ] : E → ℝ) Set.univ (Real.toNNReal ((1 : ℝ) / μ)) := by
  first
  | exact _root_.huber_function_is_inv_mu_smooth
  | exact _root_.huber_function_is_inv_mu_smooth (μ := μ)
  | solve | apply _root_.huber_function_is_inv_mu_smooth <;> assumption

#print axioms recovered_11
end Smooth

section Gradient

-- Proof sketch: rewrite the canonical clipped derivative field using the shrinkage factor from
-- Example 6.19.
/-  The Fréchet derivative of the Huber function at `x` is the Riesz functional associated to
`(1 / μ) • (x - u)` at the canonical radial shrinkage point
`u = (1 - μ / max {‖x‖, μ}) • x`. This is the completion-free source-facing rendering of the
textbook gradient formula `∇ H_μ(x) = (1 / μ) (x - prox_{μ‖·‖}(x))`, with the proximal point
written using the Chapter 6 owner formula from Example 6.19. -/

theorem recovered_12
    (μ : PosReal) (x : E) :
    HasFDerivAt (H[μ] : E → ℝ)
      (InnerProductSpace.toDualMap ℝ E
        (((1 : ℝ) / μ) • (x - (1 - (μ : ℝ) / max ‖x‖ μ) • x))) x := by
  first
  | exact _root_.hasFDerivAt_huber_function_inv_mu_smul_sub_shrinkage
  | exact _root_.hasFDerivAt_huber_function_inv_mu_smul_sub_shrinkage (μ := μ) (x := x)
  | solve | apply _root_.hasFDerivAt_huber_function_inv_mu_smul_sub_shrinkage <;> assumption

#print axioms recovered_12

theorem recovered_13 (μ : PosReal) (x : E) :
    HasFDerivAt (H[μ] : E → ℝ)
      (InnerProductSpace.toDualMap ℝ E
        (if ‖x‖ ≤ μ then ((1 : ℝ) / μ) • x else (1 / ‖x‖) • x)) x := by
  first
  | exact _root_.hasFDerivAt_huber_function_piecewise
  | exact _root_.hasFDerivAt_huber_function_piecewise (μ := μ) (x := x)
  | solve | apply _root_.hasFDerivAt_huber_function_piecewise <;> assumption

#print axioms recovered_13
end Gradient

end


end


end Recovery_F_ff42c294cf4bf546f2bae648
