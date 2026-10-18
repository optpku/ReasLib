import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Lemma_10_65
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7fe673e32ee6bc00e3b7680a





local notation "Λ[" a "]" => primalCounterparts a

-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open scoped DualNorm

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Lemma 10.65 is `source-facing`: it is the one-step sufficient-decrease estimate for the
non-Euclidean gradient method. Domain sampling points to the Chapter 5 smoothness owner
`is_l_smooth_on`, Chapter 10's dual-norm owner surface `‖·‖_*`, Chapter 6's positive-scalar
owner `PosReal`, and Chapter 10's primal-counterpart owner `Λ[·]` for the chosen descent
direction. The primitive data are therefore just the current point `x`, the positive curvature
parameter `L`, and the chosen primal counterpart `xDagger`; the trial iterate is the displayed
update `x - (‖f'(x)‖_* / L) • xDagger`, not an additional packaged owner. -/

-- Proof sketch: use `hf` on `Set.univ` to obtain differentiability of `f` at `x` and the
-- descent estimate for the pair
-- `(x, x - (‖f'(x)‖_* / L) • xDagger)`. Rewrite the derivative pairing with
-- `apply_eq_norm_of_mem_primalCounterparts hDagger`, and reduce the squared norm term with
-- `norm_eq_one_of_mem_primalCounterparts (by intro h; simpa [h] using hDagger) hDagger`.
/-  Helper for Lemma 10.65: the primal-counterpart equality rewrites the linear term in the
non-Euclidean step. -/

lemma recovered_0
    {a : E →L[ℝ] ℝ} {xDagger : E} (hDagger : xDagger ∈ Λ[a]) (L : PosReal) :
    a (-(‖a‖ / (L : ℝ)) • xDagger) = -((‖a‖ / (L : ℝ)) * ‖a‖) := by
  first
  | exact _root_.scaled_primal_counterpart_pairing
  | exact _root_.scaled_primal_counterpart_pairing (a := a) (xDagger := xDagger) (hDagger := hDagger) (L := L)
  | solve | apply _root_.scaled_primal_counterpart_pairing <;> assumption

#print axioms recovered_0

lemma recovered_1
    {a : E →L[ℝ] ℝ} {xDagger : E} (hDagger : xDagger ∈ Λ[a]) (L : PosReal) :
    ‖-(‖a‖ / (L : ℝ)) • xDagger‖ ^ (2 : ℕ) ≤ (‖a‖ / (L : ℝ)) ^ (2 : ℕ) := by
  first
  | exact _root_.scaled_primal_counterpart_norm_sq_le
  | exact _root_.scaled_primal_counterpart_norm_sq_le (a := a) (xDagger := xDagger) (hDagger := hDagger) (L := L)
  | solve | apply _root_.scaled_primal_counterpart_norm_sq_le <;> assumption

#print axioms recovered_1

theorem recovered_2
    {f : E → ℝ} {Lf : NNReal} (hf : is_l_smooth_on f Set.univ Lf)
    (x : E) (L : PosReal) (xDagger : E)
    (hDagger : xDagger ∈ Λ[fderiv ℝ f x]) :
    f (x - (‖fderiv ℝ f x‖_* / (L : ℝ)) • xDagger) ≤
      f x -
        (((L : ℝ) - (Lf : ℝ) / 2) / (L : ℝ) ^ 2) *
          ‖fderiv ℝ f x‖_* ^ 2 := by
  first
  | exact _root_.non_euclidean_gradient_method_sufficient_decrease
  | exact _root_.non_euclidean_gradient_method_sufficient_decrease (f := f) (Lf := Lf) (hf := hf) (x := x) (L := L) (xDagger := xDagger) (hDagger := hDagger)
  | solve | apply _root_.non_euclidean_gradient_method_sufficient_decrease <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_7fe673e32ee6bc00e3b7680a
