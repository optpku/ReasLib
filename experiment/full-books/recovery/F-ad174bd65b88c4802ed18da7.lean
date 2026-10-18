import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Corollary_10_47
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ad174bd65b88c4802ed18da7




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u v

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/- Corollary 10.47 is `bridge/view`: the source statement is about closure of smoothability under
nonnegative linear combinations and affine precomposition. The owner abstractions are the Chapter
10 predicates `is_smoothable`, `is_smoothable_nonneg`, and the approximation-level closure lemmas
from Theorem 10.46. This corollary should therefore reuse those owners directly rather than
rebuilding a local nonnegative smoothability predicate. -/

namespace is_smoothable_nonneg

/-  The Chapter 10 smoothability owner is closed under nonnegative weighted sums, with parameters
obtained by the same weighted sum. -/

theorem recovered_0
    {h1 h2 : E → ℝ} {α1 β1 α2 β2 : NNReal}
    (hh1 : is_smoothable_nonneg h1 α1 β1)
    (hh2 : is_smoothable_nonneg h2 α2 β2)
    (gamma1 gamma2 : NNReal) :
    is_smoothable_nonneg
      (fun x ↦ (gamma1 : ℝ) * h1 x + (gamma2 : ℝ) * h2 x)
      (gamma1 * α1 + gamma2 * α2)
      (gamma1 * β1 + gamma2 * β2) := by
  first
  | exact _root_.is_smoothable_nonneg.nonneg_weighted_sum
  | exact _root_.is_smoothable_nonneg.nonneg_weighted_sum (h1 := h1) (h2 := h2) (α1 := α1) (β1 := β1) (α2 := α2) (β2 := β2) (hh1 := hh1) (hh2 := hh2) (gamma1 := gamma1) (gamma2 := gamma2)
  | solve | apply _root_.is_smoothable_nonneg.nonneg_weighted_sum <;> assumption

#print axioms is_smoothable_nonneg.recovered_0

theorem recovered_1
    {h : V → ℝ} {α β : NNReal}
    (hh : is_smoothable_nonneg h α β)
    (φ : E →ᴬ[ℝ] V) :
    is_smoothable_nonneg
      (fun x ↦ h (φ x))
      (α * ‖φ.contLinear‖₊ ^ (2 : ℕ))
      β := by
  first
  | exact _root_.is_smoothable_nonneg.precompose_continuousAffineMap
  | exact _root_.is_smoothable_nonneg.precompose_continuousAffineMap (h := h) (α := α) (β := β) (hh := hh) (φ := φ)
  | solve | apply _root_.is_smoothable_nonneg.precompose_continuousAffineMap <;> assumption

#print axioms is_smoothable_nonneg.recovered_1
end is_smoothable_nonneg

-- Proof sketch: first convert both smoothable inputs to `is_smoothable_nonneg`. For each `μ`,
-- choose the corresponding approximation witnesses and combine their convexity, pointwise bounds,
-- and smoothness estimates termwise. This is exactly the smooth-approximation closure mechanism
-- from `IsSmoothApproximationNonneg.nonneg_weighted_sum` lifted from one fixed `μ` to the
-- `∀ μ` smoothability predicate.
/-  Corollary 10.47 (1): part (a). A nonnegative linear combination of two smoothable convex
functions is nonnegatively smoothable, with parameters obtained by the same linear combination. -/

theorem recovered_2
    {h1 h2 : E → ℝ} {alpha1 beta1 alpha2 beta2 : PosReal}
    (gamma1 gamma2 : NNReal)
    (hh1 : is_smoothable h1 alpha1 beta1)
    (hh2 : is_smoothable h2 alpha2 beta2) :
    is_smoothable_nonneg
      (fun x ↦ (gamma1 : ℝ) * h1 x + (gamma2 : ℝ) * h2 x)
      (gamma1 * PosReal.toNNReal alpha1 + gamma2 * PosReal.toNNReal alpha2)
      (gamma1 * PosReal.toNNReal beta1 + gamma2 * PosReal.toNNReal beta2) := by
  first
  | exact _root_.weighted_sum_is_smoothable_nonneg
  | exact _root_.weighted_sum_is_smoothable_nonneg (h1 := h1) (h2 := h2) (alpha1 := alpha1) (beta1 := beta1) (alpha2 := alpha2) (beta2 := beta2) (gamma1 := gamma1) (gamma2 := gamma2) (hh1 := hh1) (hh2 := hh2)
  | solve | apply _root_.weighted_sum_is_smoothable_nonneg <;> assumption

#print axioms recovered_2

theorem recovered_3
    {h : V → ℝ} {alpha beta : PosReal}
    (A : E →L[ℝ] V) (b : V)
    (hh : is_smoothable h alpha beta) :
    is_smoothable_nonneg
      (fun x ↦ h (A x + b))
      (PosReal.toNNReal alpha * ‖A‖₊ ^ (2 : ℕ))
      (PosReal.toNNReal beta) := by
  first
  | exact _root_.affine_precomposition_is_smoothable_nonneg
  | exact _root_.affine_precomposition_is_smoothable_nonneg (h := h) (alpha := alpha) (beta := beta) (A := A) (b := b) (hh := hh)
  | solve | apply _root_.affine_precomposition_is_smoothable_nonneg <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_ad174bd65b88c4802ed18da7
