import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_10
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f7d16c462e0f3e9e606f93f4








-- Declarations for this item will be appended below by the statement pipeline.

open scoped RealInnerProductSpace Gradient

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-
Theorem 5.10 is `source-facing`: the textbook states the Euclidean-ball version. The reusable
`bridge/view` underneath it is the intrinsic segment formulation below, where the only geometric
input is that the closed segment from `x` to `y` stays in the `C²` domain. The canonical
second-order data is the bilinear Hessian `bilinearIteratedFDerivTwo`.
-/

-- Proof sketch: compose `f` with the affine line map `t ↦ AffineMap.lineMap x y t` on `[0, 1]`
-- and apply the one-variable Taylor theorem with Lagrange remainder. The first derivative of the
-- pullback at `0` is `⟪∇ f x, y - x⟫`, and the second derivative at an intermediate point is the
-- Hessian quadratic form `bilinearIteratedFDerivTwo ℝ f ξ (y - x) (y - x)`.
omit [CompleteSpace E] in
/-  Helper for Theorem 5.10: restricting a `C²` function to the affine segment from `x` to `y`
keeps it `C²` on `uIcc (0 : ℝ) 1`. -/

lemma recovered_0
    {U : Set E} {f : E → ℝ} {x y : E}
    (hf : ContDiffOn ℝ 2 f U) (hsegment : segment ℝ x y ⊆ U) :
    ContDiffOn ℝ 2 (fun t : ℝ ↦ f (AffineMap.lineMap x y t)) (Set.uIcc (0 : ℝ) 1) := by
  first
  | exact _root_.segmentPullbackContDiffOn
  | solve | apply _root_.segmentPullbackContDiffOn <;> assumption

#print axioms recovered_0

lemma recovered_1
    {U : Set E} {f : E → ℝ} {x y : E}
    (hU_open : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hsegment : segment ℝ x y ⊆ U) :
    derivWithin (fun t : ℝ ↦ f (AffineMap.lineMap x y t)) (Set.uIcc (0 : ℝ) 1) 0 =
      inner ℝ (∇ f x) (y - x) := by
  first
  | exact _root_.segmentPullbackDerivWithinZero
  | solve | apply _root_.segmentPullbackDerivWithinZero <;> assumption

#print axioms recovered_1
omit [CompleteSpace E] in
/-  Helper for Theorem 5.10: the affine line map has vanishing second iterated derivative. -/

lemma recovered_2
    {x y : E} (t : ℝ) :
    iteratedDeriv 2 (AffineMap.lineMap x y : ℝ → E) t = 0 := by
  first
  | exact _root_.iteratedDerivTwoLineMap
  | solve | apply _root_.iteratedDerivTwoLineMap <;> assumption

#print axioms recovered_2
omit [CompleteSpace E] in
/-  Helper for Theorem 5.10: the second derivative of the segment pullback is the Hessian
quadratic form evaluated on the direction `y - x`. -/

lemma recovered_3
    {U : Set E} {f : E → ℝ} {x y : E}
    (hU_open : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hsegment : segment ℝ x y ⊆ U)
    {t : ℝ} (ht : t ∈ Set.uIoo (0 : ℝ) 1) :
    iteratedDeriv 2 (fun s : ℝ ↦ f (AffineMap.lineMap x y s)) t =
      bilinearIteratedFDerivTwo ℝ f (AffineMap.lineMap x y t) (y - x) (y - x) := by
  first
  | exact _root_.segmentPullbackIteratedDerivTwo
  | solve | apply _root_.segmentPullbackIteratedDerivTwo <;> assumption

#print axioms recovered_3

theorem recovered_4
    {U : Set E} {f : E → ℝ} {x y : E}
    (hU_open : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hsegment : segment ℝ x y ⊆ U) :
    ∃ ξ ∈ segment ℝ x y,
      f y = f x + inner ℝ (∇ f x) (y - x)
        + (1 / 2 : ℝ) * bilinearIteratedFDerivTwo ℝ f ξ (y - x) (y - x) := by
  first
  | exact _root_.linear_approximation_on_segment_with_lagrange_remainder
  | solve | apply _root_.linear_approximation_on_segment_with_lagrange_remainder <;> assumption

#print axioms recovered_4
end

section

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-  Source-facing corollary for Theorem 5.10: if `f : ℝ^n → ℝ` is twice continuously
differentiable on an open set `U`
containing the ball `Metric.ball x r`, then every `y` in that ball admits a point `ξ` on the
segment from `x` to `y` such that the second-order Taylor expansion of `f` at `x` with Lagrange
remainder holds. The Hessian term is expressed by the canonical bilinear second derivative
`bilinearIteratedFDerivTwo`. -/

theorem recovered_5
    {U : Set E} {f : E → ℝ} {x y : E} {r : ℝ}
    (hU_open : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hball : Metric.ball x r ⊆ U)
    (hy : y ∈ Metric.ball x r) :
    ∃ ξ ∈ segment ℝ x y,
      f y = f x + inner ℝ (∇ f x) (y - x)
        + (1 / 2 : ℝ) * bilinearIteratedFDerivTwo ℝ f ξ (y - x) (y - x) := by
  first
  | exact _root_.linear_approximation_with_lagrange_remainder
  | solve | apply _root_.linear_approximation_with_lagrange_remainder <;> assumption

#print axioms recovered_5
end


end


end Recovery_F_f7d16c462e0f3e9e606f93f4
