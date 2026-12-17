/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.GradientDescent.Descent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endpoint estimates for a gradient step on a Hilbert space

A smooth convex function drops by at least the sum of the two squared
gradient norms divided by twice the Lipschitz constant. This form retains
the gradient at the output, which is useful for two-step methods.
-/

public section

open scoped Gradient

namespace ReasLib.Analysis.Convex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {L : NNReal}

/-- A tangent to a differentiable convex function on the whole space is
a global lower bound. -/
theorem gradient_support (hc : ConvexOn ℝ Set.univ f) {x : E}
    (hg : HasGradientAt f (∇ f x) x) (y : E) :
    f x + inner ℝ (∇ f x) (y - x) ≤ f y := by
  exact hc.firstOrder_of_hasFDerivAt hg.hasFDerivAt (Set.mem_univ x) (Set.mem_univ y)

/-- The tangent error bounds the change of gradients. No finite
dimensionality assumption is needed. -/
theorem gradient_gap_sq_le (hc : ConvexOn ℝ Set.univ f)
    (hg : ∀ x, HasGradientAt f (∇ f x) x) (hl : LipschitzWith L (∇ f))
    (hp : 0 < (L : ℝ)) (x y : E) :
    ‖∇ f x - ∇ f y‖ ^ 2 ≤ 2 * (L : ℝ) * (f x - f y - inner ℝ (∇ f y) (x - y)) := by
  let d := ∇ f x - ∇ f y
  let z := x - (1 / (L : ℝ)) • d
  have hs : is_l_smooth_on f Set.univ L :=
    is_l_smooth_on_iff_lipschitzOnWith_gradient.mpr
      ⟨fun u _ => (hg u).differentiableAt, hl.lipschitzOnWith⟩
  have hu := is_l_smooth_on_univ_descent_lemma hs x z
  have hd := gradient_support hc (hg y) z
  have he : x - z = (1 / (L : ℝ)) • d := sub_sub_cancel x _
  rw [he, show z - x = -((1 / (L : ℝ)) • d) by rw [← he, neg_sub],
    inner_neg_right, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hp)] at hu
  rw [show z - y = (x - y) - (1 / (L : ℝ)) • d by exact sub_right_comm x _ _,
    inner_sub_right, real_inner_smul_right] at hd
  have hn : inner ℝ (∇ f x) d - inner ℝ (∇ f y) d = ‖d‖ ^ 2 := by
    rw [← inner_sub_left]
    exact real_inner_self_eq_norm_sq d
  have ht := hd.trans hu
  field_simp at ht
  change ‖d‖ ^ 2 ≤ _
  linarith

/-- The full gradient step controls the gradients at both endpoints. -/
theorem gradient_step_decrease (hc : ConvexOn ℝ Set.univ f)
    (hg : ∀ x, HasGradientAt f (∇ f x) x) (hl : LipschitzWith L (∇ f))
    (hp : 0 < (L : ℝ)) {x y : E} (hy : y = x - (1 / (L : ℝ)) • ∇ f x) :
    ‖∇ f x‖ ^ 2 + ‖∇ f y‖ ^ 2 ≤ 2 * (L : ℝ) * (f x - f y) := by
  have h := gradient_gap_sq_le hc hg hl hp x y
  have he : x - y = (1 / (L : ℝ)) • ∇ f x := by rw [hy, sub_sub_cancel]
  rw [he, real_inner_smul_right, norm_sub_sq_real, real_inner_comm (∇ f y) (∇ f x)] at h
  field_simp at h
  linarith

/-- At the output of the gradient step the squared gradient norm cannot grow. -/
theorem gradient_step_nonincrease (hc : ConvexOn ℝ Set.univ f)
    (hg : ∀ x, HasGradientAt f (∇ f x) x) (hl : LipschitzWith L (∇ f))
    (hp : 0 < (L : ℝ)) {x y : E} (hy : y = x - (1 / (L : ℝ)) • ∇ f x) :
    ‖∇ f y‖ ^ 2 ≤ ‖∇ f x‖ ^ 2 := by
  have h := gradient_step_decrease hc hg hl hp hy
  have h' := gradient_gap_sq_le hc hg hl hp y x
  have he : y - x = -((1 / (L : ℝ)) • ∇ f x) := by rw [hy]; abel
  rw [he, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h'
  field_simp at h'
  linarith [sq_nonneg ‖∇ f y - ∇ f x‖]

end ReasLib.Analysis.Convex
