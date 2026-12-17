/-
Released under Apache 2.0 license as described in the file LICENSE.
Upstream formalization by Chenyi Li, Wanli Ma, Zichen Wang.
Source: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34,
OptimizationTheoryAndMethods_SunYuan_2006/Chap01/Theorem_1_3_19.lean
-/
module

public import ReasLib.Analysis.Convex.StrongConvex.FirstOrder
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith

/-!
# A radius bound for the sublevel through a differentiability point

This is the gradient estimate in the proof of Sun and Yuan (2006),
Theorem 1.3.19, pp. 47–48, with strong convexity on the entire convex domain.
A Hessian bound only on a possibly disconnected sublevel does not suffice.
-/
public section
namespace StrongConvexOn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Q : Set E} {f : E → ℝ} {μ : ℝ} {x g : E}

/-- The sublevel through a feasible point with gradient `g` is contained in
the closed ball of radius `2 ‖g‖ / μ` centered at that point. -/
theorem sublevel_subset_closedBall_of_hasGradientAt
    (hf : StrongConvexOn Q μ f) (hμ : 0 < μ) (hx : x ∈ Q) (hg : HasGradientAt f g x) :
    {y ∈ Q | f y ≤ f x} ⊆ Metric.closedBall x (2 * ‖g‖ / μ) := by
  rintro y ⟨hy, hle⟩
  rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hμ]
  rcases eq_or_ne y x with rfl | hne
  · simp
  have hsupport := hf.lower_tangent_quadratic_of_hasGradientAt hx hy hg
  have hinner := neg_le_of_abs_le (abs_real_inner_le_norm g (y - x))
  apply le_of_mul_le_mul_right _ (norm_sub_pos_iff.mpr hne)
  linarith only [hsupport, hinner, hle]

end StrongConvexOn
