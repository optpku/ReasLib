/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.Newton.QuadraticModel.Estimates
public import ReasLib.Analysis.Convex.FirstOrder.Gradient
import ReasLib.Analysis.Convex.Hessian.Operator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison of an accepted cubic Newton step with an arbitrary point

For a convex function with an `L`-Lipschitz Hessian, the coefficient
`(L + M) / 6` from direct Taylor comparison can be replaced by `L / 4`
uniformly in the regularization parameter `0 ≤ M ≤ 2 L`.

Use the tangent inequality at the new point with weight `M / (2 L)`
and the accepted model at the old point with the remaining weight.
A square then eliminates the distance from the new point to the test
point. The argument does not require a bound on any level set.
-/

public section

namespace CubicComparison

private theorem scalar (L M s t r u : ℝ) (hL : 0 < L)
    (hm : 0 ≤ M) (hM : M ≤ 2 * L) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (ha : u ≤ M / 4 * s * (r^2 - s^2 - t^2) + L / 2 * s^2 * t)
    (hb : u ≤ L / 6 * r^3 + M / 12 * s * (3 * r^2 - s^2 - 3 * t^2)) :
    u ≤ L / 4 * r^3 := by
  have hpoly : 3 * L * M * s * r^2 ≤
      M * (M + L/4) * s^3 + L * (L+M) * r^3 := by
    apply (mul_le_mul_iff_right₀ (show 0 < (L+M)^2 by positivity)).mp
    have h₁ : 0 ≤ L * (2*M*s - (L+M)*r)^2 * (M*s + (L+M)*r) := by positivity
    have h₂ : 0 ≤ M * (M * (L-M)^2 + L/4 * (L+M)^2) * s^3 := by positivity
    linarith only [h₁, h₂]
  apply (mul_le_mul_iff_right₀ hL).mp
  have h₁ := mul_le_mul_of_nonneg_left ha hm
  have h₂ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hM)
  have h₃ : 0 ≤ L * M * s * (2*t - s)^2 := by positivity
  linarith only [hpoly, h₁, h₂, h₃]

open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {L : NNReal} {M : ℝ} {x z : E}

/-- The quadratic model at `x` admits its own global supporting plane at `z`. -/
theorem taylor_lower (hf : HessianLipschitzOn L Set.univ f)
    (hc : ConvexOn ℝ Set.univ f) (x z y : E) :
    secondOrderTaylorModelAt f x z +
      inner ℝ (∇ f x + hessian f x (z - x)) (y - z) ≤ secondOrderTaylorModelAt f x y := by
  have hp := (Hessian.convexOn_iff_hessian_isPositive isOpen_univ convex_univ hf.contDiffOn).mp
    hc x (Set.mem_univ _)
  have hn := hp.inner_nonneg_left (y - z)
  have he : inner ℝ (hessian f x (y - z)) (z - x) =
      inner ℝ (hessian f x (z - x)) (y - z) := by
    apply Eq.trans (hp.isSymmetric (y - z) (z - x))
    exact real_inner_comm _ _
  rw [secondOrderTaylorModelAt_apply, secondOrderTaylorModelAt_apply,
    show y - x = (y - z) + (z - x) from (sub_add_sub_cancel y z x).symm,
    map_add, inner_add_right, inner_add_left, inner_add_left, inner_add_right, inner_add_right]
  linarith only [he, hn]

/-- Bounds from the tangent at the accepted point and the quadratic model. -/
theorem trial_bounds (hf : HessianLipschitzOn L Set.univ f)
    (hc : ConvexOn ℝ Set.univ f)
    (he : ∇ f x + hessian f x (z - x) = -((M / 2 * ‖z - x‖) • (z - x)))
    (hacc : f z ≤ secondOrderTaylorModelAt f x z + M / 6 * ‖z - x‖ ^ 3)
    (y : E) :
    f z - f y ≤ M / 4 * ‖z-x‖ * (‖y-x‖^2 - ‖z-x‖^2 - ‖y-z‖^2) +
        (L : ℝ) / 2 * ‖z-x‖^2 * ‖y-z‖ ∧
    f z - f y ≤ (L : ℝ) / 6 * ‖y-x‖^3 +
        M / 12 * ‖z-x‖ * (3 * ‖y-x‖^2 - ‖z-x‖^2 - 3 * ‖y-z‖^2) := by
  have hp : 2 * inner ℝ (z - x) (y - z) =
      ‖y - x‖ ^ 2 - ‖z - x‖ ^ 2 - ‖y - z‖ ^ 2 := by
    have h := norm_add_sq_real (z - x) (y - z)
    rw [add_comm (z - x), sub_add_sub_cancel] at h
    linarith only [h]
  have hq := taylor_lower hf hc x z y
  rw [he, inner_neg_left, real_inner_smul_left] at hq
  have hty := (abs_le.mp (hf.secondOrderTaylorModel_error_le x y (Set.mem_univ _)
    (Set.mem_univ _))).1
  constructor
  case right =>
    linarith only [hacc, hq, hty, congrArg (fun v => M * ‖z - x‖ * v) hp]
  have hh := hf.gradient_deviation_le x z (Set.mem_univ _) (Set.mem_univ _)
  rw [sub_sub, he, sub_neg_eq_add] at hh
  have hl := hc.lower_tangent_plane_of_hasGradientWithinAt z (Set.mem_univ _) (∇ f z)
    (hasGradientWithinAt_univ.mpr ((hf.contDiffOn.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ z))).differentiableAt
      (by norm_num)).hasGradientAt) y (Set.mem_univ _)
  have hu := (neg_le_of_abs_le (abs_real_inner_le_norm
    (∇ f z + (M / 2 * ‖z - x‖) • (z - x)) (y - z)))
  rw [inner_add_left, real_inner_smul_left] at hu
  linarith only [hl, hu, mul_le_mul_of_nonneg_right hh (norm_nonneg (y - z)),
    congrArg (fun v => M * ‖z - x‖ * v) hp]

/-- Any accepted stationary cubic step obeys the comparison with coefficient
`L / 4`. Stationarity is measured at the base point, and acceptance compares
the actual value and the regularized model at the new point. -/
theorem accepted_step_le (hf : HessianLipschitzOn L Set.univ f)
    (hc : ConvexOn ℝ Set.univ f)
    (hm : 0 ≤ M) (hM : M ≤ 2 * (L : ℝ))
    (he : ∇ f x + hessian f x (z - x) = -((M / 2 * ‖z - x‖) • (z - x)))
    (hacc : f z ≤ secondOrderTaylorModelAt f x z + M / 6 * ‖z - x‖ ^ 3)
    (y : E) : f z ≤ f y + (L : ℝ) / 4 * ‖y - x‖ ^ 3 := by
  obtain ⟨ha, hb⟩ := trial_bounds hf hc he hacc y
  rcases L.coe_nonneg.eq_or_lt with hL | hL
  · have hMz : M = 0 := by linarith
    rw [hMz, ← hL] at hb
    rw [← hL]
    linarith only [hb]
  exact sub_le_iff_le_add'.mp
    (scalar _ M _ _ _ _ hL hm hM (norm_nonneg _) (norm_nonneg _) ha hb)

/-- With the exact coefficient `M = L`, the weight two thirds on the
gradient comparison gives a smaller constant than the uniform bound. -/
theorem unit_step_le (hf : HessianLipschitzOn L Set.univ f)
    (hc : ConvexOn ℝ Set.univ f)
    (he : ∇ f x + hessian f x (z - x) = -(((L : ℝ) / 2 * ‖z - x‖) • (z - x)))
    (hacc : f z ≤ secondOrderTaylorModelAt f x z + (L : ℝ) / 6 * ‖z - x‖ ^ 3)
    (y : E) :
    f z ≤ f y + (2 / 9 : ℝ) * L * ‖y - x‖ ^ 3 := by
  obtain ⟨ha, hb⟩ := trial_bounds hf hc he hacc y
  have h₁ : 0 ≤ (L : ℝ) * ‖z-x‖ * (3 * ‖y-z‖ - 2 * ‖z-x‖)^2 := by positivity
  have h₂ : 0 ≤ (L : ℝ) * (‖y-x‖-‖z-x‖)^2 * (2*‖y-x‖ + ‖z-x‖) := by positivity
  linarith only [ha, hb, h₁, h₂]

end CubicComparison
