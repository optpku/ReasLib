/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.Newton.CubicTrial
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence and a sufficient optimality condition for a cubic Newton model

For convex objectives the Taylor polynomial has a positive semidefinite
quadratic term. For positive cubic coefficients the model therefore
attains its minimum in finite dimension. The first-order condition
suffices for global minimality even for zero regularization.
-/

public section

namespace CubicComparison

open scoped Gradient
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {L : NNReal} {M : ℝ} {x z : E}

@[expose] noncomputable def modelValue (f : E → ℝ) (M : ℝ) (x y : E) : ℝ :=
  secondOrderTaylorModelAt f x y + M / 6 * ‖y - x‖^3

omit [CompleteSpace E] in
/-- The supporting plane of the norm cubed. -/
theorem cube_tangent (v w : E) :
    ‖v‖^3 + 3 * ‖v‖ * inner ℝ v (w - v) ≤ ‖w‖^3 := by
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have h := (le_abs_self _).trans (abs_real_inner_le_norm v w)
  linarith only [mul_le_mul_of_nonneg_left h (norm_nonneg v),
    show 0 ≤ (‖w‖-‖v‖)^2 * (‖w‖ + 2*‖v‖) by positivity]

theorem isMinOn_of_stationary (hf : HessianLipschitzOn L univ f)
    (hc : ConvexOn ℝ univ f) (hm : 0 ≤ M)
    (he : ∇ f x + hessian f x (z-x) = -((M / 2 * ‖z-x‖) • (z-x))) :
    IsMinOn (modelValue f M x) univ z := by
  intro y _
  have ht := taylor_lower hf hc x z y
  rw [he, inner_neg_left, real_inner_smul_left] at ht
  have hb := cube_tangent (z-x) (y-x)
  rw [sub_sub_sub_cancel_right] at hb
  change modelValue f M x z ≤ modelValue f M x y
  unfold modelValue
  linarith only [ht, mul_le_mul_of_nonneg_left hb hm]

theorem exists_minimizer [FiniteDimensional ℝ E]
    (hf : HessianLipschitzOn L univ f) (hc : ConvexOn ℝ univ f)
    (hm : 0 < M) (x : E) :
    ∃ z, IsMinOn (modelValue f M x) univ z := by
  let R := 1 + 6 * ‖∇ f x‖ / M
  have hp : 0 ≤ R := by unfold R; positivity
  have hcont : Continuous (modelValue f M x) := by
    change Continuous (fun y => secondOrderTaylorModelAt f x y + M / 6 * ‖y - x‖^3)
    simp only [secondOrderTaylorModelAt_apply]
    fun_prop
  have hx := Metric.mem_closedBall_self (x := x) hp
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall x R).exists_isMinOn ⟨x, hx⟩ hcont.continuousOn
  refine ⟨z, fun y _ => ?_⟩
  by_cases hy : y ∈ Metric.closedBall x R
  · exact hz hy
  change modelValue f M x z ≤ modelValue f M x y
  refine le_trans (b := modelValue f M x x) (hz hx) ?_
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have hr : 1 + 6 * ‖∇ f x‖ / M ≤ ‖y-x‖ := le_of_not_ge hy
  have hd : 6 * ‖∇ f x‖ ≤ M * ‖y-x‖^2 := by
    have hl : 6 * ‖∇ f x‖ / M ≤ ‖y-x‖^2 := by nlinarith [sq_nonneg (‖y-x‖ - 1)]
    rw [mul_comm M]
    exact (div_le_iff₀ hm).mp hl
  have ht := taylor_lower hf hc x x y
  simp only [sub_self, map_zero, add_zero] at ht
  have hi := (abs_le.mp (abs_real_inner_le_norm (∇ f x) (y-x))).1
  unfold modelValue
  rw [sub_self, norm_zero, zero_pow (by decide : 3 ≠ 0)]
  linarith only [ht, hi, mul_le_mul_of_nonneg_right hd (norm_nonneg (y-x))]

end CubicComparison
