/-
Copyright (c) 2023 Chenyi Li, Ziyu Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Zaiwen Wen
-/
module
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.Convex.FirstOrder
public import ReasLib.Algebra.Order.WeightedPotential

/-! # Gradient steps and convergence along explicit trajectories

The update relation, smoothness, convexity and stepsize conditions are separate
arguments. No algorithm class or finite-dimensional trajectory owner is required.
-/
public section
noncomputable section
open Set InnerProductSpace
open scoped BigOperators

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {L : NNReal}

/-- The exact smooth upper model for a gradient step, for any real stepsize. -/
theorem is_l_smooth_on.gradient_step_upper_bound (hf : is_l_smooth_on f univ L)
    (a : ℝ) (x : E) :
    f (x - a • gradient f x) ≤
      f x - a * (1 - (L : ℝ) * a / 2) * ‖gradient f x‖ ^ 2 := by
  have hu := hf.upper_bound convex_univ (mem_univ x) (mem_univ (x - a • gradient f x))
  rw [(hf.1 x (mem_univ x)).hasGradientAt.hasFDerivAt.fderiv] at hu
  simp only [toDual_apply_apply, sub_sub_cancel_left, inner_neg_right, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hu
  convert hu using 1
  ring

private lemma gradient_step_le_half (hf : is_l_smooth_on f univ L)
    {a : ℝ} (ha : 0 ≤ a) (hstep : (L : ℝ) * a ≤ 1) (x : E) :
    f (x - a • gradient f x) ≤ f x - a / 2 * ‖gradient f x‖ ^ 2 := by
  have hc : a / 2 ≤ a * (1 - (L : ℝ) * a / 2) := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hstep)]
  exact (hf.gradient_step_upper_bound a x).trans
    (by nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖gradient f x‖)])

/-- A gradient step controls the squared-distance potential to any comparison point.
The multiplied form includes a zero stepsize. -/
theorem is_l_smooth_on.gradient_step_potential (hf : is_l_smooth_on f univ L)
    (hc : ConvexOn ℝ univ f) {a : ℝ} (ha : 0 ≤ a) (hstep : (L : ℝ) * a ≤ 1)
    (x z : E) :
    2 * a * (f (x - a • gradient f x) - f z) ≤
      ‖x - z‖ ^ 2 - ‖x - a • gradient f x - z‖ ^ 2 := by
  have hd := gradient_step_le_half hf ha hstep x
  have hs := hc.firstOrder_of_hasFDerivAt
    (hf.1 x (mem_univ x)).hasGradientAt.hasFDerivAt (mem_univ x) (mem_univ z)
  simp only [toDual_apply_apply] at hs
  have hneg : inner ℝ (gradient f x) (z - x) = -inner ℝ (gradient f x) (x - z) := by
    rw [← neg_sub x z, inner_neg_right]
  have hb : f (x - a • gradient f x) - f z ≤
      inner ℝ (gradient f x) (x - z) - a / 2 * ‖gradient f x‖ ^ 2 := by linarith
  have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * a by positivity)
  have hn : ‖x - a • gradient f x - z‖ ^ 2 = ‖x - z‖ ^ 2 -
      2 * a * inner ℝ (gradient f x) (x - z) + a ^ 2 * ‖gradient f x‖ ^ 2 := by
    rw [sub_right_comm, norm_sub_sq_real, inner_smul_right,
      real_inner_comm (gradient f x) (x - z), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [hn]
  nlinarith [hm]

/-- A fixed-step trajectory has an `O(1/k)` objective comparison bound.
The comparison point need not be a minimizer, and `L = 0` is permitted. -/
theorem is_l_smooth_on.gradient_descent_rate (hf : is_l_smooth_on f univ L)
    (hc : ConvexOn ℝ univ f) {x : ℕ → E} {a : ℝ} (ha : 0 < a)
    (hstep : (L : ℝ) * a ≤ 1)
    (hupdate : ∀ k : ℕ, x (k + 1) = x k - a • gradient f (x k)) (k : ℕ) (z : E) :
    f (x (k + 1)) - f z ≤ 1 / (2 * ((k : ℝ) + 1) * a) * ‖x 0 - z‖ ^ 2 := by
  let u := fun i : ℕ ↦ f (x (i + 1)) - f z
  let V := fun i : ℕ ↦ ‖x i - z‖ ^ 2
  have hmono : Antitone (fun i ↦ f (x i)) := antitone_nat_of_succ_le (fun i ↦ by
    rw [hupdate i]
    have hd := gradient_step_le_half hf ha.le hstep (x i)
    nlinarith [mul_nonneg (show 0 ≤ a / 2 by positivity) (sq_nonneg ‖gradient f (x i)‖)])
  have hu : Antitone u := by
    intro i j hij
    exact sub_le_sub_right (hmono (Nat.add_le_add_right hij 1)) (f z)
  have hp (i : ℕ) : 2 * a * u i ≤ V i - V (i + 1) := by
    dsimp [u, V]
    rw [hupdate i]
    exact hf.gradient_step_potential hc ha.le hstep (x i) z
  have h := hu.le_div_mul_succ_of_mul_le_sub (show 0 < 2 * a by positivity) k
    (fun i _ => hp i) (sq_nonneg ‖x (k + 1) - z‖)
  have hden : 2 * a * ((k : ℝ) + 1) = 2 * ((k : ℝ) + 1) * a := by ring
  rw [hden] at h
  simpa only [u, V, div_eq_mul_inv, one_div, one_mul, mul_comm] using h

end
