/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Order.WeightedPotential
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.Convex.FirstOrder

/-!
# Descent estimates for a gradient step

For a globally `L`-smooth objective, the quadratic upper bound controls the
change in value after a step of size `a` by
`-a (1 - L a / 2) ‖∇f(x)‖²`. With a positive smoothness constant and the
reciprocal step size, this gives a decrease of at least `‖∇f(x)‖² / (2 L)`.

Under convexity, a nonnegative step with `L a ≤ 1` also bounds the weighted gap
at the new point by the decrease in squared distance to any comparison point.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization* (2004), Chapters 1 and 2.
-/

@[expose] public section

noncomputable section

section
open Set InnerProductSpace
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {L : NNReal}

/-- For a globally `L`-smooth function, the value after a gradient step from `x` with any
real stepsize `a` is bounded above by `f x - a * (1 - L * a / 2) * ‖gradient f x‖ ^ 2`. -/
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

/-- For a C¹ function with globally `L`-Lipschitz gradient, the quadratic upper Taylor bound
at `x` bounds the value at `x - h • gradient f x` by
`f x - h * (1 - L * h / 2) * ‖gradient f x‖ ^ 2` for every real stepsize `h`. -/
theorem gradient_step_value_decrease_of_contDiffOne_withLipschitzGradient
    {L : NNReal} {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hgrad : LipschitzWith L (gradient f)) (x : E) (h : ℝ) :
    f (x - h • gradient f x) ≤
      f x - (h * (1 - ((L : ℝ) * h) / 2)) * ‖gradient f x‖ ^ (2 : ℕ) := by
  have hsmooth : is_l_smooth_on f Set.univ L :=
    is_l_smooth_on_iff_lipschitzOnWith_gradient.mpr
      ⟨fun z _ ↦ hf.differentiable_one z, hgrad.lipschitzOnWith⟩
  exact hsmooth.gradient_step_upper_bound h x

/-- For a differentiable objective `f` on a real Hilbert space with `L`-Lipschitz gradient
and `0 < L`, a gradient step of size `1 / L` from any point `x` decreases the objective
by at least `(1 / (2 * L)) * ‖gradient f x‖ ^ 2`. -/
theorem gradient_step_value_descent_of_lipschitzGradient
    (f : E → ℝ) {L : ℝ} (hL : 0 < L)
    (hf : Differentiable ℝ f)
    (hgrad : LipschitzWith ⟨L, le_of_lt hL⟩ (gradient f))
    (x : E) :
    f (x - (1 / L) • gradient f x) ≤
      f x - (1 / (2 * L)) * ‖gradient f x‖ ^ (2 : ℕ) := by
  have hsmooth : is_l_smooth_on f Set.univ ⟨L, le_of_lt hL⟩ :=
    is_l_smooth_on_iff_lipschitzOnWith_gradient.mpr
      ⟨fun y _ ↦ hf y, hgrad.lipschitzOnWith⟩
  have hcoeff : (1 / L) * (1 - L * (1 / L) / 2) = 1 / (2 * L) := by
    field_simp [ne_of_gt hL]
    ring
  calc
    f (x - (1 / L) • gradient f x) ≤
        f x - ((1 / L) * (1 - L * (1 / L) / 2)) * ‖gradient f x‖ ^ (2 : ℕ) :=
      hsmooth.gradient_step_upper_bound (1 / L) x
    _ = f x - (1 / (2 * L)) * ‖gradient f x‖ ^ (2 : ℕ) := by rw [hcoeff]

private lemma gradient_step_le_half (hf : is_l_smooth_on f univ L)
    {a : ℝ} (ha : 0 ≤ a) (hstep : (L : ℝ) * a ≤ 1) (x : E) :
    f (x - a • gradient f x) ≤ f x - a / 2 * ‖gradient f x‖ ^ 2 := by
  have hc : a / 2 ≤ a * (1 - (L : ℝ) * a / 2) := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hstep)]
  exact (hf.gradient_step_upper_bound a x).trans
    (by nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖gradient f x‖)])

/-- For a convex, globally `L`-smooth function and a stepsize `a` with `0 ≤ a` and `L * a ≤ 1`,
the drop in squared distance to any comparison point `z` bounds `2 * a` times the objective
gap between the new iterate and `z`. The bound includes a zero stepsize. -/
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

/- A fixed-step trajectory has an `O(1/k)` objective comparison bound.
The comparison point need not be a minimizer, and `L = 0` is permitted. -/

end
