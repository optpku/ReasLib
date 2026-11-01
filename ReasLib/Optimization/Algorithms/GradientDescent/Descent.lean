module

public import ReasLib.Algebra.Order.WeightedPotential
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.Convex.FirstOrder

@[expose] public section

noncomputable section

section
open Set InnerProductSpace
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {L : NNReal}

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

/- A gradient step controls the squared-distance potential to any comparison point.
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

/- A fixed-step trajectory has an `O(1/k)` objective comparison bound.
The comparison point need not be a minimizer, and `L = 0` is permitted. -/

end
