/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.AcceleratedCubic.PairPotential
public import ReasLib.Analysis.Calculus.Gradient.Optimality
public import ReasLib.Optimization.Algorithms.Newton.QuadraticModel.Estimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic objectives with a possibly singular constant Hessian
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic.Consecutive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {L : ℝ} {f : E → ℝ} {z : E}

open scoped RealInnerProductSpace Gradient

/-- For a twice continuously differentiable objective with constant
Hessian the Lipschitz constant of the second derivative can be zero,
independently of the parameter used to regularize the algorithm. -/
theorem zero_variation (hf : ContDiff ℝ 2 f)
    (h : ∀ x y, hessian f x = hessian f y) : f ∈ C22[0] := by
  apply HasLipschitzContinuousHessian.of_contDiff_two_of_hessian_norm_sub_le hf
  intro x y
  simp [h x y]

private theorem exact_model (hf : f ∈ C22[0]) (x y : E) :
    f y = f x + ⟪∇ f x,y-x⟫ + 1/2*⟪hessian f x (y-x),y-x⟫ := by
  have he := HasLipschitzContinuousHessian.secondOrderTaylorModel_error_le hf x y
  simpa only [NNReal.coe_zero,zero_div,zero_mul,abs_nonpos_iff,sub_eq_zero,
    secondOrderTaylorModelAt_apply] using he

private theorem value (hf : f ∈ C22[0]) (hz : IsMinOn f Set.univ z) (d : E) :
    f (z+d) = f z + 1/2*⟪hessian f z d,d⟫ := by
  simpa only [hz.gradient_eq_zero,inner_zero_left,add_zero,add_sub_cancel_left]
    using exact_model hf z (z+d)

/-- Divide the gap and the gradient by the curvature bound used by
the algorithm. The objective itself need only have constant Hessian. -/
def normalized (hf : f ∈ C22[0]) (hz : IsMinOn f Set.univ z) (hl : 0 < L) : Form E where
  z := z
  val x := (f x - f z)/L
  grad x := L⁻¹ • ∇ f x
  zero := by simp
  nn x := div_nonneg (sub_nonneg.mpr (hz (Set.mem_univ x))) hl.le
  expand x y := by
    have he := exact_model hf x y
    have hq : hessian f x = hessian f z := by
      have hh := HasLipschitzContinuousHessian.norm_sub_le hf x z
      simpa [sub_eq_zero] using hh
    rw [hq] at he
    rw [real_inner_smul_left]
    field_simp
    linarith only [he,value hf hz (y-x)]
  hom c x := by
    rw [value hf hz (c • x),value hf hz x,map_smul,real_inner_smul_left,real_inner_smul_right]
    ring

theorem scaled_step (hf : f ∈ C22[0]) (hz : IsMinOn f Set.univ z) (hl : 0 < L)
    {x y : E} {s : ℝ}
    (hg : ∇ f x + hessian f x (y-x) = -((s*L * ‖y-x‖) • (y-x))) :
    (normalized hf hz hl).grad y = (s*‖x-y‖) • (x-y) := by
  have he := HasLipschitzContinuousHessian.gradient_remainder_le hf x y
  have ha : ∇ f y - ∇ f x = hessian f x (y-x) := by simpa [sub_eq_zero] using he
  have h : ∇ f y = ∇ f x + hessian f x (y-x) := by rw [← ha]; abel
  change L⁻¹ • ∇ f y = _
  rw [h,hg,norm_sub_rev y x,← neg_sub x y,smul_neg,smul_neg,smul_neg,neg_neg,smul_smul]
  congr 1
  field_simp

end AcceleratedCubic.Consecutive
