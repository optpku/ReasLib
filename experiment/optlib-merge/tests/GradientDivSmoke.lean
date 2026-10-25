import ReasLib
import experiment.«optlib-merge».tests.GradientDivRecovery
noncomputable section
-- The division norm identity includes the zero denominator.
example : ‖(-3 : ℝ)/0‖ = ‖(-3 : ℝ)‖*‖(1 : ℝ)/0‖ :=
  OptlibRecovery.GradientDiv.Vert_div (-3) 0
-- Cancellation is valid for negative b and d, not just nonnegative coefficients.
example : ‖2/((-2:ℝ)*(-2)*(-2))‖*(-3)*(0+1)*
    ((-5)*‖(-2:ℝ)‖*‖(-2:ℝ)‖*‖(-2:ℝ)‖/(4*(0+1))) = ((-5:ℝ)/2)*(-3) :=
  OptlibRecovery.GradientDiv.Simplifying₂ (-2) (-3) 0 (-5) (by norm_num) (by norm_num)
-- Compose the recovered reciprocal rule with the existing affine gradient interface.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x v : E} (hf : HasGradientAt f v x) (c : ℝ) (hc : f x-c ≠ 0) :
    HasGradientAt (fun y => 1/(f y-c)) (- (1/(f x-c)^2) • v) x :=
  OptlibRecovery.GradientDiv.HasGradientAt.one_div (hf.sub_const c) hc
