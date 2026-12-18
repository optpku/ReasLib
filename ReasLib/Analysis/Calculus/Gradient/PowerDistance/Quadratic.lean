/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Calculus.Gradient.PowerDistance
public import ReasLib.Analysis.Calculus.Gradient.Hessian.Lipschitz
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum

/-!
# The quadratic power distance has constant identity Hessian
-/

@[expose] public section

noncomputable section

namespace QuadraticDistance

open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem regular (z : E) : ContDiff ℝ 2 (powerDistance 2 z) := by
  rw [show powerDistance 2 z = fun x => (1/2:ℝ)*‖x-z‖^2 by
    funext x; rw [powerDistance_apply,Real.rpow_two]]
  have hd : ContDiff ℝ 2 (fun x => x-z) := contDiff_id.sub contDiff_const
  exact contDiff_const.mul (hd.norm_sq (𝕜:=ℝ))

variable [CompleteSpace E]

theorem gradient_eq (z : E) : ∇ (powerDistance 2 z) = fun x => x-z := by
  funext x
  simpa using (hasGradientAt_powerDistance (le_refl (2:ℝ)) z x).gradient

theorem hessian_eq (z x : E) :
    hessian (powerDistance 2 z) x = ContinuousLinearMap.id ℝ E := by
  rw [hessian_def,gradient_eq]
  exact ((hasFDerivAt_id (𝕜:=ℝ) x).sub_const z).fderiv

theorem bound (z : E) : powerDistance 2 z ∈ C22[0] := by
  apply HasLipschitzContinuousHessian.of_contDiff_two_of_hessian_norm_sub_le (regular z)
  intro x y
  simp [hessian_eq]

end QuadraticDistance
