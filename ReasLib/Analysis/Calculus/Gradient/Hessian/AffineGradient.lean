/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Curvature
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Hessian of a function with scalar affine gradient

If the gradient on a real Hilbert space has the form `x ↦ c + a • x`, its
derivative is `a` times the identity. Evaluating the associated Hessian
quadratic form in direction `d` therefore gives `a * ‖d‖²` at every point.
-/

@[expose] public section

namespace ReasLib

/-- If the gradient is the affine vector field x ↦ c + a • x, the Hessian
quadratic form in direction d is a times its squared norm. -/
theorem hessianQuadraticAt_of_gradient_eq_const_add_smul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {c : E} {a : ℝ} (hg : gradient f = fun x => c + a • x) (x d : E) :
    hessianQuadraticAt f x d = a * ‖d‖ ^ 2 := by
  have hf : fderiv ℝ (gradient f) x = a • ContinuousLinearMap.id ℝ E := by
    rw [hg]
    exact (((a • ContinuousLinearMap.id ℝ E) : E →L[ℝ] E).hasFDerivAt.const_add c).fderiv
  rw [hessianQuadraticAt, hessian_def, hf]
  change inner ℝ d (a • d) = _
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]

end ReasLib
