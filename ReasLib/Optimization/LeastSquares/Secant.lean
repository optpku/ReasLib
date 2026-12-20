/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.LeastSquares.Derivatives
public import ReasLib.Optimization.LeastSquares.NormalEquation
public import ReasLib.Optimization.QuasiNewton.Secant

/-!
# Secant equations for least-squares Hessian corrections

Weighting component Hessian approximations by the residuals at the new
iterate gives a correction matrix. If each component approximation satisfies
its secant equation, the correction maps the displacement to the transposed
Jacobian difference applied to the new residual. The module also isolates
the correction action in the secant equation for the full Hessian approximation
by subtracting the new-point Gauss–Newton normal matrix action.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 7.
-/

public section

open Matrix
open scoped BigOperators

namespace LeastSquares

variable {m n : ℕ}

/-- Suppose the residual map is differentiable at `xk` and `xk1` and each component
Hessian approximation maps the displacement `xk1 - xk` to its residual-coordinate gradient
difference. The sum of these matrices weighted by the residual coordinates at `xk1` satisfies
the Hessian-form secant equation with vector `(J(xk1) - J(xk))ᵀ r(xk1)`. -/
theorem correctionSecant_of_componentSecants
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (xk xk1 : EuclideanSpace ℝ (Fin n))
    (Bnext : Matrix (Fin n) (Fin n) ℝ) (componentHessians : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hxk : DifferentiableAt ℝ r xk) (hxk1 : DifferentiableAt ℝ r xk1)
    (hB :
      Bnext = ∑ i : Fin m, EuclideanSpace.equiv (Fin m) ℝ (r xk1) i • componentHessians i)
    (hHi :
      ∀ i : Fin m,
        (componentHessians i).toEuclideanLin (xk1 - xk) =
          gradient (fun y : EuclideanSpace ℝ (Fin n) ↦
            EuclideanSpace.equiv (Fin m) ℝ (r y) i) xk1 -
          gradient (fun y : EuclideanSpace ℝ (Fin n) ↦
            EuclideanSpace.equiv (Fin m) ℝ (r y) i) xk) :
    satisfiesQuasiNewtonEquationHessianForm
      Bnext.toEuclideanLin
      (xk1 - xk)
      (((residualJacobianMatrix r xk1 - residualJacobianMatrix r xk)ᵀ).toEuclideanLin
        (r xk1)) := by
  rw [satisfiesQuasiNewtonEquationHessianForm]
  let weight (i : Fin m) : ℝ := EuclideanSpace.equiv (Fin m) ℝ (r xk1) i
  let coordinate (i : Fin m) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
    EuclideanSpace.equiv (Fin m) ℝ (r y) i
  calc
    Bnext.toEuclideanLin (xk1 - xk) =
        (∑ i : Fin m, weight i • componentHessians i).toEuclideanLin (xk1 - xk) := by
      rw [hB]
    _ = ∑ i : Fin m, weight i • (componentHessians i).toEuclideanLin (xk1 - xk) := by
      simp
    _ = ∑ i : Fin m, (weight i • gradient (coordinate i) xk1 -
          weight i • gradient (coordinate i) xk) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [hHi i, smul_sub]
    _ = ((residualJacobianMatrix r xk1)ᵀ).toEuclideanLin (r xk1) -
        ((residualJacobianMatrix r xk)ᵀ).toEuclideanLin (r xk1) := by
      rw [Finset.sum_sub_distrib]
      exact congrArg₂ (· - ·)
        (transposeJacobian_apply_eq_sum_smul_gradient r xk1 (r xk1) hxk1).symm
        (transposeJacobian_apply_eq_sum_smul_gradient r xk (r xk1) hxk).symm
    _ = ((residualJacobianMatrix r xk1 - residualJacobianMatrix r xk)ᵀ).toEuclideanLin
          (r xk1) := by
      rw [Matrix.transpose_sub, map_sub, LinearMap.sub_apply]

/-- If the sum of the new-point Gauss–Newton normal matrix and the correction matrix
maps `s` to the least-squares gradient difference, the correction action on `s` equals
that difference minus the normal matrix action on `s`. -/
theorem correctionAction_eq_gradientDifference_sub_normalAction
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xk xk1 s : EuclideanSpace ℝ (Fin n)) (Bnext : Matrix (Fin n) (Fin n) ℝ)
    (hstep :
      (gaussNewtonNormalMatrix r xk1 + Bnext).toEuclideanLin s =
        leastSquaresGradient r xk1 - leastSquaresGradient r xk) :
    Bnext.toEuclideanLin s =
      leastSquaresGradient r xk1 - leastSquaresGradient r xk -
        (gaussNewtonNormalMatrix r xk1).toEuclideanLin s := by
  rw [map_add, LinearMap.add_apply, add_comm] at hstep
  exact eq_sub_iff_add_eq.mpr hstep

end LeastSquares
