/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.Rosenbrock
public import ReasLib.Optimization.LeastSquares.NormalEquation
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unweighted Rosenbrock least squares

The objective is half the squared Euclidean norm of the residual
(x₁ − x₀², 1 − x₀). The module computes its residual Jacobian and
verifies the normal equations for concrete steps from the origin.

The first two Gauss–Newton iterates are (1, 0) and (1, 1). The second
has zero residual and is a global minimizer. The first
Levenberg–Marquardt iterate with positive damping μ is (1 / (1 + μ), 0).

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 7.
-/

@[expose] public section

open Matrix

namespace Rosenbrock.Unweighted

noncomputable section

/-- The unweighted Rosenbrock residual is `r(x) = (x 1 - (x 0)^2, 1 - x 0)`. -/
def residual (x : rosenbrockPoint) : rosenbrockPoint :=
  WithLp.toLp 2 <| ![x 1 - (x 0) ^ (2 : ℕ), 1 - x 0]

/-- The starting point of the unweighted Rosenbrock iterations is `(0, 0)ᵀ`. -/
def initialPoint : rosenbrockPoint :=
  WithLp.toLp 2 <| ![(0 : ℝ), 0]

/-- The explicit first Gauss–Newton increment from the origin is `(1, 0)ᵀ`. -/
def gaussNewtonFirstStep : rosenbrockPoint :=
  WithLp.toLp 2 <| ![(1 : ℝ), 0]

/-- The first Gauss–Newton iterate adds the first increment to the starting point. -/
def gaussNewtonFirstIterate : rosenbrockPoint :=
  initialPoint + gaussNewtonFirstStep

/-- The explicit second Gauss–Newton increment from the first iterate is `(0, 1)ᵀ`. -/
def gaussNewtonSecondStep : rosenbrockPoint :=
  WithLp.toLp 2 <| ![(0 : ℝ), 1]

/-- The second Gauss–Newton iterate adds the second increment to the first iterate. -/
def gaussNewtonSecondIterate : rosenbrockPoint :=
  gaussNewtonFirstIterate + gaussNewtonSecondStep

/-- The first Levenberg–Marquardt increment from the origin is `(1 / (1 + μ), 0)ᵀ`
for a positive damping parameter `μ`. -/
noncomputable def levenbergMarquardtStep (μ : Set.Ioi (0 : ℝ)) : rosenbrockPoint :=
  WithLp.toLp 2 <| ![(1 / (1 + μ) : ℝ), 0]

/-- The first Levenberg–Marquardt iterate adds the increment for positive damping `μ` to the
starting point. -/
noncomputable def levenbergMarquardtFirstIterate (μ : Set.Ioi (0 : ℝ)) : rosenbrockPoint :=
  initialPoint + levenbergMarquardtStep μ

/-- The derivative of the residual at `x` sends `v` to `(-2 * x 0 * v 0 + v 1, -v 0)`. -/
private theorem residual_hasFDerivAt (x : rosenbrockPoint) :
    HasFDerivAt residual
      (Matrix.toEuclideanLin !![-(2 * x 0), (1 : ℝ); -(1 : ℝ), (0 : ℝ)]).toContinuousLinearMap x := by
  let D : rosenbrockPoint →L[ℝ] rosenbrockPoint :=
    (Matrix.toEuclideanLin !![-(2 * x 0), (1 : ℝ); -(1 : ℝ), (0 : ℝ)]).toContinuousLinearMap
  let rho : rosenbrockPoint → Fin 2 → ℝ := fun y ↦ ![y 1 - (y 0) ^ (2 : ℕ), 1 - y 0]
  let iso : rosenbrockPoint ≃L[ℝ] (Fin 2 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  let coord0 : rosenbrockPoint →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  let coord1 : rosenbrockPoint →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
  have firstCoordinateSquare_hasFDerivAt :
      HasFDerivAt
        (fun y : rosenbrockPoint ↦ (y 0) ^ (2 : ℕ))
        (((2 : ℝ) * x 0) • coord0)
        x := by
    have hy0 : HasFDerivAt (fun y : rosenbrockPoint ↦ y 0) coord0 x := by
      -- The first coordinate projection is a continuous linear functional.
      simpa [coord0] using (PiLp.hasFDerivAt_apply (p := 2) x 0)
    have hmul :
        HasFDerivAt
          (fun y : rosenbrockPoint ↦ y 0 * y 0)
          (x 0 • coord0 + x 0 • coord0)
          x := by
      -- Differentiate the coordinate square as a product before normalizing its spelling.
      exact hy0.mul hy0
    convert hmul using 1
    · ext y
      rw [pow_two]
    · ext v
      simp [coord0, two_mul, add_smul]
  have firstResidualCoordinate_hasFDerivAt :
      HasFDerivAt
        ((fun y : rosenbrockPoint ↦ y 1) - fun y : rosenbrockPoint ↦ (y 0) ^ (2 : ℕ))
        (coord1 - (((2 : ℝ) * x 0) • coord0))
        x := by
    have hy1 : HasFDerivAt (fun y : rosenbrockPoint ↦ y 1) coord1 x := by
      -- The second coordinate projection is the other canonical continuous linear functional.
      simpa [coord1] using (PiLp.hasFDerivAt_apply (p := 2) x 1)
    exact hy1.sub firstCoordinateSquare_hasFDerivAt
  have hproj0 :
      (ContinuousLinearMap.proj 0).comp ((iso : rosenbrockPoint →L[ℝ] (Fin 2 → ℝ)).comp D) =
        coord1 - (((2 : ℝ) * x 0) • coord0) := by
    -- Compare the packaged derivative with the first coordinate formula.
    ext v
    have hv0 : vecHead v.ofLp = v 0 := rfl
    have hv1 : vecHead (vecTail v.ofLp) = v 1 := rfl
    simp [D, iso, coord0, coord1, hv0, hv1, Matrix.toLpLin_apply]
    ring
  have hproj1 :
      (ContinuousLinearMap.proj 1).comp ((iso : rosenbrockPoint →L[ℝ] (Fin 2 → ℝ)).comp D) =
        -coord0 := by
    -- The second coordinate is the linear form `v ↦ -v 0`.
    ext v
    have hv0 : vecHead v.ofLp = v 0 := rfl
    simp [D, iso, coord0, hv0, Matrix.toLpLin_apply]
  have hrho : HasFDerivAt rho ((iso : rosenbrockPoint →L[ℝ] (Fin 2 → ℝ)).comp D) x := by
    -- Differentiate the two residual coordinates separately.
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · refine (firstResidualCoordinate_hasFDerivAt.congr_fderiv hproj0.symm).congr_of_eventuallyEq ?_
      filter_upwards with y
      simp [rho]
    · have hy0 : HasFDerivAt (fun y : rosenbrockPoint ↦ y 0) coord0 x := by
        simpa [coord0] using (PiLp.hasFDerivAt_apply (p := 2) x 0)
      -- The second residual coordinate is `1 - y 0`.
      simpa [rho, hproj1, sub_eq_add_neg, add_comm] using hy0.neg.const_add (1 : ℝ)
  -- Transfer the coordinate derivative back across the Euclidean-space equivalence.
  exact (iso.comp_hasFDerivAt_iff (f := residual) (x := x) (f' := D)).mp <|
    by simpa [residual, rho, iso, D] using hrho

/-- A two-by-two matrix with rows `(a, b)` and `(c, d)` sends `(u, v)` to
`(a * u + b * v, c * u + d * v)`. -/
private theorem twoByTwoMulVec
    (a b c d u v : ℝ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![u, v] =
      ![a * u + b * v, c * u + d * v] := by
  -- Expand the `Fin 2` matrix-vector product once so the theorem-local arithmetic stays small.
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The half-squared least-squares objective for the unweighted Rosenbrock residual is
`(1 / 2) * ((x 1 - (x 0)^2)^2 + (1 - x 0)^2)`. -/
theorem objective_eq (x : rosenbrockPoint) :
    nonlinearLeastSquaresObjective residual x =
      (1 / 2 : ℝ) * ((x 1 - (x 0) ^ (2 : ℕ)) ^ (2 : ℕ) + (1 - x 0) ^ (2 : ℕ)) := by
  -- Rewrite the canonical least-squares objective into the two explicit residual coordinates.
  simpa [residual, Fin.sum_univ_two] using
    nonlinearLeastSquaresObjective_eq_half_sum residual x

/-- The unweighted Rosenbrock residual has Jacobian rows `(-2 * x 0, 1)` and `(-1, 0)` at `x`. -/
theorem residual_jacobian_eq (x : rosenbrockPoint) :
    residualJacobianMatrix residual x =
      !![-(2 * x 0), (1 : ℝ); -(1 : ℝ), (0 : ℝ)] := by
  -- Compare both matrices through their Euclidean linear actions.
  let D : rosenbrockPoint →L[ℝ] rosenbrockPoint :=
    (Matrix.toEuclideanLin !![-(2 * x 0), (1 : ℝ); -(1 : ℝ), (0 : ℝ)]).toContinuousLinearMap
  apply Matrix.toEuclideanLin.injective
  ext v i
  have hcalc :
      Matrix.toEuclideanLin (residualJacobianMatrix residual x) v =
        (Matrix.toEuclideanLin !![-(2 * x 0), (1 : ℝ); -(1 : ℝ), (0 : ℝ)]) v := by
    calc
      Matrix.toEuclideanLin (residualJacobianMatrix residual x) v
          = fderiv ℝ residual x v := by
              simpa using residualJacobianMatrix_apply_eq_fderiv residual x v
      _ = D v := by
            rw [(residual_hasFDerivAt x).fderiv]
      _ = (Matrix.toEuclideanLin !![-(2 * x 0), (1 : ℝ); -(1 : ℝ), (0 : ℝ)]) v := by
            rfl
  exact congrArg (fun z : rosenbrockPoint ↦ z i) hcalc

/-- The first Gauss–Newton iterate satisfies the normal equation at the starting point. -/
theorem gaussNewtonFirstIterate_solvesNormalEquation :
    solvesGaussNewtonNormalEquation residual initialPoint
      gaussNewtonFirstIterate := by
  have hJ0 :
      residualJacobianMatrix residual initialPoint =
        !![(0 : ℝ), (1 : ℝ); -(1 : ℝ), (0 : ℝ)] := by
    -- Evaluate the explicit Jacobian formula at the zero initial point.
    simpa [initialPoint, PiLp.toLp_apply] using residual_jacobian_eq initialPoint
  have hgrad0 :
      leastSquaresGradient residual initialPoint =
        WithLp.toLp 2 ![(-1 : ℝ), 0] := by
    -- Multiply the initial Jacobian transpose by the initial residual vector.
    rw [leastSquaresGradient_eq_toLp_mulVec, hJ0]
    ext i
    fin_cases i <;>
      simp [residual, initialPoint, Matrix.mulVec, dotProduct, Fin.sum_univ_two, PiLp.toLp_apply]
  have hstep :
      (gaussNewtonFirstIterate - initialPoint).ofLp = ![(1 : ℝ), 0] := by
    -- The first iterate differs from the initial point by the explicit step `(1, 0)`.
    ext i
    fin_cases i <;>
      simp [gaussNewtonFirstIterate, initialPoint, gaussNewtonFirstStep, PiLp.toLp_apply]
  have hA0 :
      gaussNewtonNormalMatrix residual initialPoint =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    -- The initial Gauss-Newton normal matrix is the identity.
    rw [gaussNewtonNormalMatrix_eq, hJ0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hneggrad0 : -(![(-1 : ℝ), 0] : Fin 2 → ℝ) = ![(1 : ℝ), 0] := by
    ext i
    fin_cases i <;> norm_num
  -- After the coordinate rewrite, the normal equation is a direct `2 × 2` computation.
  rw [solvesGaussNewtonNormalEquation_iff_mulVec, hstep, hgrad0, hA0]
  -- The identity matrix fixes the explicit first Gauss-Newton step.
  simp [hneggrad0]

/-- The first Gauss–Newton iterate from the origin is `(1, 0)ᵀ`. -/
theorem gaussNewtonFirstIterate_eq :
    gaussNewtonFirstIterate = (WithLp.toLp 2 <| ![(1 : ℝ), 0]) := by
  -- The first iterate is just the starting point plus the explicit first step.
  ext i
  fin_cases i <;>
    simp [gaussNewtonFirstIterate, initialPoint, gaussNewtonFirstStep]

/-- The second Gauss–Newton iterate satisfies the normal equation at the first iterate. -/
theorem gaussNewtonSecondIterate_solvesNormalEquation :
    solvesGaussNewtonNormalEquation residual gaussNewtonFirstIterate
      gaussNewtonSecondIterate := by
  have hJ1 :
      residualJacobianMatrix residual gaussNewtonFirstIterate =
        !![(-2 : ℝ), (1 : ℝ); -(1 : ℝ), (0 : ℝ)] := by
    -- Rewrite the base point to `(1, 0)` before evaluating the Jacobian formula.
    rw [gaussNewtonFirstIterate_eq]
    simpa [PiLp.toLp_apply] using residual_jacobian_eq (WithLp.toLp 2 ![(1 : ℝ), 0])
  have hJ1' :
      residualJacobianMatrix residual (WithLp.toLp 2 ![(1 : ℝ), 0]) =
        !![(-2 : ℝ), (1 : ℝ); -(1 : ℝ), (0 : ℝ)] := by
    simpa [PiLp.toLp_apply] using residual_jacobian_eq (WithLp.toLp 2 ![(1 : ℝ), 0])
  have hgrad1 :
      leastSquaresGradient residual gaussNewtonFirstIterate =
        WithLp.toLp 2 ![(2 : ℝ), -1] := by
    -- Multiply `J(1,0)ᵀ` by the residual vector at `(1,0)`.
    rw [gaussNewtonFirstIterate_eq, leastSquaresGradient_eq_toLp_mulVec, hJ1']
    ext i
    fin_cases i <;>
      simp [residual, Matrix.mulVec, dotProduct, Fin.sum_univ_two, PiLp.toLp_apply]
  have hstep :
      (gaussNewtonSecondIterate - gaussNewtonFirstIterate).ofLp =
        ![(0 : ℝ), 1] := by
    -- The second iterate adds the explicit second step `(0, 1)`.
    ext i
    fin_cases i <;>
      simp [gaussNewtonSecondIterate, gaussNewtonFirstIterate,
        gaussNewtonSecondStep, PiLp.toLp_apply]
  have hA1 :
      gaussNewtonNormalMatrix residual gaussNewtonFirstIterate =
        !![(5 : ℝ), (-2 : ℝ); (-2 : ℝ), (1 : ℝ)] := by
    -- Multiply `J(1,0)ᵀ` and `J(1,0)` coordinatewise to get the explicit Gram matrix.
    rw [gaussNewtonNormalMatrix_eq, hJ1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hA1step :
      (!![(5 : ℝ), (-2 : ℝ); (-2 : ℝ), (1 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![(0 : ℝ), 1] =
        ![(-2 : ℝ), 1] := by
    -- Apply the shared `2 × 2` normal form to the explicit second step.
    simpa using twoByTwoMulVec (5 : ℝ) (-2 : ℝ) (-2 : ℝ) (1 : ℝ) (0 : ℝ) (1 : ℝ)
  have hneggrad1 : -(![(2 : ℝ), -1] : Fin 2 → ℝ) = ![(-2 : ℝ), 1] := by
    ext i
    fin_cases i <;> norm_num
  -- The second normal equation is again a direct coordinate computation.
  rw [solvesGaussNewtonNormalEquation_iff_mulVec, hstep, hgrad1, hA1]
  -- The rewritten equation is exactly the explicit matrix-vector product computed above.
  simpa [WithLp.ofLp_toLp, hneggrad1] using hA1step

/-- The second Gauss–Newton iterate from the origin is `(1, 1)ᵀ`. -/
theorem gaussNewtonSecondIterate_eq :
    gaussNewtonSecondIterate = (WithLp.toLp 2 <| ![(1 : ℝ), 1]) := by
  -- The second iterate is the first explicit iterate plus the second explicit step.
  ext i
  fin_cases i <;>
    simp [gaussNewtonSecondIterate, gaussNewtonFirstIterate_eq,
      gaussNewtonSecondStep]

/-- The second Gauss–Newton iterate attains objective value zero. -/
theorem gaussNewtonSecondIterate_objective_eq_zero :
    nonlinearLeastSquaresObjective residual gaussNewtonSecondIterate = 0 :=
  by
  -- Rewrite the iterate and the objective into the textbook coordinates and simplify.
  rw [gaussNewtonSecondIterate_eq, objective_eq]
  norm_num [PiLp.toLp_apply]

/-- The second Gauss–Newton iterate globally minimizes the unweighted Rosenbrock
least-squares objective because the residual vanishes there. -/
theorem gaussNewtonSecondIterate_isMinOn :
    IsMinOn (nonlinearLeastSquaresObjective residual) Set.univ gaussNewtonSecondIterate := by
  apply nonlinearLeastSquaresObjective_isMinOn_univ_of_residual_eq_zero
  rw [gaussNewtonSecondIterate_eq]
  ext i
  fin_cases i <;> norm_num [residual, PiLp.toLp_apply]

/-- For every positive damping parameter `μ`, the first Levenberg–Marquardt increment
satisfies the regularized normal equation at the starting point. -/
theorem levenbergMarquardtStep_solvesNormalEquation
    (μ : Set.Ioi (0 : ℝ)) :
    solvesLevenbergMarquardtNormalEquation
      (residualJacobianMatrix residual initialPoint)
      (leastSquaresGradient residual initialPoint).ofLp
      (μ : ℝ)
      (levenbergMarquardtStep μ).ofLp := by
  have hJ0 :
      residualJacobianMatrix residual initialPoint =
        !![(0 : ℝ), (1 : ℝ); -(1 : ℝ), (0 : ℝ)] := by
    -- Reuse the explicit Jacobian formula at the initial point.
    simpa [initialPoint, PiLp.toLp_apply] using residual_jacobian_eq initialPoint
  have hgrad0 :
      leastSquaresGradient residual initialPoint =
        WithLp.toLp 2 ![(-1 : ℝ), 0] := by
    -- Reuse the initial gradient computation from the first Gauss-Newton step.
    rw [leastSquaresGradient_eq_toLp_mulVec, hJ0]
    ext i
    fin_cases i <;>
      simp [residual, initialPoint, Matrix.mulVec, dotProduct, Fin.sum_univ_two, PiLp.toLp_apply]
  have hμne : (1 + (μ : ℝ)) ≠ 0 := by
    -- The damping parameter is positive, so the denominator is nonzero.
    have hμpos : 0 < (μ : ℝ) := μ.2
    nlinarith
  have hAμ :
      (residualJacobianMatrix residual initialPoint)ᵀ *
          residualJacobianMatrix residual initialPoint +
        (μ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          !![(1 + (μ : ℝ) : ℝ), (0 : ℝ); (0 : ℝ), 1 + (μ : ℝ)] := by
    -- The regularized initial normal matrix is diagonal with entries `1 + μ`.
    rw [hJ0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hAμstep :
      (!![(1 + (μ : ℝ) : ℝ), (0 : ℝ); (0 : ℝ), 1 + (μ : ℝ)] :
          Matrix (Fin 2) (Fin 2) ℝ).mulVec (levenbergMarquardtStep μ).ofLp =
        ![(1 : ℝ), 0] := by
    -- Expand the damped step and reduce the diagonal matrix action to one scalar identity.
    rw [levenbergMarquardtStep, WithLp.ofLp_toLp, twoByTwoMulVec]
    ext i
    fin_cases i
    · simp [div_eq_mul_inv, hμne]
    · simp
  have hneggrad0coord : -(![(-1 : ℝ), 0] : Fin 2 → ℝ) = ![(1 : ℝ), 0] := by
    ext i
    fin_cases i <;> norm_num
  -- After expanding the regularized normal matrix, only the first coordinate needs a scalar solve.
  rw [solvesLevenbergMarquardtNormalEquation_iff, hgrad0, hAμ]
  -- The final damped normal equation is the explicit diagonal solve computed above.
  simpa [WithLp.ofLp_toLp, hneggrad0coord] using hAμstep

/-- For positive damping `μ`, the first Levenberg–Marquardt iterate from the origin is
`(1 / (1 + μ), 0)ᵀ`. -/
theorem levenbergMarquardtFirstIterate_eq (μ : Set.Ioi (0 : ℝ)) :
    levenbergMarquardtFirstIterate μ =
      (WithLp.toLp 2 <| ![(1 / (1 + μ) : ℝ), 0]) := by
  -- The first Levenberg-Marquardt iterate adds the explicit damped step to the zero start.
  ext i
  fin_cases i <;>
    simp [levenbergMarquardtFirstIterate, initialPoint,
      levenbergMarquardtStep]

end

end Rosenbrock.Unweighted
