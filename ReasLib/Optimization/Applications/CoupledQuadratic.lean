/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.GradientDescent.Iteration
public import ReasLib.Optimization.Algorithms.Newton.MatrixStep
public import ReasLib.Optimization.LineSearch.Step
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Steepest descent and Newton steps for a coupled quadratic

The objective has a positive-definite Hessian with off-diagonal entries
`-1`. Completing the square gives its global minimizer `(1, 1)`. From
`(-2, 4)`, exact line search in the steepest-descent direction selects
step size `5 / 17` and reaches `(26 / 17, 38 / 17)`. A full Newton step
from the same point reaches the minimizer.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 3.
-/

@[expose] public section

noncomputable section

/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

namespace ReasLib.Optimization.CoupledQuadratic

open Matrix

/-- The quadratic objective
`x ↦ (3 / 2) * x₀^2 + (1 / 2) * x₁^2 - x₀ * x₁ - 2 * x₀`. -/
def objective (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (3 / 2 : ℝ) * (x 0) ^ (2 : ℕ) + (1 / 2 : ℝ) * (x 1) ^ (2 : ℕ) - x 0 * x 1 - 2 * x 0

/-- The starting point `(-2, 4)` for steepest descent and Newton iteration. -/
def initialPoint : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(-2 : ℝ), 4]

/-- The global minimizer `(1, 1)` of the quadratic objective. -/
def minimizer : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(1 : ℝ), 1]

/-- The exact first steepest-descent step size `5 / 17` used from `(-2, 4)`. -/
def steepestDescentStepSize : ℝ :=
  5 / 17

/-- The first steepest-descent iterate `(26 / 17, 38 / 17)` from `(-2, 4)`. -/
def steepestDescentFirstIterate : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(26 / 17 : ℝ), 38 / 17]

/-- The constant Hessian matrix `[[3, -1], [-1, 1]]` of the quadratic objective. -/
def hessian : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(3 : ℝ), -1; -1, 1]

/-- The linear term vector `(-2, 0)` in the coordinate gradient formula. -/
def linearTermVector : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(-2 : ℝ), 0]

/-- The constant Hessian matrix is symmetric. -/
theorem hessian_isSymm :
    hessian.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hessian]

/-- The Fréchet derivative of the quadratic core `(1 / 2) * xᵀ H x` at `x`
is the continuous linear functional given by the inner product with `H x`. -/
private theorem hasFDerivAt_quadratic_core
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * dotProduct y (Matrix.toEuclideanLin hessian y))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (Matrix.toEuclideanLin hessian x))
      x := by
  have hHermitian : hessian.IsHermitian := by
    simpa [Matrix.isHermitian_iff_isSymm] using hessian_isSymm
  let T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) hessian
  have hT : T.toLinearMap = Matrix.toEuclideanLin hessian :=
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin hessian
  have hSymmLin0 : hessian.toEuclideanLin.IsSymmetric := by
    exact (Matrix.isSymmetric_toEuclideanLin_iff (A := hessian)).2 hHermitian
  have hSymmLin : T.toLinearMap.IsSymmetric := hT.symm ▸ hSymmLin0
  -- Use the symmetric-operator quadratic derivative once so later coordinate proofs can reuse it.
  have hCore :
      HasStrictFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ T.reApplyInnerSelf y)
        (2 • (innerSL ℝ (T x)))
        x :=
    hSymmLin.hasStrictFDerivAt_reApplyInnerSelf x
  have hScaled :
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * T.reApplyInnerSelf y)
        ((1 / 2 : ℝ) • (2 • (innerSL ℝ (T x))))
        x :=
    hCore.hasFDerivAt.const_mul (1 / 2 : ℝ)
  -- Rewrite the abstract quadratic core back into the explicit `dotProduct` form.
  refine (hScaled.congr_fderiv ?_).congr_of_eventuallyEq ?_
  · have hscale : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [← Nat.cast_smul_eq_nsmul ℝ (2 : ℕ), Nat.cast_ofNat, smul_smul, hscale, one_smul]
    ext y
    change inner ℝ (T.toLinearMap x) y = inner ℝ (hessian.toEuclideanLin x) y
    rw [hT]
  · filter_upwards with y
    calc
      (1 / 2 : ℝ) * dotProduct y (Matrix.toEuclideanLin hessian y)
          = (1 / 2 : ℝ) * inner ℝ y (T y) := by
              congr 1
              exact (Matrix.inner_toEuclideanCLM hessian y y).symm
      _ = (1 / 2 : ℝ) * T.reApplyInnerSelf y := by
            simp [ContinuousLinearMap.reApplyInnerSelf_apply, real_inner_comm]

/-- At every point `x`, the gradient of the objective is the affine matrix action `H x + (-2, 0)`. -/
theorem hasGradientAt_matrix
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt
      objective
      (Matrix.toEuclideanLin hessian x + linearTermVector)
      x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hQuadratic := hasFDerivAt_quadratic_core x
  have hLinear :
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) linearTermVector) y)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) linearTermVector)
        x := by
    -- The affine term is the continuous linear functional induced by `(-2, 0)`.
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) linearTermVector).hasFDerivAt
  -- Assemble the quadratic, linear, and constant pieces before converting to coordinates.
  let hSum :=
    hQuadratic.add (hLinear.add (hasFDerivAt_const (0 : ℝ) x))
  refine
    (hSum.congr_fderiv ?_).congr_of_eventuallyEq ?_
  · ext y
    simp [InnerProductSpace.toDual_apply_apply]
  · filter_upwards with y
    change objective y =
      (1 / 2 : ℝ) * dotProduct y.ofLp (hessian.mulVec y.ofLp) +
        (inner ℝ linearTermVector y + 0)
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change objective y =
      (1 / 2 : ℝ) * dotProduct y.ofLp (hessian.mulVec y.ofLp) +
        (dotProduct y.ofLp (star ![(-2 : ℝ), 0]) + 0)
    simp [objective, hessian, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply]
    ring

/-- At every point `x`, the objective has coordinate gradient `(3 x₀ - x₁ - 2, x₁ - x₀)`. -/
theorem hasGradientAt_objective
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt
      objective
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(3 * x 0 - x 1 - 2 : ℝ), x 1 - x 0])
      x := by
  have hMatrix := hasGradientAt_matrix x
  have hcoord :
      Matrix.toEuclideanLin hessian x + linearTermVector =
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(3 * x 0 - x 1 - 2 : ℝ), x 1 - x 0] := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_add, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
    change hessian.mulVec x.ofLp + ![(-2 : ℝ), 0] =
      ![(3 * x 0 - x 1 - 2 : ℝ), x 1 - x 0]
    ext i
    fin_cases i <;> simp [hessian, dotProduct, Fin.sum_univ_two] <;> ring
  rw [← hcoord]
  exact hMatrix

/-- The gradient of the objective is the affine map `x ↦ (3 x₀ - x₁ - 2, x₁ - x₀)`. -/
theorem gradient_objective
    (x : EuclideanSpace ℝ (Fin 2)) :
    gradient objective x =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(3 * x 0 - x 1 - 2 : ℝ), x 1 - x 0] :=
  (hasGradientAt_objective x).gradient

/-- Completing the square around `(1, 1)` expresses the objective as its minimum value `-1`
plus two nonnegative error terms. -/
theorem objective_eq_completedSquare
    (x : EuclideanSpace ℝ (Fin 2)) :
    objective x =
      (-1 : ℝ) + (x 0 - 1) ^ (2 : ℕ) +
        (1 / 2 : ℝ) * ((x 0 - 1) - (x 1 - 1)) ^ (2 : ℕ) := by
  -- Expand the completed square once so the minimizer proof can use only square nonnegativity.
  simp [objective, pow_two]
  ring

/-- The constant Hessian matrix is positive definite. -/
theorem hessian_posDef :
    hessian.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · simpa [Matrix.isHermitian_iff_isSymm] using hessian_isSymm
  · intro x hx
    change 0 < dotProduct x (hessian.mulVec x)
    have hrewrite :
        dotProduct x (hessian.mulVec x) =
          (x 0 - x 1) ^ (2 : ℕ) + 2 * (x 0) ^ (2 : ℕ) := by
      simp [hessian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hrewrite]
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := by
        intro hx1
        apply hx
        funext i
        fin_cases i
        · exact hx0
        · exact hx1
      have hsq : 0 < (x 0 - x 1) ^ (2 : ℕ) := by
        have hne : x 0 - x 1 ≠ 0 := by simp [hx0, hx1]
        exact sq_pos_of_ne_zero hne
      nlinarith
    · have hsq : 0 < 2 * (x 0) ^ (2 : ℕ) := by
        have hx0sq : 0 < (x 0) ^ (2 : ℕ) := sq_pos_of_ne_zero hx0
        nlinarith
      have hother : 0 ≤ (x 0 - x 1) ^ (2 : ℕ) := sq_nonneg (x 0 - x 1)
      nlinarith

/-- The Newton direction `(3, -3)` at the initial point `(-2, 4)`. -/
def initialNewtonDirection : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(3 : ℝ), (-3 : ℝ)]

/-- The quadratic objective attains its global minimum at `(1, 1)`. -/
theorem minimizer_isMinOn :
    IsMinOn objective Set.univ minimizer := by
  rw [isMinOn_univ_iff]
  intro x
  -- Rewrite both objective values by the completed-square identity and compare the nonnegative
  -- remainder terms.
  have hmin : objective minimizer = -1 := by
    rw [objective_eq_completedSquare]
    norm_num [minimizer, EuclideanSpace.equiv]
  rw [hmin, objective_eq_completedSquare]
  have hsq0 : 0 ≤ (x 0 - 1) ^ (2 : ℕ) := sq_nonneg (x 0 - 1)
  have hsq1 : 0 ≤ ((x 0 - 1) - (x 1 - 1)) ^ (2 : ℕ) := sq_nonneg ((x 0 - 1) - (x 1 - 1))
  nlinarith [hsq0, hsq1]

/-- The steepest-descent profile from `(-2, 4)` is `-8 / 17` plus a positive multiple
of the square centered at `5 / 17`. -/
theorem profile_eq_completedSquare
    (α : ℝ) :
    LineSearch.profile
      objective
      initialPoint
      (GradientDescent.direction objective initialPoint)
      α =
      (-8 / 17 : ℝ) + 306 * (α - 5 / 17) ^ (2 : ℕ) := by
  -- Replace the steepest-descent direction by the explicit initial gradient and expand.
  rw [LineSearch.profile_apply, GradientDescent.direction, gradient_objective]
  simp [objective, initialPoint, EuclideanSpace.equiv, pow_two]
  ring

/-- The step size `5 / 17` minimizes the steepest-descent profile from `(-2, 4)`
over the nonnegative ray. -/
instance exactLineSearch :
    IsExactLineSearchStepOnNonnegativeRay
      objective
      initialPoint
      (GradientDescent.direction
        objective initialPoint)
      steepestDescentStepSize := by
  rw [isExactLineSearchStepOnNonnegativeRay_iff]
  refine ⟨by norm_num [steepestDescentStepSize], ?_⟩
  intro α hα
  -- The completed-square profile turns exact line search into the nonnegativity of one square.
  simp only [steepestDescentStepSize, profile_eq_completedSquare]
  have hsq : 0 ≤ (α - 5 / 17) ^ (2 : ℕ) := sq_nonneg (α - 5 / 17)
  nlinarith [hsq]

/-- An exact steepest-descent step from `(-2, 4)` reaches `(26 / 17, 38 / 17)`. -/
theorem steepestDescent_update :
    GradientDescent.update objective steepestDescentStepSize initialPoint =
      steepestDescentFirstIterate := by
  -- Rewrite the steepest-descent update as `x - α ∇f(x)` and simplify the two coordinates.
  rw [GradientDescent.update_eq_sub_smul_gradient, gradient_objective]
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_sub, WithLp.ofLp_smul]
  change ![(-2 : ℝ), 4] - (5 / 17 : ℝ) •
    ![(3 * initialPoint 0 - initialPoint 1 - 2 : ℝ), initialPoint 1 - initialPoint 0] =
      ![(26 / 17 : ℝ), 38 / 17]
  ext i
  fin_cases i <;> norm_num [initialPoint, EuclideanSpace.equiv]

/-- The Hessian is invertible and sends `(3, -3)` to the negative gradient at `(-2, 4)`. -/
theorem initialNewtonDirection_solves :
    Newton.IsMatrixDirectionAt
      objective
      initialPoint
      (fun _ ↦ hessian)
      initialNewtonDirection := by
  refine ⟨hessian_posDef.isUnit, ?_⟩
  -- Check the two Newton-system coordinates directly against the explicit gradient formula.
  rw [gradient_objective]
  change hessian.mulVec ![(3 : ℝ), -3] =
    -![(3 * initialPoint 0 - initialPoint 1 - 2 : ℝ), initialPoint 1 - initialPoint 0]
  ext i
  fin_cases i <;>
    norm_num [hessian, Matrix.mulVec, dotProduct, Fin.sum_univ_two, initialPoint, EuclideanSpace.equiv]

/-- The inverse-matrix Newton direction at `(-2, 4)` equals `(3, -3)`. -/
theorem matrixDirection_eq :
    Newton.matrixDirection
        objective
        initialPoint
        (fun _ ↦ hessian) =
      initialNewtonDirection := by
  have hEq :
      initialNewtonDirection =
        Newton.matrixDirection
          objective
          initialPoint
          (fun _ ↦ hessian) := by
    exact
      (Newton.isMatrixDirectionAt_iff_eq_matrixDirection
          objective
          initialPoint
          (fun _ ↦ hessian)
          hessian_posDef.isUnit
          initialNewtonDirection).mp
        initialNewtonDirection_solves
  simpa using hEq.symm

/-- The Newton update from `(-2, 4)` reaches the minimizer `(1, 1)` in one step. -/
theorem newton_update :
    Newton.matrixUpdate
        objective
        initialPoint
        (fun _ ↦ hessian) =
      minimizer := by
  -- Replace the Newton update by `x + s` and use the explicit reported Newton direction.
  rw [Newton.matrixUpdate_eq_add_direction, matrixDirection_eq]
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_add]
  change ![(-2 : ℝ), 4] + ![(3 : ℝ), -3] = ![(1 : ℝ), 1]
  ext i
  fin_cases i <;> norm_num

end ReasLib.Optimization.CoupledQuadratic
