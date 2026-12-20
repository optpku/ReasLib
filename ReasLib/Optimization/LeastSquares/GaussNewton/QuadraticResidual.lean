/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.LeastSquares.NormalEquation
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gauss–Newton for a scalar quadratic residual

The residual map `x ↦ (x + 1, λ x² + x - 1)` gives a one-dimensional
least-squares problem. Its Jacobian yields the strictly positive scalar normal
matrix `1 + (2 λ x + 1)²`. The explicit rational update solves the normal
equation, so iterating it produces a Gauss–Newton orbit. When `λ = 0`, the
update sends every starting point to zero in one step.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 7.
-/

@[expose] public section

open scoped Topology

noncomputable section

namespace GaussNewton.QuadraticResidual

/-- Embed a real scalar as the sole coordinate of a one-dimensional Euclidean point. -/
def point (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 <| ![x]

/-- The residual map has coordinates `x₀ + 1` and `λ x₀² + x₀ - 1`, where `x₀` is the sole
coordinate of the input. -/
def residual (lam : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  let x0 := EuclideanSpace.equiv (Fin 1) ℝ x 0
  WithLp.toLp 2 <| ![x0 + 1, lam * x0 ^ (2 : ℕ) + x0 - 1]

/-- Evaluate the residual at the singleton point with coordinate `x`. -/
abbrev residualVector (lam : ℝ) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  residual lam (point x)

/-- The first residual coordinate is `x + 1`. -/
theorem residualVector_apply_zero (lam x : ℝ) :
    EuclideanSpace.equiv (Fin 2) ℝ (residualVector lam x) 0 = x + 1 := by
  simp [residualVector, residual, point]

/-- The second residual coordinate is `λ x² + x - 1`. -/
theorem residualVector_apply_one (lam x : ℝ) :
    EuclideanSpace.equiv (Fin 2) ℝ (residualVector lam x) 1 = lam * x ^ (2 : ℕ) + x - 1 := by
  simp [residualVector, residual, point]

/-- The unnormalized sum-of-squares objective is `(x + 1)^2 + (λ x^2 + x - 1)^2`. -/
def objective (lam x : ℝ) : ℝ :=
  (x + 1) ^ (2 : ℕ) + (lam * x ^ (2 : ℕ) + x - 1) ^ (2 : ℕ)

/-- The objective is the squared residual norm. -/
theorem objective_eq_norm_sq (lam x : ℝ) :
    objective lam x = ‖residualVector lam x‖ ^ (2 : ℕ) := by
  -- Expand the squared norm into the two residual coordinates and match the explicit formula.
  calc
    objective lam x
        = (residualVector lam x).ofLp 0 ^ (2 : ℕ) +
            (residualVector lam x).ofLp 1 ^ (2 : ℕ) := by
            simp [objective, residualVector, residual, point]
    _ = ‖residualVector lam x‖ ^ (2 : ℕ) := by
      simpa using (EuclideanSpace.real_norm_sq_eq (residualVector lam x)).symm

/-- The normalized nonlinear least-squares objective at the singleton point equals half the
unnormalized polynomial objective. -/
theorem nonlinearLeastSquaresObjective_eq_half (lam x : ℝ) :
    nonlinearLeastSquaresObjective (residual lam) (point x) =
      ((1 : ℝ) / 2) * objective lam x := by
  rw [nonlinearLeastSquaresObjective_eq_half_norm_sq, objective_eq_norm_sq]

/-- The Gauss–Newton self-map updates the sole coordinate `x₀` to `(2 λ² x₀³ + λ x₀² + 2 λ x₀) /
(1 + (2 λ x₀ + 1)^2)`. -/
def update (lam : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  let x0 := EuclideanSpace.equiv (Fin 1) ℝ x 0
  point <|
    (2 * lam ^ (2 : ℕ) * x0 ^ (3 : ℕ) + lam * x0 ^ (2 : ℕ) + 2 * lam * x0) /
      (1 + (2 * lam * x0 + 1) ^ (2 : ℕ))

/-- The Fréchet derivative of the residual is the Euclidean linear map with column `[1, 2 λ x₀ +
1]ᵀ`, where `x₀` is the sole coordinate of the base point. -/
private theorem residual_hasFDerivAt (lam : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (residual lam)
      ((Matrix.toEuclideanLin
        !![(1 : ℝ); (2 * lam * EuclideanSpace.equiv (Fin 1) ℝ x 0 + 1)]).toContinuousLinearMap) x := by
  let D : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.toEuclideanLin
      !![(1 : ℝ); (2 * lam * EuclideanSpace.equiv (Fin 1) ℝ x 0 + 1)]).toContinuousLinearMap
  let iso : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  let rho : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun y ↦
    ![EuclideanSpace.equiv (Fin 1) ℝ y 0 + 1,
      lam * (EuclideanSpace.equiv (Fin 1) ℝ y 0) ^ (2 : ℕ) + EuclideanSpace.equiv (Fin 1) ℝ y 0 - 1]
  let coord0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hproj0 :
      (ContinuousLinearMap.proj 0).comp ((iso : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ)).comp D) =
        coord0 := by
    -- The first residual coordinate has derivative `v ↦ v 0`.
    ext v
    have hv0 : Matrix.vecHead v.ofLp = v.ofLp 0 := rfl
    simp [D, iso, coord0, Matrix.toEuclideanLin, Matrix.toLpLin_apply, hv0]
  have hproj1 :
      (ContinuousLinearMap.proj 1).comp ((iso : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ)).comp D) =
        (2 * lam * EuclideanSpace.equiv (Fin 1) ℝ x 0 + 1) • coord0 := by
    -- The second residual coordinate has derivative `v ↦ (2 λ x + 1) v 0`.
    ext v
    have hv0 : Matrix.vecHead v.ofLp = v.ofLp 0 := rfl
    simp [D, iso, coord0, Matrix.toEuclideanLin, Matrix.toLpLin_apply, hv0]
  have hy0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.equiv (Fin 1) ℝ y 0) coord0 x := by
    -- The unique point coordinate is the canonical `PiLp` projection.
    simpa [coord0] using
      (PiLp.hasFDerivAt_apply (p := 2) (𝕜 := ℝ) (E := fun _ : Fin 1 ↦ ℝ) x 0)
  have hsq :
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ (EuclideanSpace.equiv (Fin 1) ℝ y 0) ^ (2 : ℕ))
        ((2 * EuclideanSpace.equiv (Fin 1) ℝ x 0) • coord0) x := by
    -- Differentiate the product `x₀ * x₀`.
    have hsqMul :=
      (hy0.mul hy0 :
        HasFDerivAt
          ((fun y : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.equiv (Fin 1) ℝ y 0) *
            fun y : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.equiv (Fin 1) ℝ y 0)
          (EuclideanSpace.equiv (Fin 1) ℝ x 0 • coord0 + EuclideanSpace.equiv (Fin 1) ℝ x 0 • coord0) x)
    have hsum :
        ((2 * EuclideanSpace.equiv (Fin 1) ℝ x 0) • coord0) =
          EuclideanSpace.equiv (Fin 1) ℝ x 0 • coord0 + EuclideanSpace.equiv (Fin 1) ℝ x 0 • coord0 := by
      rw [mul_smul, two_smul]
    have hsq'' :
        HasFDerivAt
          ((fun y : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.equiv (Fin 1) ℝ y 0) *
            fun y : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.equiv (Fin 1) ℝ y 0)
          ((2 * EuclideanSpace.equiv (Fin 1) ℝ x 0) • coord0) x :=
      hsqMul.congr_fderiv hsum.symm
    have hsq''' :
        HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.equiv (Fin 1) ℝ y 0 * EuclideanSpace.equiv (Fin 1) ℝ y 0)
          ((2 * EuclideanSpace.equiv (Fin 1) ℝ x 0) • coord0) x := by
      refine hsq''.congr_of_eventuallyEq ?_
      filter_upwards with y
      rfl
    simpa [pow_two] using hsq'''
  have hquad :
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ lam * (EuclideanSpace.equiv (Fin 1) ℝ y 0) ^ (2 : ℕ))
        ((2 * lam * EuclideanSpace.equiv (Fin 1) ℝ x 0) • coord0) x := by
    -- Multiply the squared coordinate by the constant parameter `λ`.
    simpa [mul_smul, mul_assoc, mul_left_comm, mul_comm] using
      hsq.const_mul lam
  have hrho :
      HasFDerivAt rho ((iso : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ)).comp D) x := by
    -- Differentiate the two residual coordinates separately in the `PiLp` coordinates.
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · simpa [rho, hproj0, add_comm] using hy0.const_add (1 : ℝ)
    · convert (hquad.add hy0).sub_const (1 : ℝ) using 1
      · simp [rho, add_comm, sub_eq_add_neg]
      · ext v
        simp [hproj1, add_smul]
  -- Transfer the coordinate derivative back across the Euclidean-space equivalence.
  exact (iso.comp_hasFDerivAt_iff (f := residual lam) (x := x) (f' := D)).mp <|
    by simpa [residual, rho, iso, D] using hrho

/-- Applying the canonical Jacobian matrix is the same as applying the Fréchet derivative of the
residual map. -/
private theorem jacobian_apply_eq_fderiv
    (lam : ℝ) (x v : EuclideanSpace ℝ (Fin 1)) :
    Matrix.toEuclideanLin (residualJacobianMatrix (residual lam) x) v =
      fderiv ℝ (residual lam) x v := by
  have hToLin :
      Matrix.toLin
          (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
          (residualJacobianMatrix (residual lam) x) v =
        (fderiv ℝ (residual lam) x).toLinearMap v := by
    -- Reconstruct the derivative map from its matrix in the standard Euclidean bases.
    exact
      congrArg
        (fun L : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) ↦ L v)
        (Matrix.toLin_toMatrix
          (v₁ := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis)
          (v₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
          ((fderiv ℝ (residual lam) x).toLinearMap))
  exact hToLin

/-- The residual Jacobian is the column `[1, 2 λ x₀ + 1]ᵀ`, where `x₀` is the sole coordinate of
the base point. -/
theorem jacobian_eq (lam : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    residualJacobianMatrix (residual lam) x =
      !![(1 : ℝ); (2 * lam * EuclideanSpace.equiv (Fin 1) ℝ x 0 + 1)] := by
  let D : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.toEuclideanLin
      !![(1 : ℝ); (2 * lam * EuclideanSpace.equiv (Fin 1) ℝ x 0 + 1)]).toContinuousLinearMap
  -- Compare both Jacobian matrices through their Euclidean linear actions.
  apply Matrix.toEuclideanLin.injective
  ext v i
  have hcalc :
      Matrix.toEuclideanLin (residualJacobianMatrix (residual lam) x) v =
        (Matrix.toEuclideanLin !![(1 : ℝ); (2 * lam * EuclideanSpace.equiv (Fin 1) ℝ x 0 + 1)]) v := by
    calc
      Matrix.toEuclideanLin (residualJacobianMatrix (residual lam) x) v
          = fderiv ℝ (residual lam) x v := by
              simpa using jacobian_apply_eq_fderiv lam x v
      _ = D v := by
            rw [(residual_hasFDerivAt lam x).fderiv]
      _ = (Matrix.toEuclideanLin !![(1 : ℝ); (2 * lam * EuclideanSpace.equiv (Fin 1) ℝ x 0 + 1)]) v := by
            rfl
  exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) hcalc

/-- The scalar denominator in the Gauss-Newton update is strictly positive. -/
theorem denominator_pos (lam x : ℝ) :
    0 < 1 + (2 * lam * x + 1) ^ (2 : ℕ) := by
  -- The denominator is `1` plus a square, so positivity is immediate.
  positivity

/-- The scalar denominator in the Gauss-Newton update is nonzero. -/
theorem denominator_ne (lam x : ℝ) :
    1 + (2 * lam * x + 1) ^ (2 : ℕ) ≠ 0 :=
  ne_of_gt (denominator_pos lam x)

/-- `leastSquaresGradient` is the coordinate vector `WithLp.toLp 2 (((J(x))ᵀ).mulVec r(x).ofLp)`. -/
private theorem leastSquaresGradient_eq_coordinate
    (r : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 1)) :
    leastSquaresGradient r x =
      WithLp.toLp 2 ((Matrix.transpose (residualJacobianMatrix r x)).mulVec (r x).ofLp) := by
  -- Unpack the Euclidean matrix action into the concrete `mulVec` formula.
  exact Matrix.toLpLin_apply 2 2 (Matrix.transpose (residualJacobianMatrix r x)) (r x)

/-- The Gauss-Newton normal equation is equivalent to the coordinate `mulVec` identity in the one-
dimensional ambient space. -/
private theorem solvesNormalEquation_iff_coordinate
    (r : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
    (xk xNext : EuclideanSpace ℝ (Fin 1)) :
    solvesGaussNewtonNormalEquation r xk xNext ↔
      (gaussNewtonNormalMatrix r xk).mulVec (xNext - xk).ofLp =
        -(leastSquaresGradient r xk).ofLp := by
  -- Transport the point-valued normal equation through `WithLp.ofLp`.
  rw [solvesGaussNewtonNormalEquation_iff]
  change Matrix.toLpLin 2 2 _ _ = _ ↔ _
  constructor
  · intro h
    simpa only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, WithLp.ofLp_neg] using
      congrArg WithLp.ofLp h
  · intro h
    apply WithLp.ofLp_injective 2
    simpa only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, WithLp.ofLp_neg] using h

/-- The explicit point update satisfies the Gauss–Newton normal equation for the increment from
the current point to its update. -/
theorem update_solvesNormalEquation (lam : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    solvesGaussNewtonNormalEquation (residual lam) x
      (update lam x) := by
  let x0 : ℝ := EuclideanSpace.equiv (Fin 1) ℝ x 0
  have hJ :
      residualJacobianMatrix (residual lam) x =
        !![(1 : ℝ); (2 * lam * x0 + 1)] := by
    -- Rewrite the Jacobian into the explicit column matrix from the derivative computation.
    simpa [x0] using jacobian_eq lam x
  have hgrad :
      leastSquaresGradient (residual lam) x =
        WithLp.toLp 2
          ![2 * lam ^ (2 : ℕ) * x0 ^ (3 : ℕ) + 3 * lam * x0 ^ (2 : ℕ) + (2 - 2 * lam) * x0] := by
    -- Multiply `J(x)ᵀ` by the explicit residual vector to recover the scalar gradient formula.
    rw [leastSquaresGradient_eq_coordinate, hJ]
    ext i
    fin_cases i
    simp [x0, residual, Matrix.mulVec]
    ring
  have hstep :
      (update lam x - x).ofLp =
        ![(-2 * lam ^ (2 : ℕ) * x0 ^ (3 : ℕ) - 3 * lam * x0 ^ (2 : ℕ) +
            (2 * lam - 2) * x0) /
          (1 + (2 * lam * x0 + 1) ^ (2 : ℕ))] := by
    -- The explicit update formula yields the scalar step `x_{k+1} - x_k`.
    ext i
    fin_cases i
    simp [x0, update, point]
    field_simp [denominator_ne lam x0]
    ring_nf
  have hA :
      gaussNewtonNormalMatrix (residual lam) x =
        !![(1 + (2 * lam * x0 + 1) ^ (2 : ℕ) : ℝ)] := by
    -- The `1 × 1` normal matrix is the scalar Gram product `1 + (2 λ x + 1)^2`.
    rw [gaussNewtonNormalMatrix_eq, hJ]
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two, pow_two]
  -- Verify the normal equation in `WithLp.ofLp` coordinates.
  rw [solvesNormalEquation_iff_coordinate, hstep, hgrad, hA]
  ext i
  fin_cases i
  simp [Matrix.mulVec]
  field_simp [denominator_ne lam x0]
  ring_nf

/-- Read the sole coordinate of the Gauss–Newton update at the singleton point `x`. -/
abbrev step (lam x : ℝ) : ℝ :=
  EuclideanSpace.equiv (Fin 1) ℝ (update lam (point x)) 0

/-- The explicit update from the singleton point with coordinate `x` satisfies the Gauss–Newton
normal equation for the quadratic residual. -/
theorem update_point_solvesNormalEquation (lam x : ℝ) :
    solvesGaussNewtonNormalEquation (residual lam) (point x)
      (update lam (point x)) :=
  update_solvesNormalEquation lam (point x)

/-- The scalar Gauss–Newton step is `(2 λ² x³ + λ x² + 2 λ x) / (1 + (2 λ x + 1)^2)`. -/
theorem step_eq (lam x : ℝ) :
    step lam x =
      (2 * lam ^ (2 : ℕ) * x ^ (3 : ℕ) + lam * x ^ (2 : ℕ) + 2 * lam * x) /
        (1 + (2 * lam * x + 1) ^ (2 : ℕ)) := by
  simp [step, update, point]

/-- The point-level Gauss–Newton orbit from `x₀` iterates the point update starting at the
singleton embedding of `x₀`. -/
def pointOrbit (lam x0 : ℝ) : ℕ → EuclideanSpace ℝ (Fin 1) :=
  fun n ↦ ((update lam)^[n]) (point x0)

/-- Every consecutive pair of point iterates satisfies the Gauss–Newton normal equation for the
quadratic residual. -/
theorem pointOrbit_solvesNormalEquation
    (lam x0 : ℝ) (n : ℕ) :
    solvesGaussNewtonNormalEquation (residual lam)
      (pointOrbit lam x0 n)
      (pointOrbit lam x0 (n + 1)) := by
  -- Each orbit step is exactly one application of the point-level Gauss-Newton map.
  simpa [pointOrbit, Function.iterate_succ_apply'] using
    update_solvesNormalEquation lam (pointOrbit lam x0 n)

/-- The scalar Gauss-Newton orbit is the coordinate view of the canonical point-level orbit. -/
abbrev orbit (lam x0 : ℝ) : ℕ → ℝ :=
  fun n ↦ EuclideanSpace.equiv (Fin 1) ℝ (pointOrbit lam x0 n) 0

/-- Every point in the one-dimensional ambient space is recovered from its unique scalar
coordinate. -/
theorem point_coord_zero (x : EuclideanSpace ℝ (Fin 1)) :
    point (EuclideanSpace.equiv (Fin 1) ℝ x 0) = x := by
  -- The ambient space is one-dimensional, so equality is determined by the unique coordinate.
  ext i
  fin_cases i
  simp [point]

/-- The scalar orbit satisfies the one-step recurrence. -/
theorem orbit_succ (lam x0 : ℝ) (n : ℕ) :
    orbit lam x0 (n + 1) =
      step lam (orbit lam x0 n) := by
  -- Rewrite the next point-iterate as one application of the Gauss-Newton map.
  rw [orbit, pointOrbit, step,
    Function.iterate_succ_apply']
  let y : EuclideanSpace ℝ (Fin 1) := ((update lam)^[n]) (point x0)
  change EuclideanSpace.equiv (Fin 1) ℝ (update lam y) 0 =
    EuclideanSpace.equiv (Fin 1) ℝ (update lam
      (point (EuclideanSpace.equiv (Fin 1) ℝ y 0))) 0
  have hy : point (EuclideanSpace.equiv (Fin 1) ℝ y 0) = y := point_coord_zero y
  -- Replace the intermediate point by `point` of its unique scalar coordinate.
  simpa [y] using congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.equiv (Fin 1) ℝ
    (update lam z) 0) hy.symm

/-- The scalar orbit is exactly the iteration of the scalar Gauss-Newton step map. -/
theorem orbit_eq_iterate_step (lam x0 : ℝ) (n : ℕ) :
    orbit lam x0 n = ((step lam)^[n]) x0 := by
  induction n with
  | zero =>
      -- The zeroth orbit element is the initial scalar iterate.
      simp [orbit, pointOrbit, point]
  | succ n ih =>
      -- One orbit step matches one application of the scalar step map.
      rw [orbit_succ, ih, Function.iterate_succ_apply']

/-- When `λ = 0`, the Gauss-Newton step map sends every starting value to the minimizer `x* = 0`
in one step. -/
theorem step_zero_param (x : ℝ) :
    step 0 x = 0 := by
  -- Setting `λ = 0` annihilates the explicit numerator.
  rw [step_eq]
  ring_nf

end GaussNewton.QuadraticResidual

end
