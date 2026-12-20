/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.CoordinatewiseMaxSmoothing

/-!
# Smoothing a maximum of affine functions

For a matrix `A` and an offset `b`, the maximum of the coordinates
of `A x + b` is approximated from below by shifted log-sum-exp.
For a positive smoothing parameter `μ` and `m > 0` affine terms,
the uniform error is at most `μ * log m` and the gradient Lipschitz
constant is bounded by `‖A‖² / μ`, using the Euclidean operator norm.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

namespace ReasLib.Analysis.Convex.PiecewiseAffineMaxSmoothing

open scoped BigOperators
open WithLp (ofLp)
open ReasLib.Analysis.Convex.CoordinatewiseMaxSmoothing

noncomputable section

variable {m n : ℕ}

-- Local declaration justification (source-local notation): abbreviates the fixed Euclidean domain throughout this module.
local notation "E" => EuclideanSpace ℝ (Fin n)
-- Local declaration justification (source-local notation): abbreviates the fixed Euclidean codomain throughout this module.
local notation "F" => EuclideanSpace ℝ (Fin m)

/-- The piecewise affine maximum `x ↦ max_i ((A x)_i + b_i)` associated to a
matrix `A` and offset vector `b`. -/
def piecewise_affine_max (A : Matrix (Fin m) (Fin n) ℝ) (b : F) : E → ℝ :=
  fun x ↦ coordinatewiseMax (Matrix.toEuclideanLin A x + b).ofLp

/-- Evaluating the piecewise affine maximum at `x` gives
`max_i ((A x)_i + b_i)`. -/
@[simp] theorem piecewise_affine_max_apply
    (A : Matrix (Fin m) (Fin n) ℝ) (b : F) (x : E) :
    piecewise_affine_max A b x =
      coordinatewiseMax (fun i ↦ Matrix.mulVec A (ofLp x) i + ofLp b i) := by
  refine congrArg coordinatewiseMax ?_
  ext i
  simp

/-- The shifted log-sum-exp smoothing of the piecewise affine maximum. -/
def piecewise_affine_max_smoothing
    (A : Matrix (Fin m) (Fin n) ℝ) (b : F) (μ : PosReal) : E → ℝ :=
  fun x ↦ shifted_log_sum_exp_smoothing μ (Matrix.toEuclideanLin A x + b)

/-- Evaluating the smoothing gives the explicit shifted log-sum-exp formula. -/
@[simp] theorem piecewise_affine_max_smoothing_apply
    (A : Matrix (Fin m) (Fin n) ℝ) (b : F) (μ : PosReal) (x : E) :
    piecewise_affine_max_smoothing A b μ x =
      (μ : ℝ) *
          Real.log
            (∑ i : Fin m, Real.exp (((Matrix.mulVec A (ofLp x) i + ofLp b i) / (μ : ℝ)))) -
        (μ : ℝ) * Real.log (m : ℝ) := by
  rw [piecewise_affine_max_smoothing]
  exact shifted_log_sum_exp_smoothing_apply μ (Matrix.toEuclideanLin A x + b)

/-- The shifted log-sum-exp smoothing is a smooth approximation of the
piecewise affine maximum with squared operator norm and error `log m`. -/
theorem piecewise_affine_max_smoothing_is_smooth_approximation
    (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ) (b : F) (μ : PosReal) :
    IsSmoothApproximationNonneg
      (piecewise_affine_max A b)
      (piecewise_affine_max_smoothing A b μ)
      (‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖₊ ^ (2 : ℕ))
      (log_cardinality_nonneg hm)
      μ := by
  simpa only [piecewise_affine_max, piecewise_affine_max_smoothing, one_mul] using!
    IsSmoothApproximationNonneg.precompose_linearMap_add
      (coordinatewise_max_shifted_log_sum_exp_is_smooth_approximation_nonneg hm μ)
      (Matrix.toEuclideanLin A).toContinuousLinearMap b

end
end ReasLib.Analysis.Convex.PiecewiseAffineMaxSmoothing
