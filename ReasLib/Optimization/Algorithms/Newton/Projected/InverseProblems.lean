/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.Newton.Projected
public import ReasLib.Optimization.Applications.Tikhonov.LeastSquares
public import ReasLib.Analysis.Calculus.LeastSquares
public import ReasLib.Probability.Likelihood.Poisson.Shifted

/-!
# Projected Newton iteration for inverse problems

The projected Newton recurrence is specialized to two quadratically
regularized inverse problems. Linear least squares uses the constant
Hessian `Kᵀ K + α I`. The shifted Poisson likelihood with clipped data
uses `Kᵀ D(f) K + α I`, where the diagonal curvature matrix `D(f)`
depends on the current iterate.

For each objective, the module characterizes valid iterate sequences by
the projected Newton relation for the stated Hessian family.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 9.
-/

public section

noncomputable section

namespace ProjectedNewton

/-- Validity of a projected Newton iterate sequence for quadratically regularized
linear least squares, with objective `‖Kf − d‖²/2 + (α/2)‖f‖²` and constant
Hessian matrix `Kᵀ K + α I`. -/
abbrev IsLeastSquaresIterateSequence
    (n : ℕ)
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℕ → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n))
    (α : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n))
    (s : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsIterateSequence P
    (K.regularizedLeastSquaresObjective d α)
    (Matrix.regularizedLeastSquaresHessian n K α) τ f₀ s

/-- A least-squares iterate sequence is valid exactly when it satisfies the
projected Newton relation for the regularized residual objective and the
constant matrix `Kᵀ K + α I`. -/
theorem isLeastSquaresIterateSequence_iff
    (n : ℕ)
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℕ → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n))
    (α : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n))
    (s : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsLeastSquaresIterateSequence n P τ K d α f₀ s ↔
      ProjectedNewton.IsIterateSequence P
        (K.regularizedLeastSquaresObjective d α)
        (Matrix.regularizedLeastSquaresHessian n K α) τ f₀ s := Iff.rfl

/-- Validity of a projected Newton iterate sequence for the shifted Poisson
likelihood with clipped data, variance shift `σ2`, and quadratic penalty
of weight `α`, using the point-dependent curvature matrix `Kᵀ D(f) K + α I`. -/
abbrev IsShiftedPoissonIterateSequence
    (n : ℕ)
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℕ → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n))
    (σ2 α : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n))
    (s : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsIterateSequence P
    (PoissonInverse.shiftedObjective n K d σ2 α)
    (PoissonInverse.shiftedHessianMatrix n K d σ2 α) τ f₀ s

/-- A shifted Poisson iterate sequence is valid exactly when it satisfies the
projected Newton relation for the shifted likelihood objective and the
matrix family `Kᵀ D(f) K + α I` with the shifted Poisson curvature diagonal. -/
theorem isShiftedPoissonIterateSequence_iff
    (n : ℕ)
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℕ → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n))
    (σ2 α : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n))
    (s : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsShiftedPoissonIterateSequence n P τ K d σ2 α f₀ s ↔
      ProjectedNewton.IsIterateSequence P
        (PoissonInverse.shiftedObjective n K d σ2 α)
        (PoissonInverse.shiftedHessianMatrix n K d σ2 α) τ f₀ s := Iff.rfl

end ProjectedNewton
