/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.TrustRegion.Subproblem
import Mathlib.Tactic.Ring

/-!
# Least-squares trust-region subproblems

For a residual vector `r` and Jacobian `J`, the Levenberg–Marquardt
trust-region model is half the squared norm of `J s + r`. Its quadratic
form has constant term `‖r‖² / 2`, gradient `Jᵀ r`, and Hessian
approximation `Jᵀ J`.

A step solves the resulting subproblem precisely when it lies in the
closed trust-region ball and minimizes the affine residual model there.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 7.
-/

@[expose] public section

open Matrix

noncomputable section

variable {m n : ℕ}

/-- The Gauss–Newton gradient `Jᵀ r` for a matrix `J` and a residual vector `r`. -/
def trustRegionLevenbergMarquardtGradient
    (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanLin Jᵀ r

/-- The Levenberg–Marquardt quadratic model is half the squared Euclidean norm of
the affine residual `J s + r` at the step `s`. -/
def trustRegionLevenbergMarquardtModel
    (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
    (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin J s + r‖ ^ 2

namespace TrustRegionSubproblem

/-- The least-squares trust-region subproblem of positive radius `Δ` has constant term
`(1 / 2) * ‖r‖²`, gradient `Jᵀ r`, and symmetric Hessian approximation `Jᵀ J`. -/
def ofLeastSquares
    (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
    (Δ : ℝ) (hΔ : 0 < Δ) : TrustRegionSubproblem n where
  fAtCenter := (1 / 2 : ℝ) * ‖r‖ ^ 2
  gradient := trustRegionLevenbergMarquardtGradient J r
  hessianApprox := Jᵀ * J
  hessianApprox_symm := by
    simpa only [Matrix.IsSymm, Matrix.transpose_transpose] using Matrix.transpose_mul Jᵀ J
  radius := Δ
  radius_pos := hΔ

/-- The least-squares trust-region subproblem's gradient has coordinates `Jᵀ r`. -/
theorem gradient_ofLeastSquares_ofLp
    (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m)) (Δ : ℝ) (hΔ : 0 < Δ) :
    (ofLeastSquares J r Δ hΔ).gradient.ofLp = Jᵀ.mulVec r.ofLp :=
  rfl

/-- At each step `s`, the quadratic model of the least-squares trust-region subproblem is
half the squared Euclidean norm of `J s + r`. -/
theorem quadraticModel_ofLeastSquares
    (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
    (Δ : ℝ) (hΔ : 0 < Δ) (s : EuclideanSpace ℝ (Fin n)) :
    (ofLeastSquares J r Δ hΔ).quadraticModel s = trustRegionLevenbergMarquardtModel J r s := by
  rw [TrustRegionSubproblem.quadraticModel_eq, trustRegionLevenbergMarquardtModel, norm_add_sq_real]
  change (1 / 2 : ℝ) * ‖r‖ ^ 2 + dotProduct (Jᵀ.mulVec r.ofLp) s.ofLp +
    (1 / 2 : ℝ) * dotProduct s.ofLp ((Jᵀ * J).mulVec s.ofLp) =
      (1 / 2 : ℝ) *
        (‖Matrix.toEuclideanLin J s‖ ^ 2 + 2 * inner ℝ (Matrix.toEuclideanLin J s) r + ‖r‖ ^ 2)
  have hcross : dotProduct (Jᵀ.mulVec r.ofLp) s.ofLp =
      inner ℝ (Matrix.toEuclideanLin J s) r := by
    rw [dotProduct_comm (Jᵀ.mulVec r.ofLp) s.ofLp, Matrix.dotProduct_transpose_mulVec]
    change dotProduct r.ofLp (Matrix.toEuclideanLin J s).ofLp =
      inner ℝ (Matrix.toEuclideanLin J s) r
    simp only [PiLp.inner_apply, dotProduct, Real.inner_apply, mul_comm]
  have hquad : dotProduct s.ofLp ((Jᵀ * J).mulVec s.ofLp) =
      ‖Matrix.toEuclideanLin J s‖ ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
    change dotProduct (Matrix.toEuclideanLin J s).ofLp (Matrix.toEuclideanLin J s).ofLp =
      ‖Matrix.toEuclideanLin J s‖ ^ 2
    simpa only [dotProduct, pow_two] using
      (EuclideanSpace.real_norm_sq_eq (Matrix.toEuclideanLin J s)).symm
  rw [hcross, hquad]
  ring

/-- A step solves the least-squares trust-region subproblem of radius `Δ > 0` exactly when
it lies in the closed ball of radius `Δ` and minimizes half the squared Euclidean norm
of the affine residual `J s + r` on that ball. -/
theorem isSolution_ofLeastSquares_iff
    (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m)) (Δ : ℝ) (hΔ : 0 < Δ) (sk : EuclideanSpace ℝ (Fin n)) :
    (ofLeastSquares J r Δ hΔ).IsSolution sk ↔
      sk ∈ Metric.closedBall 0 Δ ∧
        IsMinOn
          (fun s : EuclideanSpace ℝ (Fin n) ↦ ((1 : ℝ) / 2) * ‖Matrix.toEuclideanLin J s + r‖ ^ (2 : ℕ))
          (Metric.closedBall 0 Δ) sk := by
  -- Rewrite the owner solution predicate into feasibility plus a pointwise minimizer statement.
  rw [TrustRegionSubproblem.isSolution_iff_mem_feasibleSet_and_isMinOn,
    TrustRegionSubproblem.feasibleSet, isMinOn_iff, isMinOn_iff]
  constructor
  · rintro ⟨hsk, hmin⟩
    refine ⟨hsk, ?_⟩
    intro s hs
    -- Transport each comparison value through the model-identification lemma.
    simpa only [quadraticModel_ofLeastSquares, trustRegionLevenbergMarquardtModel] using hmin s hs
  · rintro ⟨hsk, hmin⟩
    refine ⟨hsk, ?_⟩
    intro s hs
    -- The reverse direction uses the same pointwise identification of the quadratic model.
    simpa only [quadraticModel_ofLeastSquares, trustRegionLevenbergMarquardtModel] using hmin s hs

end TrustRegionSubproblem
