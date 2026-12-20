/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.SR1

/-!
# Coordinate formulas for the symmetric rank-one update

For a Hessian approximation `B` and a secant pair `s, y`, the residual
is `y - B s`. The inverse Hessian formula swaps the roles of the secant
vectors, forming `r = s - H y` and adding `r rᵀ / (rᵀ y)` to `H`.
The coordinate definition uses Lean's total real inverse for the
denominator.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

@[expose] public noncomputable section
variable {n : ℕ}

/-- The SR1 residual vector `y - B.mulVec s` used in the Chapter 5 SR1 formulas. -/
def sr1Residual (B : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  y - Matrix.toEuclideanLin B s

/-- The Chapter 5 symmetric rank-one inverse-Hessian update
`H + (dotProduct (sr1Residual H y s) y)⁻¹ •
  Matrix.vecMulVec (sr1Residual H y s) (sr1Residual H y s)`. -/
def sr1Update (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  H + (dotProduct (sr1Residual H y s) y)⁻¹ •
    Matrix.vecMulVec (sr1Residual H y s) (sr1Residual H y s)
