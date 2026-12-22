/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.BFGS.InverseUpdate.Compact
public import ReasLib.Optimization.DFP.InverseUpdate.ColumnFormula
public import ReasLib.Optimization.QuasiNewton.Secant

/-!
# Secant, symmetry, and definiteness laws for inverse DFP and BFGS

The inverse DFP and BFGS updates satisfy the secant equation
`H₊ y = s` under their respective nonzero denominator conditions.
Both updates preserve symmetry. If the initial inverse Hessian
approximation is positive definite and `sᵀ y > 0`, the updated
approximation is positive definite as well.
-/

public section

variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

/-- Helper for Chapter05 Definition 5.2-extra-1: the DFP inverse update satisfies the inverse
secant equation whenever its two source denominators are nonzero. -/
theorem dfpInverseUpdate_mulVec
    (H : MatrixN) (s y : Point) (hsy : dotProduct s y ≠ 0)
    (hyHy : dotProduct y (H.mulVec y) ≠ 0) :
    (dfpInverseUpdate H s y).mulVec y = s := by
  have hsTerm :
      ((dotProduct s y)⁻¹ • Matrix.vecMulVec s s).mulVec y = s := by
    ext i
    simp [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hsy]
  have hyTerm :
      ((dotProduct y (H.mulVec y))⁻¹ •
          Matrix.vecMulVec (H.mulVec y) (H.mulVec y)).mulVec y =
        H.mulVec y := by
    ext i
    simp [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_comm, hyHy]
  -- Expand the DFP matrix and evaluate each rank-one term on the secant vector `y`.
  calc
    (dfpInverseUpdate H s y).mulVec y
        = H.mulVec y
            + ((dotProduct s y)⁻¹ • Matrix.vecMulVec s s).mulVec y
            - ((dotProduct y (H.mulVec y))⁻¹ •
                Matrix.vecMulVec (H.mulVec y) (H.mulVec y)).mulVec y := by
              simp [dfpInverseUpdate, sub_eq_add_neg, Matrix.add_mulVec, Matrix.neg_mulVec]
    _ = H.mulVec y + s - H.mulVec y := by
          rw [hsTerm, hyTerm]
    _ = s := by
          abel

/-- The canonical DFP inverse-Hessian update satisfies the
inverse-form quasi-Newton equation `Hₖ₊₁ y = s`. -/
theorem dfpInverseUpdate_satisfiesQuasiNewtonEquation
    (H : MatrixN) (s y : Point)
    (hsy : dotProduct s y ≠ 0) (hyHy : dotProduct y (H.mulVec y) ≠ 0) :
    satisfiesQuasiNewtonEquation (dfpInverseUpdate H s y).toEuclideanLin y s :=
  satisfiesQuasiNewtonEquation_toEuclideanLin_iff.mpr (dfpInverseUpdate_mulVec H s y hsy hyHy)

/-- If the current inverse-Hessian approximation `H` is symmetric,
then the canonical DFP inverse update is symmetric as well. -/
theorem dfpInverseUpdate_isSymm
    {H : MatrixN} (hH : H.IsSymm) (s y : Point) :
    (dfpInverseUpdate H s y).IsSymm := by
  rw [dfpInverseUpdate_eq_of_isSymm hH]
  exact Matrix.isHermitian_iff_isSymm.mp
    (Matrix.inverseDFPUpdate_isHermitian (Matrix.isHermitian_iff_isSymm.mpr hH) _ _)

/-- If `H` is positive definite and `dotProduct s y > 0`, then the
canonical DFP inverse-Hessian update is positive definite. -/
theorem dfpInverseUpdate_posDef_of_posDef_of_curvature
    (H : MatrixN) (hH : H.PosDef) (s y : Point) (hcurv : 0 < dotProduct s y) :
    (dfpInverseUpdate H s y).PosDef := by
  rw [dfpInverseUpdate_eq_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hH.isHermitian)]
  exact hH.inverseDFPUpdate hcurv

/-- The inverse-Hessian BFGS update satisfies the inverse-form
quasi-Newton equation `Hₖ₊₁ y = s`. -/
theorem bfgsInverseUpdate_satisfiesQuasiNewtonEquation
    (H : MatrixN) (s y : Point) (hsy : dotProduct s y ≠ 0) :
    satisfiesQuasiNewtonEquation (bfgsInverseUpdate H s y).toEuclideanLin y s := by
  rw [bfgsInverseUpdate_eq_inverseUpdate]
  apply BFGS.inverseUpdate_secant
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- If the current inverse-Hessian approximation `H` is symmetric,
then the inverse-Hessian BFGS update is symmetric as well. -/
theorem bfgsInverseUpdate_isSymm
    {H : MatrixN} (hH : H.IsSymm) (s y : Point) :
    (bfgsInverseUpdate H s y).IsSymm := by
  rw [bfgsInverseUpdate_eq_inverseUpdate]
  exact BFGS.inverseUpdate_isSymm H y s hH

/-- If `H` is positive definite and `dotProduct s y > 0`, then the
inverse-Hessian BFGS update is positive definite. -/
theorem bfgsInverseUpdate_posDef_of_posDef_of_curvature
    (H : MatrixN) (hH : H.PosDef) (s y : Point) (hcurv : 0 < dotProduct s y) :
    (bfgsInverseUpdate H s y).PosDef := by
  rw [bfgsInverseUpdate_eq_inverseUpdate]
  apply BFGS.inverseUpdate_posDef H y s hH
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
