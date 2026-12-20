/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Broyden.Huang
public import ReasLib.Optimization.Broyden.CorrectionDirection
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Star.Real

/-!
# Positive definiteness of inverse Broyden updates

For a positive-definite inverse approximation and a nonnegative Broyden parameter,
positive secant curvature ensures the updated matrix is positive definite.
The scaled correction outer product is positive semidefinite, so it preserves
the positive definiteness of the inverse DFP update. When the secant pairing is
nonzero, the inverse secant equation also makes positive curvature necessary.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

public section

variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

/-- A nonnegative scaled Broyden correction is positive semidefinite. -/
theorem broydenClassDirectionOuter_posSemidef (H : MatrixN) (s y : Point)
    (φ : ℝ) (hφ : 0 ≤ φ) :
    (φ • Matrix.vecMulVec (broydenClassDirection H s y).ofLp
      (broydenClassDirection H s y).ofLp).PosSemidef := by
  have h := Matrix.posSemidef_vecMulVec_self_star (broydenClassDirection H s y).ofLp
  exact (by simpa using h : (Matrix.vecMulVec (broydenClassDirection H s y).ofLp
    (broydenClassDirection H s y).ofLp).PosSemidef).smul hφ

/-- A nonnegative Broyden parameter and positive curvature preserve positive definiteness. -/
theorem broydenClassInverseUpdate_posDef_of_nonnegativeParameter
    (H : MatrixN) (hH : H.PosDef) (s y : Point) (φ : ℝ) (hφ : 0 ≤ φ)
    (hcurv : 0 < dotProduct s y) : (Broyden.inverseUpdate H s y φ).PosDef := by
  have hy : y.ofLp ≠ 0 := by
    intro h
    have : dotProduct s y = 0 := by change dotProduct s.ofLp y.ofLp = 0; rw [h, dotProduct_zero]
    exact hcurv.ne' this
  have hyHy := hH.dotProduct_mulVec_pos hy
  have hform : Broyden.inverseUpdate H s y φ = dfpInverseUpdate H s y +
      φ • Matrix.vecMulVec (broydenClassDirection H s y).ofLp (broydenClassDirection H s y).ofLp := by
    rw [Broyden.inverseUpdate, bfgsInverseUpdate_eq_dfpInverseUpdate_add_broydenClassDirection
      H (Matrix.isHermitian_iff_isSymm.mp hH.isHermitian) s y hcurv.ne' hyHy]
    ext i j
    simp [sub_eq_add_neg]
    ring
  rw [hform]
  exact (dfpInverseUpdate_posDef_of_posDef_of_curvature H hH s y hcurv).add_posSemidef
    (broydenClassDirectionOuter_posSemidef H s y φ hφ)

/-- For a positive-definite input and nonzero secant pairing, a Broyden update with
nonnegative parameter is positive definite exactly when the curvature is positive. -/
theorem broydenClassInverseUpdate_posDef_iff (H : MatrixN) (hH : H.PosDef)
    (s y : Point) (φ : ℝ) (hφ : 0 ≤ φ) (hsy : dotProduct s y ≠ 0) :
    (Broyden.inverseUpdate H s y φ).PosDef ↔ 0 < dotProduct s y := by
  refine ⟨fun hnext => ?_, broydenClassInverseUpdate_posDef_of_nonnegativeParameter H hH s y φ hφ⟩
  have hy : y.ofLp ≠ 0 := by
    intro h
    apply hsy
    change dotProduct s.ofLp y.ofLp = 0
    rw [h, dotProduct_zero]
  have hyHy := (hH.dotProduct_mulVec_pos hy).ne'
  have hsec := satisfiesQuasiNewtonEquation_toEuclideanLin_iff.mp
    (Broyden.inverseUpdate_satisfiesSecant H s y φ hsy hyHy)
  have hquad := hnext.dotProduct_mulVec_pos hy
  rw [hsec, dotProduct_comm] at hquad
  exact hquad
