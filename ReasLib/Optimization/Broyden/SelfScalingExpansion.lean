/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Broyden.SelfScaling
public import ReasLib.Optimization.Broyden.CorrectionDirection
import Mathlib.Tactic.Ring

/-!
# Coordinate formulas for self-scaling inverse updates

The correction direction subtracts the normalized action of the inverse
Hessian approximation on the gradient difference from the normalized
displacement. The module expands the self-scaling update in outer
products and relates this direction to the Broyden direction through
the square root of the metric curvature. With nonnegative metric
curvature, the resulting formula at unit scale recovers the inverse
Broyden family.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

@[expose] public section

open Matrix
noncomputable section
variable {n : ℕ}

/-- The correction vector
`(sᵀ y)⁻¹ • s - (yᵀ H y)⁻¹ • H y`
appearing in the inverse self-scaling variable-metric update. -/
def ssvmCorrectionVector (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Broyden.selfScalingCorrection H s y

/-- Unfolding formula for `ssvmCorrectionVector`. -/
theorem ssvmCorrectionVector_eq (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    ssvmCorrectionVector H s y =
      (dotProduct s y)⁻¹ • s - (dotProduct y (H.mulVec y))⁻¹ • Matrix.toEuclideanLin H y := rfl

/-- Coordinate evaluation of the normalized displacement residual. -/
@[simp] theorem Broyden.selfScalingCorrection_apply
    (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Broyden.selfScalingCorrection H s y i =
      (dotProduct s y)⁻¹ * s i - (dotProduct y (H.mulVec y))⁻¹ * H.mulVec y i := by
  rfl

/-- The inverse self-scaling variable-metric update
`Hₖ₊₁^(φ, γ) = γ • (Hₖ - (yᵀ Hₖ y)⁻¹ • (Hₖ y) (Hₖ y)ᵀ
  + φ * (yᵀ Hₖ y) • v vᵀ) + (sᵀ y)⁻¹ • s sᵀ`,
where `v = ssvmCorrectionVector H s y`. -/
def ssvmInverseUpdate
    (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) (φ γ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Broyden.selfScalingInverseUpdate H s y φ γ

/-- The SSVM owner is the self-scaled DFP update plus the rank-one correction built from
`ssvmCorrectionVector`. -/
theorem ssvmInverseUpdate_eq_dfpInverseUpdate_add
    (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) (φ γ : ℝ) :
    ssvmInverseUpdate H s y φ γ =
      γ •
          (dfpInverseUpdate H s y
            + (φ * dotProduct y (H.mulVec y)) •
                Matrix.vecMulVec (ssvmCorrectionVector H s y) (ssvmCorrectionVector H s y))
        + ((1 - γ) * (dotProduct s y)⁻¹) • Matrix.vecMulVec s s := rfl

/-- Expanding `ssvmInverseUpdate` recovers the textbook matrix formula. -/
theorem ssvmInverseUpdate_eq
    (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) (φ γ : ℝ) :
    ssvmInverseUpdate H s y φ γ =
      γ •
          (H
            - (dotProduct y (H.mulVec y))⁻¹ • Matrix.vecMulVec (H.mulVec y) (H.mulVec y)
            + (φ * dotProduct y (H.mulVec y)) •
                Matrix.vecMulVec (ssvmCorrectionVector H s y) (ssvmCorrectionVector H s y))
        + (dotProduct s y)⁻¹ • Matrix.vecMulVec s s := by
  ext i j
  simp [ssvmInverseUpdate, Broyden.selfScalingInverseUpdate, ssvmCorrectionVector, dfpInverseUpdate]
  ring

/-- The textbook square-root direction in `(5.5.19)` is exactly the earlier Chapter 5 Broyden
direction. -/
theorem broydenClassDirection_eq_sqrt_smul_ssvmCorrectionVector (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    broydenClassDirection H s y =
      Real.sqrt (dotProduct y (H.mulVec y)) • ssvmCorrectionVector H s y := by
  rfl

/-- Chapter05 Definition 5.5-extra-1: on the curvature domain
`0 ≤ dotProduct y (H.mulVec y)`, the canonical owner `ssvmInverseUpdate` can be written in the
book's source-facing form with the earlier Chapter 5 direction owner
`broydenClassDirection H s y`. -/
theorem ssvmInverseUpdate_eq_broydenClassDirection
    (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) (φ γ : ℝ)
    (hyHy : 0 ≤ dotProduct y (H.mulVec y)) :
    ssvmInverseUpdate H s y φ γ =
      γ •
          (H
            - (dotProduct y (H.mulVec y))⁻¹ • Matrix.vecMulVec (H.mulVec y) (H.mulVec y)
            + φ •
                Matrix.vecMulVec
                  (broydenClassDirection H s y)
                  (broydenClassDirection H s y))
        + (dotProduct s y)⁻¹ • Matrix.vecMulVec s s := by
  have hdirection :
      Matrix.vecMulVec
          (broydenClassDirection H s y)
          (broydenClassDirection H s y) =
        dotProduct y (H.mulVec y) •
          Matrix.vecMulVec (ssvmCorrectionVector H s y) (ssvmCorrectionVector H s y) := by
    ext i j
    have hsqrt :
        Real.sqrt (dotProduct y (H.mulVec y)) * Real.sqrt (dotProduct y (H.mulVec y)) =
          dotProduct y (H.mulVec y) := by
      simpa [pow_two] using Real.sq_sqrt hyHy
    simp only [Matrix.vecMulVec_apply, broydenClassDirection_eq_sqrt_smul_ssvmCorrectionVector]
    calc
      Real.sqrt (dotProduct y (H.mulVec y)) * (ssvmCorrectionVector H s y).ofLp i *
          (Real.sqrt (dotProduct y (H.mulVec y)) * (ssvmCorrectionVector H s y).ofLp j)
          =
        (Real.sqrt (dotProduct y (H.mulVec y)) * Real.sqrt (dotProduct y (H.mulVec y))) *
          ((ssvmCorrectionVector H s y).ofLp i * (ssvmCorrectionVector H s y).ofLp j) := by
            ring
      _ = dotProduct y (H.mulVec y) *
            ((ssvmCorrectionVector H s y).ofLp i * (ssvmCorrectionVector H s y).ofLp j) := by
            rw [hsqrt]
  rw [ssvmInverseUpdate_eq, hdirection]
  simp [smul_smul, mul_left_comm]

/-- Setting `γ = 1` in the canonical SSVM owner recovers the source-facing Broyden-class shape
with the earlier Chapter 5 direction owner `broydenClassDirection H s y`. -/
theorem ssvmInverseUpdate_one_eq_broydenClassDirection
    (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) (φ : ℝ)
    (hyHy : 0 ≤ dotProduct y (H.mulVec y)) :
    ssvmInverseUpdate H s y φ 1 =
      H
        + (dotProduct s y)⁻¹ • Matrix.vecMulVec s s
        - (dotProduct y (H.mulVec y))⁻¹ • Matrix.vecMulVec (H.mulVec y) (H.mulVec y)
        + φ •
            Matrix.vecMulVec
              (broydenClassDirection H s y)
              (broydenClassDirection H s y) := by
  rw [ssvmInverseUpdate_eq_broydenClassDirection H s y φ 1 hyHy]
  simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

end
