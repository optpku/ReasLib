/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.InnerProductSpace.OrientationPath
import Mathlib.Basic.Sign.Basic
import Mathlib.Topology.Path

set_option autoImplicit false
noncomputable section
open InnerProductSpace Module
namespace DifferentialGeometry.LocalDegree
variable {n : ℕ}

def orthogonalReduction
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  A.toContinuousLinearMap.orthogonalFactor (EuclideanSpace.basisFun (Fin n) ℝ)

def orthogonalReductionPath
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Path A.toContinuousLinearMap
      (orthogonalReduction A).toContinuousLinearEquiv.toContinuousLinearMap :=
  A.toContinuousLinearMap.orthogonalFactorPath (EuclideanSpace.basisFun (Fin n) ℝ)

theorem orthogonalReductionPath_apply
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (t : unitInterval) (x : EuclideanSpace ℝ (Fin n)) :
    orthogonalReductionPath A t x =
      (1 - (t : ℝ)) • A x + (t : ℝ) • orthogonalReduction A x := rfl

theorem orthogonalReductionPath_det_ne_zero
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (t : unitInterval) :
    LinearMap.det (orthogonalReductionPath A t).toLinearMap ≠ 0 := by
  exact A.toContinuousLinearMap.det_orthogonalFactorPath_ne_zero
    (EuclideanSpace.basisFun (Fin n) ℝ) A.toLinearEquiv.isUnit_det'.ne_zero t

theorem orthogonalReductionPath_det_sign
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (t : unitInterval) :
    SignType.sign (LinearMap.det (orthogonalReductionPath A t).toLinearMap) =
      SignType.sign (LinearMap.det A.toLinearMap) := by
  exact A.toContinuousLinearMap.sign_det_orthogonalFactorPath
    (EuclideanSpace.basisFun (Fin n) ℝ) A.toLinearEquiv.isUnit_det'.ne_zero t

theorem orthogonalReduction_det_sign
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    SignType.sign (LinearMap.det (orthogonalReduction A).toLinearMap) =
      SignType.sign (LinearMap.det A.toLinearMap) := by
  simpa only [Path.target] using! orthogonalReductionPath_det_sign A 1

def orthogonalReductionPathEquiv
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (t : unitInterval) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (orthogonalReductionPath A t).toContinuousLinearEquivOfDetNeZero
    (orthogonalReductionPath_det_ne_zero A t)


@[simp]
theorem orthogonalReductionPathEquiv_apply
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (t : unitInterval) (x : EuclideanSpace ℝ (Fin n)) :
    orthogonalReductionPathEquiv A t x = orthogonalReductionPath A t x := rfl


theorem orthogonalReductionPath_bijective
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (t : unitInterval) :
    Function.Bijective (orthogonalReductionPath A t) :=
  (orthogonalReductionPathEquiv A t).bijective


theorem orthogonalReductionPath_nonzero
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (t : unitInterval)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    orthogonalReductionPath A t x ≠ 0 :=
  mt (orthogonalReductionPathEquiv A t).map_eq_zero_iff.mp hx

end DifferentialGeometry.LocalDegree
