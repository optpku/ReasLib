/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Convex.RegularizedMax
public import ReasLib.Analysis.Seminorm.QuadraticDistance

/-!
# Quadratic smoothing of support functions

A rectangular matrix defines the dual pairing that sends `x` and `u` to the
inner product of `Ax` with `u`. With zero offsets and the origin-centered
Euclidean quadratic penalty, the regularized objective is the supremum of
`⟪Ax, u⟫ - μ ‖u‖² / 2` over the feasible set for `u`.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, Chapter 7.
-/

@[expose] public section

noncomputable section

open Matrix

variable {m n : ℕ}

/-- The continuous linear coupling of a real rectangular matrix `A` sends `x` to the
dual functional `u ↦ ⟪Ax, u⟫` on the Euclidean space indexed by the rows of `A`. -/
def supportFunctionSmoothingMap (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin m)) :=
  (innerSL ℝ).comp A.toEuclideanLin.toContinuousLinearMap

/-- The matrix coupling evaluated at `x` and `u` is the inner product of `Ax` with `u`. -/
private theorem supportFunctionSmoothingMap_apply
    (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    supportFunctionSmoothingMap A x u = inner ℝ (A.toEuclideanLin x) u := by
  simp [supportFunctionSmoothingMap, innerSL_apply_apply]

/-- With zero offsets and the origin-centered Euclidean prox term, the smoothed primal
objective at `x` is the supremum of `⟪Ax, u⟫ - μ (1 / 2) ‖u‖²` over `u ∈ Q₂`.
The identity holds for any feasible set `Q₂` and any real weight `μ`. -/
@[simp] theorem smoothedPrimalObjective_quadraticSupport_apply
    (Q₂ : Set (EuclideanSpace ℝ (Fin m))) (A : Matrix (Fin m) (Fin n) ℝ)
    (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    smoothedPrimalObjective (supportFunctionSmoothingMap A) Q₂ 0 0
        (quadraticDistanceTo (0 : EuclideanSpace ℝ (Fin m))) μ x =
      sSup ((fun u : EuclideanSpace ℝ (Fin m) ↦
        inner ℝ (A.toEuclideanLin x) u - μ * ((1 / 2 : ℝ) * ‖u‖ ^ (2 : ℕ))) '' Q₂) := by
  have h :
      smoothedPrimalObjectiveMaximand (supportFunctionSmoothingMap A) 0
          (quadraticDistanceTo (0 : EuclideanSpace ℝ (Fin m))) μ x =
        fun u ↦ inner ℝ (A.toEuclideanLin x) u - μ * ((1 / 2 : ℝ) * ‖u‖ ^ (2 : ℕ)) := by
    funext u
    simp only [smoothedPrimalObjectiveMaximand, Pi.zero_apply, sub_zero,
      supportFunctionSmoothingMap_apply, quadraticDistanceTo_apply]
  rw [smoothedPrimalObjective_apply, Pi.zero_apply, zero_add, h]
