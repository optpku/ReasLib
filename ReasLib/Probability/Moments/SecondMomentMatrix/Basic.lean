/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Second-moment matrices

The second-moment matrix of a real random vector integrates the uncentered products of its
coordinates. Commutativity of the coordinate products gives transpose symmetry.
-/

public section

noncomputable section

namespace ProbabilityTheory

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {n : Type v}

/-- The autocorrelation matrix of a real random vector `X` with respect to `μ`. Its entries
are the uncentered coordinate second moments `∫ ω, X ω i * X ω j ∂μ`. -/
@[expose]
def secondMomentMatrix (μ : MeasureTheory.Measure Ω) (X : Ω → EuclideanSpace ℝ n) :
    Matrix n n ℝ :=
  fun i j ↦ ∫ ω, X ω i * X ω j ∂μ

/-- Entry `(i, j)` of the second moment matrix is the uncentered coordinate second moment
`∫ ω, X ω i * X ω j ∂μ`. -/
theorem secondMomentMatrix_apply
    {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n} (i j : n) :
    secondMomentMatrix μ X i j = ∫ ω, X ω i * X ω j ∂μ := by
  simp [secondMomentMatrix]

/-- Transposing the second moment matrix of a real random vector leaves it unchanged. -/
theorem secondMomentMatrix_transpose
    {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n} :
    Matrix.transpose (secondMomentMatrix μ X) = secondMomentMatrix μ X := by
  ext i j
  simp [secondMomentMatrix, mul_comm]

end ProbabilityTheory
