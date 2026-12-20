/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Second-moment matrices

The second-moment matrix of a real random vector integrates the uncentered products of its
coordinates. Commutativity of the coordinate products gives transpose symmetry.

The rectangular cross-correlation matrix integrates the uncentered coordinate products of two
real random vectors, and swapping the vectors transposes the matrix.
-/

public section

noncomputable section

namespace ProbabilityTheory

universe u v w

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

variable {m : Type w}

/-- The cross-correlation matrix of real random vectors `X` and `Z` with respect to `μ`.
Its rectangular array of entries consists of the uncentered coordinate product integrals
`∫ ω, X ω i * Z ω j ∂μ`. -/
@[expose]
def crossCorrelationMatrix (μ : MeasureTheory.Measure Ω) (X : Ω → EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) : Matrix n m ℝ :=
  fun i j ↦ ∫ ω, X ω i * Z ω j ∂μ

/-- Entry `(i, j)` of the cross-correlation matrix is `∫ ω, X ω i * Z ω j ∂μ`. -/
theorem crossCorrelationMatrix_apply
    {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n}
    {Z : Ω → EuclideanSpace ℝ m} (i : n) (j : m) :
    crossCorrelationMatrix μ X Z i j = ∫ ω, X ω i * Z ω j ∂μ := by
  simp [crossCorrelationMatrix]

/-- Swapping the two random vectors transposes their cross-correlation matrix. -/
theorem crossCorrelationMatrix_transpose
    {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n}
    {Z : Ω → EuclideanSpace ℝ m} :
    crossCorrelationMatrix μ Z X = Matrix.transpose (crossCorrelationMatrix μ X Z) := by
  ext i j
  simp [crossCorrelationMatrix, mul_comm]

/-- The cross-correlation matrix of a real random vector with itself is its second moment matrix. -/
theorem crossCorrelationMatrix_self
    {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n} :
    crossCorrelationMatrix μ X X = secondMomentMatrix μ X := by
  ext i j
  rw [crossCorrelationMatrix_apply, secondMomentMatrix_apply]

end ProbabilityTheory
