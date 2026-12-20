/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.Covariance

/-!
# Coordinate covariance matrices

The square covariance matrix and rectangular cross-covariance matrix of real random vectors
are defined entrywise by centered scalar covariance under a given measure.
-/

public section

noncomputable section

open scoped ProbabilityTheory

namespace ProbabilityTheory

universe u v w

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {n : Type v}
variable {m : Type w}

/-- The centered covariance matrix of a real random vector indexed by an arbitrary type `n`,
with entries
`cov[fun ω ↦ X ω i, fun ω ↦ X ω j; μ]`. -/
@[expose]
def covarianceMatrix (μ : MeasureTheory.Measure Ω) (X : Ω → EuclideanSpace ℝ n) :
    Matrix n n ℝ :=
  fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; μ]

/-- The entries of `covarianceMatrix μ X` are the coordinatewise centered covariances of `X`. -/
theorem covarianceMatrix_apply {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n}
    (i j : n) :
    covarianceMatrix μ X i j = cov[fun ω ↦ X ω i, fun ω ↦ X ω j; μ] := by
  simp [covarianceMatrix]

/-- The centered cross-covariance matrix of real random vectors `X` and `Z` indexed by
arbitrary types `n` and `m`, respectively, with entries
`cov[fun ω ↦ X ω i, fun ω ↦ Z ω j; μ]`. -/
@[expose]
def crossCovarianceMatrix (μ : MeasureTheory.Measure Ω) (X : Ω → EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) : Matrix n m ℝ :=
  fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ Z ω j; μ]

/-- The entries of `crossCovarianceMatrix μ X Z` are the coordinatewise centered covariances of
`X` against `Z`. -/
theorem crossCovarianceMatrix_apply {μ : MeasureTheory.Measure Ω}
    {X : Ω → EuclideanSpace ℝ n} {Z : Ω → EuclideanSpace ℝ m} (i : n) (j : m) :
    crossCovarianceMatrix μ X Z i j = cov[fun ω ↦ X ω i, fun ω ↦ Z ω j; μ] := by
  simp [crossCovarianceMatrix]

end

end ProbabilityTheory
