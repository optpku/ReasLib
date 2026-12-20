/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Notation
public import ReasLib.Probability.Moments.CovarianceMatrix
public import ReasLib.Probability.SquaredError

/-!
# Affine estimation of random vectors

The admissible predictors of a random vector from a Euclidean observation are
square-integrable affine functions of that observation. A minimum-variance
linear estimator is an admissible predictor that minimizes the mean squared error.

`covarianceFormulaEstimator` applies the cross-covariance matrix times the inverse
observation covariance matrix to the centered observation, then adds the target
mean. The module rewrites this predictor as a matrix and offset and proves that
affine predictors of square-integrable observations are square-integrable.
-/

public section

noncomputable section

open scoped Matrix ProbabilityTheory

namespace ProbabilityTheory

universe u v w

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {n : Type v} [Fintype n]
variable {m : Type w} [Fintype m] [DecidableEq m]

/-- An affine estimator of `X` from `Z` with matrix part `A` and offset `b`. -/
@[expose]
def affineEstimator (A : Matrix n m ℝ) (b : EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) : Ω → EuclideanSpace ℝ n :=
  fun ω ↦ b + A.toEuclideanLin (Z ω)

omit [MeasurableSpace Ω] [Fintype n] in
/-- The defining formula for `affineEstimator`. -/
theorem affineEstimator_apply (A : Matrix n m ℝ) (b : EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) (ω : Ω) :
    affineEstimator A b Z ω = b + A.toEuclideanLin (Z ω) := rfl

/-- The admissible class of affine estimators of `Z` with finite second moment. -/
@[expose]
def minimumVarianceLinearAdmissibleSet (μ : MeasureTheory.Measure Ω)
    (Z : Ω → EuclideanSpace ℝ m) :
    Set (Ω → EuclideanSpace ℝ n) :=
  { Xhat | ∃ A : Matrix n m ℝ, ∃ b : EuclideanSpace ℝ n,
      Xhat = affineEstimator A b Z ∧ MeasureTheory.MemLp Xhat 2 μ }

/-- Membership in `minimumVarianceLinearAdmissibleSet` means being an affine estimator of `Z`
with finite second moment. -/
theorem mem_minimumVarianceLinearAdmissibleSet_iff (μ : MeasureTheory.Measure Ω)
    (Z : Ω → EuclideanSpace ℝ m) (Xhat : Ω → EuclideanSpace ℝ n) :
    Xhat ∈ minimumVarianceLinearAdmissibleSet μ Z ↔
      ∃ A : Matrix n m ℝ, ∃ b : EuclideanSpace ℝ n,
        Xhat = affineEstimator A b Z ∧ MeasureTheory.MemLp Xhat 2 μ := Iff.rfl

/-- A candidate estimator is minimum-variance linear when it is admissible and minimizes
`minimumVarianceLinearObjective μ X` on the admissible class. -/
structure IsMinimumVarianceLinearEstimator
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (X : Ω → EuclideanSpace ℝ n) (Z : Ω → EuclideanSpace ℝ m)
    (Xhat : Ω → EuclideanSpace ℝ n) : Prop where
  /-- The estimator belongs to the admissible affine class. -/
  mem_admissible : Xhat ∈ minimumVarianceLinearAdmissibleSet μ Z
  /-- The estimator minimizes the mean squared error on the admissible class. -/
  optimal : IsMinOn (minimumVarianceLinearObjective μ X)
    (minimumVarianceLinearAdmissibleSet μ Z) Xhat

namespace IsMinimumVarianceLinearEstimator

/-- Construct a minimum-variance linear-estimator certificate from admissibility and optimality
data. -/
def ofMemOptimal (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (X : Ω → EuclideanSpace ℝ n) (Z : Ω → EuclideanSpace ℝ m)
    (Xhat : Ω → EuclideanSpace ℝ n)
    (h_mem : Xhat ∈ minimumVarianceLinearAdmissibleSet μ Z)
    (h_opt : IsMinOn (minimumVarianceLinearObjective μ X)
      (minimumVarianceLinearAdmissibleSet μ Z) Xhat) :
    IsMinimumVarianceLinearEstimator μ X Z Xhat :=
  ⟨h_mem, h_opt⟩

end IsMinimumVarianceLinearEstimator

/-- The structure `IsMinimumVarianceLinearEstimator μ X Z Xhat` is equivalent to admissibility of
`Xhat` together with optimality for `minimumVarianceLinearObjective μ X`. -/
theorem isMinimumVarianceLinearEstimator_iff (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (X : Ω → EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) (Xhat : Ω → EuclideanSpace ℝ n) :
    IsMinimumVarianceLinearEstimator μ X Z Xhat ↔
      Xhat ∈ minimumVarianceLinearAdmissibleSet μ Z ∧
        IsMinOn (minimumVarianceLinearObjective μ X)
          (minimumVarianceLinearAdmissibleSet μ Z) Xhat := by
  constructor
  · intro h
    -- Unpack the structure fields into the corresponding conjunction.
    exact ⟨h.mem_admissible, h.optimal⟩
  · rintro ⟨h_mem, h_opt⟩
    -- Repackage admissibility and optimality into the structure certificate.
    exact ⟨h_mem, h_opt⟩

/-- The centered affine predictor adds the mean of `X` to the image of the centered
observation under the cross-covariance matrix times the inverse covariance matrix of `Z`. -/
@[expose]
def covarianceFormulaEstimator (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (X : Ω → EuclideanSpace ℝ n) (Z : Ω → EuclideanSpace ℝ m) :
    Ω → EuclideanSpace ℝ n :=
  fun ω ↦ μ[X] +
    (crossCovarianceMatrix μ X Z * (covarianceMatrix μ Z)⁻¹).toEuclideanLin (Z ω - μ[Z])

/-- The defining formula for `covarianceFormulaEstimator`. -/
theorem covarianceFormulaEstimator_apply (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (X : Ω → EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) (ω : Ω) :
    covarianceFormulaEstimator μ X Z ω = μ[X] +
      (crossCovarianceMatrix μ X Z * (covarianceMatrix μ Z)⁻¹).toEuclideanLin (Z ω - μ[Z]) := rfl

/-- The centered covariance predictor is affine in the observations, with matrix
`crossCovarianceMatrix μ X Z * (covarianceMatrix μ Z)⁻¹` and offset given by subtracting
that matrix applied to the observation mean from the target mean. -/
theorem covarianceFormulaEstimator_eq_affineEstimator
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n} {Z : Ω → EuclideanSpace ℝ m} :
    covarianceFormulaEstimator μ X Z =
      affineEstimator
        (crossCovarianceMatrix μ X Z * (covarianceMatrix μ Z)⁻¹)
        (μ[X] - (crossCovarianceMatrix μ X Z * (covarianceMatrix μ Z)⁻¹).toEuclideanLin μ[Z])
        Z := by
  -- Rewrite the centered covariance formula as an offset plus a linear response in `Z`.
  funext ω
  rw [covarianceFormulaEstimator_apply, affineEstimator_apply]
  rw [map_sub]
  simp [sub_eq_add_neg, add_left_comm, add_comm]

/-- Under a probability measure, every affine estimator of a square-integrable observation
is square-integrable. -/
theorem memLp_affineEstimator_of_memLp
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {Z : Ω → EuclideanSpace ℝ m} (hZ : MeasureTheory.MemLp Z 2 μ)
    (A : Matrix n m ℝ) (b : EuclideanSpace ℝ n) :
    MeasureTheory.MemLp (affineEstimator A b Z) 2 μ := by
  -- Split the affine estimator into a constant term and a linear term.
  have hLinear : MeasureTheory.MemLp (fun ω ↦ A.toEuclideanLin (Z ω)) 2 μ := by
    simpa using hZ.continuousLinearMap_comp A.toEuclideanLin.toContinuousLinearMap
  have hAffineEq : affineEstimator A b Z = (fun _ ↦ b) + fun ω ↦ A.toEuclideanLin (Z ω) := by
    funext ω
    simp [affineEstimator_apply]
  rw [hAffineEq]
  exact (MeasureTheory.memLp_const b).add hLinear

end

end ProbabilityTheory
