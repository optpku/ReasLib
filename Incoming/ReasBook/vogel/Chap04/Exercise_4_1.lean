/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.Moments.CovarianceMatrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Moments.Variance

/-!
# Covariance matrix properties

The one-point example and the combined statement record the symmetry and positivity
properties of the covariance matrix of a finite real random vector.
-/

public section

noncomputable section

namespace ProbabilityTheory

universe u v

/-- The covariance matrix of the zero random vector on the one-point space is the zero matrix. -/
theorem covarianceMatrix_zeroVector_eq_zero :
    covarianceMatrix (MeasureTheory.Measure.dirac ())
      (fun _ : Unit ↦ (0 : EuclideanSpace ℝ (Fin 1))) = 0 := by
  simpa using
    (covarianceMatrix_zero :
      covarianceMatrix (MeasureTheory.Measure.dirac ())
        (fun _ : Unit ↦ (0 : EuclideanSpace ℝ (Fin 1))) = 0)

/-- exercise_4_1 (3). Exercise 4.1. The covariance matrix of the zero random vector
on the one-point probability space is not positive definite. -/
theorem covarianceMatrix_zeroVector_not_posDef :
    ¬ Matrix.PosDef (covarianceMatrix (MeasureTheory.Measure.dirac ())
      (fun _ : Unit ↦ (0 : EuclideanSpace ℝ (Fin 1)))) := by
  simpa using
    (covarianceMatrix_zero_not_posDef :
      ¬ Matrix.PosDef (covarianceMatrix (MeasureTheory.Measure.dirac ())
        (fun _ : Unit ↦ (0 : EuclideanSpace ℝ (Fin 1)))))

/- exercise_4_1 (1). Exercise 4.1. The covariance matrix `covarianceMatrix μ X`
of a finite real random vector is symmetric. -/

/-- Combined summary for Exercise 4.1: for a finite real random vector with finite second moments
in each coordinate, the covariance matrix `covarianceMatrix μ X` is symmetric and positive
semidefinite, and the zero random vector on the one-point probability space gives a concrete
covariance matrix that is not positive definite. -/
theorem exercise_4_1
    {Ω : Type u} [MeasurableSpace Ω] {n : Type v} [Finite n]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n}
    (hX : ∀ i, MeasureTheory.MemLp (fun ω ↦ X ω i) 2 μ) :
    Matrix.IsSymm (covarianceMatrix μ X) ∧
      Matrix.PosSemidef (covarianceMatrix μ X) ∧
      ¬ Matrix.PosDef (covarianceMatrix (MeasureTheory.Measure.dirac ())
        (fun _ : Unit ↦ (0 : EuclideanSpace ℝ (Fin 1)))) := by
  refine ⟨covarianceMatrix_isSymm (μ := μ) (X := X), ?_, ?_⟩
  · exact covarianceMatrix_posSemidef (μ := μ) (X := X) hX
  · exact covarianceMatrix_zeroVector_not_posDef

/- vogel | Chap04.Exercise_4_1 | ComputationalMethodsInverseProblems_Vogel_2002.Chap04.Exercise_4_1 -/
#check (@_root_.ProbabilityTheory.exercise_4_1 :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} [Finite n]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n}
    (_ : ∀ i, MeasureTheory.MemLp (fun ω ↦ X ω i) 2 μ),
    Matrix.IsSymm (covarianceMatrix μ X) ∧
      Matrix.PosSemidef (covarianceMatrix μ X) ∧
      ¬ Matrix.PosDef (covarianceMatrix (MeasureTheory.Measure.dirac ())
        (fun _ : Unit ↦ (0 : EuclideanSpace ℝ (Fin 1)))))

end ProbabilityTheory
