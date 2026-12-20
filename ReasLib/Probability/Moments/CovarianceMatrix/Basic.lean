/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import ReasLib.Probability.Moments.CoordinateCovariance
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Ring

/-!
# Symmetry and positivity of covariance matrices

We prove symmetry and positive semidefiniteness of real covariance matrices and express
their finitely supported quadratic forms as scalar self-covariances. The zero random vector
gives the zero matrix, which fails to be positive definite on a nonempty coordinate type.
-/

public section

noncomputable section

open scoped Matrix ProbabilityTheory

namespace ProbabilityTheory

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {n : Type v}

/-- The covariance matrix is symmetric for any measure and any coordinate index type. -/
theorem covarianceMatrix_isSymm
    {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n} :
    Matrix.IsSymm (covarianceMatrix μ X) := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  rw [covarianceMatrix_apply, covarianceMatrix_apply, covariance_comm]

/-- Under a probability measure, if the coordinates of `X` lie in `L²(μ)`, the quadratic
form of its covariance matrix along a finitely supported vector `x` equals the self-covariance
of the scalar random variable `ω ↦ ∑ i ∈ x.support, x i * X ω i`. -/
lemma covarianceMatrix_quadraticForm_eq_covariance
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n}
    (hX : ∀ i, MeasureTheory.MemLp (fun ω ↦ X ω i) 2 μ)
    (x : n →₀ ℝ) :
    x.sum (fun i xi ↦ x.sum (fun j xj ↦ star xi * covarianceMatrix μ X i j * xj)) =
      cov[∑ i ∈ x.support, fun ω ↦ x i * X ω i,
        ∑ i ∈ x.support, fun ω ↦ x i * X ω i; μ] := by
  classical
  -- First expand the `Finsupp` quadratic form to a support-indexed double sum.
  calc
    x.sum (fun i xi ↦ x.sum (fun j xj ↦ star xi * covarianceMatrix μ X i j * xj))
        = x.support.sum fun i ↦ x.support.sum fun j ↦
            (x i * covarianceMatrix μ X i j) * x j := by
            simp [Finsupp.sum]
    _ = x.support.sum fun i ↦ x.support.sum fun j ↦
          cov[fun ω ↦ x i * X ω i, fun ω ↦ x j * X ω j; μ] := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [covariance_const_mul_left, covariance_const_mul_right, covarianceMatrix_apply]
            ring
    -- Then collapse the double covariance sum back to one covariance of finite sums.
    _ = cov[∑ i ∈ x.support, fun ω ↦ x i * X ω i,
          ∑ i ∈ x.support, fun ω ↦ x i * X ω i; μ] := by
            symm
            rw [covariance_sum_sum'
              (X := fun i ω ↦ x i * X ω i)
              (Y := fun i ω ↦ x i * X ω i)
              (s := x.support)
              (t := x.support)
              (fun i _ ↦ (hX i).const_mul (x i))
              (fun i _ ↦ (hX i).const_mul (x i))]

/-- Under a probability measure, the covariance matrix of a finite real random vector with
square-integrable coordinates is positive semidefinite. -/
theorem covarianceMatrix_posSemidef [Finite n]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n}
    (hX : ∀ i, MeasureTheory.MemLp (fun ω ↦ X ω i) 2 μ) :
    Matrix.PosSemidef (covarianceMatrix μ X) := by
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr covarianceMatrix_isSymm, ?_⟩
  intro x
  have hLx : MeasureTheory.MemLp (∑ i ∈ x.support, fun ω ↦ x i * X ω i) 2 μ :=
    MeasureTheory.memLp_finsetSum' (s := x.support)
      (f := fun i ω ↦ x i * X ω i) fun i _ ↦ (hX i).const_mul (x i)
  rw [covarianceMatrix_quadraticForm_eq_covariance hX x, covariance_self hLx.aemeasurable]
  exact variance_nonneg _ μ

/-- Under a probability measure, the covariance matrix of a square-integrable finite real
random vector is positive semidefinite. -/
lemma covarianceMatrix_posSemidef_of_memLp [Fintype n]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n} (hX : MeasureTheory.MemLp X 2 μ) :
    (covarianceMatrix μ X).PosSemidef := by
  -- Reduce the vector hypothesis to the coordinatewise hypothesis.
  have hcoord : ∀ i, MeasureTheory.MemLp (fun ω ↦ X ω i) 2 μ :=
    MeasureTheory.memLp_piLp_iff.mp hX
  exact covarianceMatrix_posSemidef hcoord

/-- The covariance matrix of a zero finite real random vector is the zero matrix. -/
theorem covarianceMatrix_zero [Finite n] {μ : MeasureTheory.Measure Ω} :
    covarianceMatrix μ (fun _ : Ω ↦ (0 : EuclideanSpace ℝ n)) = 0 := by
  ext i j
  simp only [covarianceMatrix_apply, PiLp.zero_apply, Matrix.zero_apply]
  exact covariance_zero_left (μ := μ) (Y := fun _ : Ω ↦ (0 : ℝ))

/-- The covariance matrix of the zero real random vector on a nonempty finite coordinate type
is not positive definite. -/
theorem covarianceMatrix_zero_not_posDef [Finite n] [Nonempty n]
    {μ : MeasureTheory.Measure Ω} :
    ¬ Matrix.PosDef (covarianceMatrix μ (fun _ : Ω ↦ (0 : EuclideanSpace ℝ n))) := by
  intro h_posDef
  obtain ⟨i⟩ := ‹Nonempty n›
  have h_diag := h_posDef.diag_pos (i := i)
  simp [covarianceMatrix_zero] at h_diag

end ProbabilityTheory
