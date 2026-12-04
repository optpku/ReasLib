/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Order.Filter.Extr
public import ReasLib.Probability.LinearEstimation
public import ReasLib.Probability.Moments.SecondMomentMatrix
public import ReasLib.Probability.SquaredError

/-!
# Linear least-squares estimation

For square-integrable random vectors `X` and `Z`, the mean squared error of predicting
`X` by `B Z` is a trace quadratic in the coefficient matrix `B`. A solution of the
normal equation minimizes this quadratic, since the excess error is the expected
squared norm of the difference between the two predictions.

When the second-moment matrix of `Z` is nonsingular, multiplying the cross-correlation
matrix of `X` and `Z` by its inverse gives an optimal coefficient matrix.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 4.
-/

public section

noncomputable section

open scoped Matrix ProbabilityTheory

namespace ProbabilityTheory
namespace MinimumVarianceLinear

universe u v w

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {n : Type v} [Fintype n]
variable {m : Type w} [Fintype m] [DecidableEq m]

/-- The mean-squared error objective `μ[fun ω ↦ ‖linearEstimator B Z ω - X ω‖ ^ 2]` for the
coefficient matrix `B`. -/
@[expose]
def coefficientObjective (μ : MeasureTheory.Measure Ω)
    (X : Ω → EuclideanSpace ℝ n) (Z : Ω → EuclideanSpace ℝ m) (B : Matrix n m ℝ) : ℝ :=
  minimumVarianceLinearObjective μ X (linearEstimator B Z)

/-- The coefficient objective is the integral of the squared norm of the prediction error. -/
theorem coefficientObjective_def (μ : MeasureTheory.Measure Ω)
    (X : Ω → EuclideanSpace ℝ n) (Z : Ω → EuclideanSpace ℝ m) (B : Matrix n m ℝ) :
    coefficientObjective μ X Z B = μ[fun ω ↦ ‖linearEstimator B Z ω - X ω‖ ^ 2] :=
  minimumVarianceLinearObjective_def μ X (linearEstimator B Z)

/-- The finite-second-moment hypotheses on the target random vector `X` and the observed random
vector `Z` under the measure `μ`. -/
@[expose]
def HasFiniteSecondMoments (μ : MeasureTheory.Measure Ω)
    (X : Ω → EuclideanSpace ℝ n) (Z : Ω → EuclideanSpace ℝ m) : Prop :=
  MeasureTheory.MemLp X 2 μ ∧ MeasureTheory.MemLp Z 2 μ

omit [DecidableEq m] in
/-- Joint finite second moments mean that both random vectors belong to `L²(μ)`. -/
theorem hasFiniteSecondMoments_iff (μ : MeasureTheory.Measure Ω)
    (X : Ω → EuclideanSpace ℝ n) (Z : Ω → EuclideanSpace ℝ m) :
    HasFiniteSecondMoments μ X Z ↔
      MeasureTheory.MemLp X 2 μ ∧ MeasureTheory.MemLp Z 2 μ :=
  Iff.rfl

/-- Under the finite-second-moment hypotheses on `X` and `Z`, a coefficient matrix is
optimal when it minimizes the mean-squared prediction error over all real coefficient matrices. -/
@[expose]
def IsOptimalCoefficient (μ : MeasureTheory.Measure Ω) (X : Ω → EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) (B : Matrix n m ℝ) : Prop :=
  HasFiniteSecondMoments μ X Z ∧ IsMinOn (coefficientObjective μ X Z) Set.univ B

/-- `ProbabilityTheory.MinimumVarianceLinear.IsOptimalCoefficient μ X Z B` means that `B`
packages the finite-second-moment hypotheses on `X` and `Z` together with the statement that `B`
minimizes `coefficientObjective μ X Z` on `Set.univ`. -/
theorem isOptimalCoefficient_iff (μ : MeasureTheory.Measure Ω)
    (X : Ω → EuclideanSpace ℝ n) (Z : Ω → EuclideanSpace ℝ m) (B : Matrix n m ℝ) :
    IsOptimalCoefficient μ X Z B ↔
      HasFiniteSecondMoments μ X Z ∧ IsMinOn (coefficientObjective μ X Z) Set.univ B :=
  Iff.rfl

/-- An optimal coefficient requires the finite-second-moment hypotheses on `X` and `Z`. -/
theorem IsOptimalCoefficient.hasFiniteSecondMoments
    {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n}
    {Z : Ω → EuclideanSpace ℝ m} {B : Matrix n m ℝ}
    (h : IsOptimalCoefficient μ X Z B) :
    HasFiniteSecondMoments μ X Z :=
  h.1

/-- An optimal coefficient minimizes the mean-squared prediction error over all coefficient
matrices. -/
theorem IsOptimalCoefficient.isMinOn
    {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n}
    {Z : Ω → EuclideanSpace ℝ m} {B : Matrix n m ℝ}
    (h : IsOptimalCoefficient μ X Z B) :
    IsMinOn (coefficientObjective μ X Z) Set.univ B :=
  h.2

/-- Under the finite-second-moment hypotheses on `X` and `Z`, an estimator
`Xhat` is a minimum variance linear estimator of `X` from `Z` when it is `linearEstimator B Z`
for some optimal coefficient matrix `B`. -/
@[expose]
def IsEstimator (μ : MeasureTheory.Measure Ω) (X : Ω → EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) (Xhat : Ω → EuclideanSpace ℝ n) : Prop :=
  ∃ B : Matrix n m ℝ, Xhat = linearEstimator B Z ∧ IsOptimalCoefficient μ X Z B

/-- `ProbabilityTheory.MinimumVarianceLinear.IsEstimator μ X Z Xhat` is equivalent to the
existence of an optimal coefficient matrix `B` with `Xhat = linearEstimator B Z`; in particular,
the finite-second-moment hypotheses on `X` and `Z` are part of the certificate. -/
theorem isEstimator_iff (μ : MeasureTheory.Measure Ω) (X : Ω → EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) (Xhat : Ω → EuclideanSpace ℝ n) :
    IsEstimator μ X Z Xhat ↔
      ∃ B : Matrix n m ℝ, Xhat = linearEstimator B Z ∧ IsOptimalCoefficient μ X Z B := Iff.rfl

/-- A minimum variance linear estimator of `X` from `Z` carries the finite-second-moment
hypotheses on `X` and `Z`. -/
theorem IsEstimator.hasFiniteSecondMoments
    {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n}
    {Z : Ω → EuclideanSpace ℝ m} {Xhat : Ω → EuclideanSpace ℝ n}
    (h : IsEstimator μ X Z Xhat) :
    HasFiniteSecondMoments μ X Z := by
  rcases h with ⟨B, rfl, hB⟩
  exact hB.hasFiniteSecondMoments

/-- For square-integrable real random vectors `X` and `Z`, the mean-squared coefficient objective
is the trace of the transported second moment of `Z`, minus twice the mixed trace, plus the
trace of the second moment of `X`. -/
lemma coefficientObjective_eq_trace_quadratic
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n} {Z : Ω → EuclideanSpace ℝ m}
    (hX : MeasureTheory.MemLp X 2 μ) (hZ : MeasureTheory.MemLp Z 2 μ)
    (B : Matrix n m ℝ) :
    coefficientObjective μ X Z B =
      Matrix.trace (B * secondMomentMatrix μ Z * Bᵀ) -
        2 * Matrix.trace (B * (crossCorrelationMatrix μ X Z)ᵀ) +
        Matrix.trace (secondMomentMatrix μ X) := by
  have hLinear : MeasureTheory.MemLp (linearEstimator B Z) 2 μ := by
    have hLinearEq : linearEstimator B Z = fun ω ↦ B.toEuclideanLin (Z ω) := by
      funext ω
      rw [linearEstimator_apply]
    rw [hLinearEq]
    exact hZ.continuousLinearMap_comp B.toEuclideanLin.toContinuousLinearMap
  have hResidual : MeasureTheory.MemLp (fun ω ↦ linearEstimator B Z ω - X ω) 2 μ := by
    change MeasureTheory.MemLp (linearEstimator B Z - X) 2 μ
    exact hLinear.sub hX
  have hCrossRight :
      crossCorrelationMatrix μ X (linearEstimator B Z) =
        crossCorrelationMatrix μ X Z * Bᵀ :=
    crossCorrelationMatrix_linearEstimator_right hX hZ B
  have hCrossLeft :
      crossCorrelationMatrix μ (linearEstimator B Z) X =
        B * (crossCorrelationMatrix μ X Z)ᵀ := by
    -- Normalize the left mixed term by transposing the right mixed term.
    rw [crossCorrelationMatrix_transpose, hCrossRight]
    simp [Matrix.transpose_mul]
  have hTraceCrossRight :
      Matrix.trace (crossCorrelationMatrix μ X (linearEstimator B Z)) =
        Matrix.trace (B * (crossCorrelationMatrix μ X Z)ᵀ) := by
    rw [hCrossRight]
    rw [← Matrix.trace_transpose (crossCorrelationMatrix μ X Z * Bᵀ)]
    simp [Matrix.transpose_mul]
  -- Convert the residual norm into a trace and rewrite the mixed terms through the helpers.
  rw [coefficientObjective_def, ProbabilityTheory.expected_sqNorm_eq_trace_secondMomentMatrix
    hResidual, secondMomentMatrix_sub hLinear hX, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_sub, secondMomentMatrix_linearEstimator hZ B, hCrossLeft, hTraceCrossRight]
  ring

/-- For square-integrable `X` and `Z`, if `B0` solves the normal equation, the objective at `B`
equals the objective at `B0` plus the trace of the second moment transported by `B - B0`. -/
lemma coefficientObjective_eq_add_of_normalEquation
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n} {Z : Ω → EuclideanSpace ℝ m}
    (hX : MeasureTheory.MemLp X 2 μ) (hZ : MeasureTheory.MemLp Z 2 μ)
    {B0 : Matrix n m ℝ}
    (hNormal : B0 * secondMomentMatrix μ Z = crossCorrelationMatrix μ X Z)
    (B : Matrix n m ℝ) :
    coefficientObjective μ X Z B =
      coefficientObjective μ X Z B0 +
        Matrix.trace ((B - B0) * secondMomentMatrix μ Z * (B - B0)ᵀ) := by
  have hSecondTranspose :
      (secondMomentMatrix μ Z)ᵀ = secondMomentMatrix μ Z :=
    secondMomentMatrix_transpose (μ := μ) (X := Z)
  have hNormalT :
      (crossCorrelationMatrix μ X Z)ᵀ = secondMomentMatrix μ Z * B0ᵀ := by
    -- Transpose the normal equation to rewrite the mixed term in the quadratic form.
    simpa [Matrix.transpose_mul, hSecondTranspose] using
      (congrArg Matrix.transpose hNormal).symm
  have hTraceSymm :
      Matrix.trace (B0 * secondMomentMatrix μ Z * Bᵀ) =
        Matrix.trace (B * secondMomentMatrix μ Z * B0ᵀ) := by
    -- The two mixed traces agree because they are transposes of one another.
    rw [← Matrix.trace_transpose (B0 * secondMomentMatrix μ Z * Bᵀ)]
    simp [Matrix.transpose_mul, hSecondTranspose, Matrix.mul_assoc]
  have hRemainder :
      Matrix.trace ((B - B0) * secondMomentMatrix μ Z * (B - B0)ᵀ) =
        Matrix.trace (B * secondMomentMatrix μ Z * Bᵀ) -
          Matrix.trace (B * secondMomentMatrix μ Z * B0ᵀ) -
          Matrix.trace (B0 * secondMomentMatrix μ Z * Bᵀ) +
          Matrix.trace (B0 * secondMomentMatrix μ Z * B0ᵀ) := by
    -- Expand the remainder trace after distributing the matrix subtraction on both sides.
    calc
      Matrix.trace ((B - B0) * secondMomentMatrix μ Z * (B - B0)ᵀ)
          = Matrix.trace (((B - B0) * secondMomentMatrix μ Z) * (B - B0)ᵀ) := by
              rw [Matrix.mul_assoc]
      _ = Matrix.trace (((B * secondMomentMatrix μ Z) - (B0 * secondMomentMatrix μ Z)) *
            (Bᵀ - B0ᵀ)) := by
              rw [Matrix.sub_mul, Matrix.transpose_sub]
      _ = Matrix.trace (((B * secondMomentMatrix μ Z) * Bᵀ -
            (B * secondMomentMatrix μ Z) * B0ᵀ) -
            ((B0 * secondMomentMatrix μ Z) * Bᵀ -
              (B0 * secondMomentMatrix μ Z) * B0ᵀ)) := by
              rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      _ = Matrix.trace ((B * secondMomentMatrix μ Z) * Bᵀ -
            (B * secondMomentMatrix μ Z) * B0ᵀ) -
            Matrix.trace ((B0 * secondMomentMatrix μ Z) * Bᵀ -
              (B0 * secondMomentMatrix μ Z) * B0ᵀ) := by
              rw [Matrix.trace_sub]
      _ = (Matrix.trace ((B * secondMomentMatrix μ Z) * Bᵀ) -
            Matrix.trace ((B * secondMomentMatrix μ Z) * B0ᵀ)) -
            (Matrix.trace ((B0 * secondMomentMatrix μ Z) * Bᵀ) -
              Matrix.trace ((B0 * secondMomentMatrix μ Z) * B0ᵀ)) := by
              rw [Matrix.trace_sub, Matrix.trace_sub]
      _ = _ := by
            ring
  have hCrossB :
      Matrix.trace (B * (crossCorrelationMatrix μ X Z)ᵀ) =
        Matrix.trace (B * secondMomentMatrix μ Z * B0ᵀ) := by
    rw [hNormalT]
    simp [Matrix.mul_assoc]
  have hCrossB0 :
      Matrix.trace (B0 * (crossCorrelationMatrix μ X Z)ᵀ) =
        Matrix.trace (B0 * secondMomentMatrix μ Z * B0ᵀ) := by
    rw [hNormalT]
    simp [Matrix.mul_assoc]
  -- Rewrite both objectives in quadratic trace form and collapse the scalar algebra.
  rw [coefficientObjective_eq_trace_quadratic hX hZ B,
    coefficientObjective_eq_trace_quadratic hX hZ B0, hRemainder, hCrossB, hCrossB0,
    hTraceSymm]
  ring

/-- For square-integrable `X` and `Z` with nonsingular second-moment matrix for `Z`, the
cross-correlation matrix times the inverse second-moment matrix minimizes the mean-squared
prediction error over all coefficient matrices. -/
theorem isOptimalCoefficient_crossCorrelationFormula
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n} {Z : Ω → EuclideanSpace ℝ m}
    (hX : MeasureTheory.MemLp X 2 μ) (hZ : MeasureTheory.MemLp Z 2 μ)
    (h_ΓZZ : IsUnit (secondMomentMatrix μ Z).det) :
    IsOptimalCoefficient μ X Z
      (crossCorrelationMatrix μ X Z * (secondMomentMatrix μ Z)⁻¹) := by
  let B0 := crossCorrelationMatrix μ X Z * (secondMomentMatrix μ Z)⁻¹
  have hNormal : B0 * secondMomentMatrix μ Z = crossCorrelationMatrix μ X Z := by
    -- The candidate coefficient satisfies the normal equation by inverse cancellation.
    exact Matrix.nonsing_inv_mul_cancel_right (A := secondMomentMatrix μ Z)
      (crossCorrelationMatrix μ X Z) h_ΓZZ
  rw [isOptimalCoefficient_iff]
  refine ⟨?_, ?_⟩
  · rw [hasFiniteSecondMoments_iff]
    exact ⟨hX, hZ⟩
  -- On `Set.univ`, optimality reduces to a pointwise comparison of the coefficient objective.
  rw [isMinOn_univ_iff]
  intro B
  have hLinear : MeasureTheory.MemLp (linearEstimator (B - B0) Z) 2 μ := by
    have hLinearEq :
        linearEstimator (B - B0) Z = fun ω ↦ (B - B0).toEuclideanLin (Z ω) := by
      funext ω
      rw [linearEstimator_apply]
    rw [hLinearEq]
    exact hZ.continuousLinearMap_comp (B - B0).toEuclideanLin.toContinuousLinearMap
  have hNonneg :
      0 ≤ Matrix.trace ((B - B0) * secondMomentMatrix μ Z * (B - B0)ᵀ) := by
    -- Identify the remainder trace with the expected squared norm of the residual factor.
    rw [← secondMomentMatrix_linearEstimator hZ (B - B0)]
    rw [← ProbabilityTheory.expected_sqNorm_eq_trace_secondMomentMatrix hLinear]
    exact MeasureTheory.integral_nonneg fun ω ↦ by positivity
  have hCompletion :=
    coefficientObjective_eq_add_of_normalEquation (μ := μ) (X := X) (Z := Z)
      hX hZ (B0 := B0) hNormal B
  rw [hCompletion]
  exact le_add_of_nonneg_right hNonneg

/-- For square-integrable `X` and `Z` with nonsingular second-moment matrix for `Z`, applying
`crossCorrelationMatrix μ X Z * (secondMomentMatrix μ Z)⁻¹` to `Z` gives a minimum variance
linear estimator of `X`. -/
theorem isEstimator_crossCorrelation_mul_inv
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n} {Z : Ω → EuclideanSpace ℝ m}
    (hX : MeasureTheory.MemLp X 2 μ) (hZ : MeasureTheory.MemLp Z 2 μ)
    (h_ΓZZ : IsUnit (secondMomentMatrix μ Z).det) :
    IsEstimator μ X Z
      (linearEstimator (crossCorrelationMatrix μ X Z * (secondMomentMatrix μ Z)⁻¹) Z) := by
  rw [isEstimator_iff]
  exact ⟨crossCorrelationMatrix μ X Z * (secondMomentMatrix μ Z)⁻¹, rfl,
    isOptimalCoefficient_crossCorrelationFormula hX hZ h_ΓZZ⟩

end

end MinimumVarianceLinear
end ProbabilityTheory
