/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.LinearLeastSquares

/-!
# Proposition 4.35

For square-integrable real random vectors, the uncentered moment identities give a
quadratic trace formula for the mean squared prediction error. If the observation
second-moment matrix is nonsingular, the inverse formula gives an optimal linear predictor.
-/

open scoped Matrix

namespace ProbabilityTheory.MinimumVarianceLinear

universe u v w x

/- Applying a coefficient matrix to the second vector multiplies its cross-correlation
with the first vector on the right by the transposed coefficient matrix. -/
#check (@_root_.ProbabilityTheory.MinimumVarianceLinear.crossCorrelationMatrix_linearEstimator_right :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} [Fintype n]
    {m : Type w} [Fintype m] [DecidableEq m]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {p : Type x} [Fintype p]
    {X : Ω → EuclideanSpace ℝ p} {Z : Ω → EuclideanSpace ℝ m}
    (_ : MeasureTheory.MemLp X 2 μ) (_ : MeasureTheory.MemLp Z 2 μ)
    (B : Matrix n m ℝ),
    crossCorrelationMatrix μ X (linearEstimator B Z) =
      crossCorrelationMatrix μ X Z * Bᵀ)

/- Applying a coefficient matrix to an observation transports its second-moment matrix
by multiplication by the coefficient matrix on the left and its transpose on the right. -/
#check (@_root_.ProbabilityTheory.MinimumVarianceLinear.secondMomentMatrix_linearEstimator :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} {m : Type w}
    [Fintype n] [Fintype m] [DecidableEq m]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {Z : Ω → EuclideanSpace ℝ m}
    (_ : MeasureTheory.MemLp Z 2 μ) (B : Matrix n m ℝ),
    secondMomentMatrix μ (linearEstimator B Z) = B * secondMomentMatrix μ Z * Bᵀ)

/- The second moment of a difference is the sum of the two second moments minus
both ordered mixed cross-correlation terms. -/
#check (@_root_.ProbabilityTheory.secondMomentMatrix_sub :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} [Fintype n]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {Y X : Ω → EuclideanSpace ℝ n}
    (_ : MeasureTheory.MemLp Y 2 μ) (_ : MeasureTheory.MemLp X 2 μ),
    secondMomentMatrix μ (fun ω ↦ Y ω - X ω) =
      secondMomentMatrix μ Y - crossCorrelationMatrix μ Y X -
        crossCorrelationMatrix μ X Y + secondMomentMatrix μ X)

/- The mean squared prediction error is a quadratic trace expression in the
coefficient matrix. -/
#check (@_root_.ProbabilityTheory.MinimumVarianceLinear.coefficientObjective_eq_trace_quadratic :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} [Fintype n]
    {m : Type w} [Fintype m] [DecidableEq m]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n} {Z : Ω → EuclideanSpace ℝ m}
    (_ : MeasureTheory.MemLp X 2 μ) (_ : MeasureTheory.MemLp Z 2 μ)
    (B : Matrix n m ℝ),
    coefficientObjective μ X Z B =
      Matrix.trace (B * secondMomentMatrix μ Z * Bᵀ) -
        2 * Matrix.trace (B * (crossCorrelationMatrix μ X Z)ᵀ) +
        Matrix.trace (secondMomentMatrix μ X))

/- A solution of the normal equation completes the quadratic objective. The excess
error at any other coefficient matrix is the trace obtained by transporting the
observation second moment through the difference of the coefficients. -/
#check (@_root_.ProbabilityTheory.MinimumVarianceLinear.coefficientObjective_eq_add_of_normalEquation :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} [Fintype n]
    {m : Type w} [Fintype m] [DecidableEq m]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n} {Z : Ω → EuclideanSpace ℝ m}
    (_ : MeasureTheory.MemLp X 2 μ) (_ : MeasureTheory.MemLp Z 2 μ)
    {B0 : Matrix n m ℝ}
    (_ : B0 * secondMomentMatrix μ Z = crossCorrelationMatrix μ X Z)
    (B : Matrix n m ℝ),
    coefficientObjective μ X Z B =
      coefficientObjective μ X Z B0 +
        Matrix.trace ((B - B0) * secondMomentMatrix μ Z * (B - B0)ᵀ))

/- When the observation second-moment matrix is nonsingular, the cross-correlation
matrix times its inverse minimizes the mean squared error over all coefficient matrices. -/
#check (@_root_.ProbabilityTheory.MinimumVarianceLinear.isOptimalCoefficient_crossCorrelationFormula :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} [Fintype n]
    {m : Type w} [Fintype m] [DecidableEq m]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n} {Z : Ω → EuclideanSpace ℝ m}
    (_ : MeasureTheory.MemLp X 2 μ) (_ : MeasureTheory.MemLp Z 2 μ)
    (_ : IsUnit (secondMomentMatrix μ Z).det),
    IsOptimalCoefficient μ X Z
      (crossCorrelationMatrix μ X Z * (secondMomentMatrix μ Z)⁻¹))

/- vogel | Chap04.Prop_4_35 | ComputationalMethodsInverseProblems_Vogel_2002.Chap04.Prop_4_35

Proposition 4.35. Write `ΓXZ` for the uncentered cross-correlation of `X` and `Z`,
and `ΓZZ` for the uncentered second-moment matrix of `Z`. If `X` and `Z` are square-integrable
and `ΓZZ` is nonsingular, applying `ΓXZ * ΓZZ⁻¹` to `Z` gives a minimum variance linear
estimator of `X`.
-/
#check (@_root_.ProbabilityTheory.MinimumVarianceLinear.isEstimator_crossCorrelation_mul_inv :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} [Fintype n]
    {m : Type w} [Fintype m] [DecidableEq m]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n} {Z : Ω → EuclideanSpace ℝ m}
    (_ : MeasureTheory.MemLp X 2 μ) (_ : MeasureTheory.MemLp Z 2 μ)
    (_ : IsUnit (secondMomentMatrix μ Z).det),
    IsEstimator μ X Z
      (linearEstimator (crossCorrelationMatrix μ X Z * (secondMomentMatrix μ Z)⁻¹) Z))

end ProbabilityTheory.MinimumVarianceLinear
