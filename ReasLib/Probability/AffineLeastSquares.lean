/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.AffineEstimation
public import ReasLib.Probability.LinearLeastSquares
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Affine least-squares estimation

For square-integrable target and observation vectors, the mean squared error
of an affine estimator splits into the error of its linear part on centered
data plus the squared norm of its deterministic bias. Choosing the intercept
to cancel the bias reduces the problem to centered linear least squares.
With nonsingular observation covariance, the covariance formula yields an
admissible affine estimator that minimizes mean squared error.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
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

/-- The affine prediction error splits into a centered linear residual and a deterministic bias. -/
private theorem affineError_eq_centeredResidual_add_bias
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n} {Z : Ω → EuclideanSpace ℝ m}
    (A : Matrix n m ℝ) (b : EuclideanSpace ℝ n) (ω : Ω) :
    affineEstimator A b Z ω - X ω =
      (linearEstimator A (fun ω ↦ Z ω - μ[Z]) ω - (fun ω ↦ X ω - μ[X]) ω) +
        (b + A.toEuclideanLin μ[Z] - μ[X]) := by
  rw [affineEstimator_apply, linearEstimator_apply]
  rw [map_sub]
  simp only [sub_eq_add_neg]
  abel_nf

/-- The linear prediction residual of two centered square-integrable vectors has mean zero
under a probability measure. -/
private theorem centeredResidual_mean_zero
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n} {Z : Ω → EuclideanSpace ℝ m}
    (hX : MeasureTheory.MemLp X 2 μ) (hZ : MeasureTheory.MemLp Z 2 μ)
    (A : Matrix n m ℝ) :
    μ[fun ω ↦ A.toEuclideanLin (Z ω - μ[Z]) - (X ω - μ[X])] = 0 := by
  let Xc : Ω → EuclideanSpace ℝ n := X - fun _ ↦ μ[X]
  let Zc : Ω → EuclideanSpace ℝ m := Z - fun _ ↦ μ[Z]
  have hX_int : MeasureTheory.Integrable X μ := hX.integrable (by norm_num)
  have hZ_int : MeasureTheory.Integrable Z μ := hZ.integrable (by norm_num)
  have hXc : MeasureTheory.MemLp Xc 2 μ := by
    simpa [Xc] using hX.sub (MeasureTheory.memLp_const _)
  have hZc : MeasureTheory.MemLp Zc 2 μ := by
    simpa [Zc] using hZ.sub (MeasureTheory.memLp_const _)
  have hXc_int : MeasureTheory.Integrable Xc μ := hXc.integrable (by norm_num)
  have hZc_int : MeasureTheory.Integrable Zc μ := hZc.integrable (by norm_num)
  have hAZc_int : MeasureTheory.Integrable (fun ω ↦ A.toEuclideanLin (Zc ω)) μ := by
    simpa using
      (hZc.continuousLinearMap_comp A.toEuclideanLin.toContinuousLinearMap).integrable (by norm_num)
  have hXc_zero : μ[Xc] = 0 := by
    simp [Xc, MeasureTheory.integral_sub, hX_int]
  have hZc_zero : μ[Zc] = 0 := by
    simp [Zc, MeasureTheory.integral_sub, hZ_int]
  -- First integrate the centered residual termwise and commute the linear map past the integral.
  change μ[fun ω ↦ A.toEuclideanLin (Zc ω) - Xc ω] = 0
  rw [MeasureTheory.integral_sub hAZc_int hXc_int]
  rw [show μ[fun ω ↦ A.toEuclideanLin (Zc ω)] = A.toEuclideanLin μ[Zc] by
    simpa using ContinuousLinearMap.integral_comp_comm A.toEuclideanLin.toContinuousLinearMap hZc_int]
  -- Each centered mean vanishes because `μ` is a probability measure.
  rw [hZc_zero, hXc_zero]
  simp

/-- For square-integrable target and observation vectors under a probability measure, affine
mean squared error equals the linear coefficient objective on the centered vectors plus the
squared norm of the deterministic bias. -/
theorem affineObjective_eq_add_bias
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n} {Z : Ω → EuclideanSpace ℝ m}
    (hX : MeasureTheory.MemLp X 2 μ) (hZ : MeasureTheory.MemLp Z 2 μ)
    (A : Matrix n m ℝ) (b : EuclideanSpace ℝ n) :
    minimumVarianceLinearObjective μ X (affineEstimator A b Z) =
      ProbabilityTheory.MinimumVarianceLinear.coefficientObjective μ
        (fun ω ↦ X ω - μ[X]) (fun ω ↦ Z ω - μ[Z]) A +
      ‖b + A.toEuclideanLin μ[Z] - μ[X]‖ ^ 2 := by
  let Xc : Ω → EuclideanSpace ℝ n := X - fun _ ↦ μ[X]
  let Zc : Ω → EuclideanSpace ℝ m := Z - fun _ ↦ μ[Z]
  let residual : Ω → EuclideanSpace ℝ n := linearEstimator A Zc - Xc
  let bias : EuclideanSpace ℝ n := b + A.toEuclideanLin μ[Z] - μ[X]
  let cross : Ω → ℝ := fun ω ↦ 2 * inner ℝ bias (residual ω)
  let constBias : Ω → ℝ := fun _ ↦ ‖bias‖ ^ 2
  have hZc : MeasureTheory.MemLp Zc 2 μ := by
    simpa [Zc] using hZ.sub (MeasureTheory.memLp_const _)
  have hXc : MeasureTheory.MemLp Xc 2 μ := by
    simpa [Xc] using hX.sub (MeasureTheory.memLp_const _)
  have hResidualLp : MeasureTheory.MemLp residual 2 μ := by
    -- The centered residual is a difference of two square-integrable terms.
    have hLinear :
        MeasureTheory.MemLp (fun ω ↦ A.toEuclideanLin (Zc ω)) 2 μ := by
      simpa using hZc.continuousLinearMap_comp A.toEuclideanLin.toContinuousLinearMap
    have hLinearEq : linearEstimator A Zc = fun ω ↦ A.toEuclideanLin (Zc ω) := by
      funext ω
      rw [linearEstimator_apply]
    have hLinearLp : MeasureTheory.MemLp (linearEstimator A Zc) 2 μ := by
      rw [hLinearEq]
      exact hLinear
    simpa [residual] using hLinearLp.sub hXc
  have hResidualInt : MeasureTheory.Integrable residual μ := hResidualLp.integrable (by norm_num)
  have hResidualSqInt : MeasureTheory.Integrable (fun ω ↦ ‖residual ω‖ ^ 2) μ := by
    exact MeasureTheory.MemLp.integrable_norm_pow (p := 2) hResidualLp (by decide)
  have hCrossInt : MeasureTheory.Integrable cross μ := by
    simpa [cross, bias] using (hResidualInt.const_inner bias).const_mul (2 : ℝ)
  have hBiasInt : MeasureTheory.Integrable constBias μ :=
    MeasureTheory.integrable_const _
  have hResidualMeanZero : μ[residual] = 0 := by
    have hResidualEq : residual = fun ω ↦ A.toEuclideanLin (Zc ω) - Xc ω := by
      funext ω
      simp [residual, linearEstimator_apply]
    rw [hResidualEq]
    simpa [Xc, Zc] using centeredResidual_mean_zero hX hZ A
  have hCrossZero : μ[cross] = 0 := by
    -- The cross term vanishes because the centered residual has mean zero.
    change ∫ x, 2 * inner ℝ bias (residual x) ∂μ = 0
    rw [MeasureTheory.integral_const_mul]
    rw [integral_inner hResidualInt]
    rw [hResidualMeanZero]
    simp
  -- Split the integral after expanding the affine prediction error.
  rw [minimumVarianceLinearObjective_def, ProbabilityTheory.MinimumVarianceLinear.coefficientObjective_def]
  have hResidualEq :
      ∀ ω, linearEstimator A (fun ω ↦ Z ω - μ[Z]) ω - (X ω - μ[X]) = residual ω := by
    intro ω
    simp [residual, Xc, Zc, linearEstimator_apply]
  have hPointwise :
      (fun ω ↦ ‖affineEstimator A b Z ω - X ω‖ ^ 2) = fun ω ↦ ‖residual ω + bias‖ ^ 2 := by
    funext ω
    rw [affineError_eq_centeredResidual_add_bias (μ := μ) (X := X) (Z := Z) A b ω]
    rw [hResidualEq ω]
  rw [hPointwise]
  have hExpand :
      (fun ω ↦ ‖residual ω + bias‖ ^ 2) =
        fun ω ↦ ‖residual ω‖ ^ 2 + cross ω + constBias ω := by
    funext ω
    simp [cross, constBias, norm_add_sq_real, real_inner_comm]
  rw [hExpand]
  have hAssoc :
      (fun ω ↦ ‖residual ω‖ ^ 2 + cross ω + constBias ω) =
        fun ω ↦ ‖residual ω‖ ^ 2 + (cross ω + constBias ω) := by
    funext ω
    ring
  rw [hAssoc]
  have hSplit :
      μ[fun ω ↦ ‖residual ω‖ ^ 2 + (cross ω + constBias ω)] =
        μ[fun ω ↦ ‖residual ω‖ ^ 2] + μ[cross + constBias] := by
    simpa using
      (MeasureTheory.integral_add (μ := μ) (f := fun ω ↦ ‖residual ω‖ ^ 2)
        (g := cross + constBias) hResidualSqInt (hCrossInt.add hBiasInt))
  rw [hSplit]
  have hCrossSplit : μ[cross + constBias] = μ[cross] + μ[constBias] := by
    simpa using
      (MeasureTheory.integral_add (μ := μ) (f := cross) (g := constBias) hCrossInt hBiasInt)
  rw [hCrossSplit, hCrossZero, MeasureTheory.integral_const]
  have hResidualSqEq :
      μ[fun ω ↦ ‖residual ω‖ ^ 2] =
        μ[fun ω ↦ ‖linearEstimator A (fun ω ↦ Z ω - μ[Z]) ω - (X ω - μ[X])‖ ^ 2] := by
    exact congrArg (fun f : Ω → EuclideanSpace ℝ n ↦ μ[fun ω ↦ ‖f ω‖ ^ 2])
      (funext fun ω ↦ (hResidualEq ω).symm)
  rw [hResidualSqEq]
  simp [bias]

/-- For square-integrable target and observation vectors under a probability measure, a matrix
minimizing the centered linear coefficient objective yields an affine minimizer of mean squared
error when the offset cancels the bias. -/
theorem affineEstimator_isMinOn_of_isOptimalCoefficient_centered
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n} {Z : Ω → EuclideanSpace ℝ m}
    (hX : MeasureTheory.MemLp X 2 μ) (hZ : MeasureTheory.MemLp Z 2 μ)
    {A : Matrix n m ℝ}
    (hA : ProbabilityTheory.MinimumVarianceLinear.IsOptimalCoefficient μ
      (fun ω ↦ X ω - μ[X]) (fun ω ↦ Z ω - μ[Z]) A) :
    IsMinOn (minimumVarianceLinearObjective μ X) (minimumVarianceLinearAdmissibleSet μ Z)
      (affineEstimator A (μ[X] - A.toEuclideanLin μ[Z]) Z) := by
  let coeff : Matrix n m ℝ → ℝ :=
    ProbabilityTheory.MinimumVarianceLinear.coefficientObjective μ
      (fun ω ↦ X ω - μ[X]) (fun ω ↦ Z ω - μ[Z])
  let offset : EuclideanSpace ℝ n := μ[X] - A.toEuclideanLin μ[Z]
  -- Cancel the bias with abstract vectors to avoid unfolding the mean and matrix map.
  have hOffset : ‖offset + A.toEuclideanLin μ[Z] - μ[X]‖ ^ 2 = 0 := by
    have cancel (x z : EuclideanSpace ℝ n) : ‖(x - z) + z - x‖ ^ 2 = 0 := by
      have h : (x - z) + z - x = 0 := by abel
      rw [h, norm_zero]
      norm_num
    exact cancel μ[X] (A.toEuclideanLin μ[Z])
  have hCentered : minimumVarianceLinearObjective μ X (affineEstimator A offset Z) = coeff A := by
    have hSplit : minimumVarianceLinearObjective μ X (affineEstimator A offset Z) =
        coeff A + ‖offset + A.toEuclideanLin μ[Z] - μ[X]‖ ^ 2 :=
      affineObjective_eq_add_bias hX hZ A offset
    rw [hSplit, hOffset, add_zero]
  refine isMinOn_iff.mpr ?_
  intro Y hY
  obtain ⟨B, b, hEq, _⟩ := (mem_minimumVarianceLinearAdmissibleSet_iff μ Z Y).mp hY
  change minimumVarianceLinearObjective μ X (affineEstimator A offset Z) ≤
    minimumVarianceLinearObjective μ X Y
  have hComp : minimumVarianceLinearObjective μ X (affineEstimator B b Z) =
      coeff B + ‖b + B.toEuclideanLin μ[Z] - μ[X]‖ ^ 2 :=
    affineObjective_eq_add_bias hX hZ B b
  have hCoeff : coeff A ≤ coeff B := isMinOn_univ_iff.mp hA.isMinOn B
  rw [hEq, hCentered, hComp]
  exact hCoeff.trans (le_add_of_nonneg_right (sq_nonneg _))

private theorem affineEstimator_mem_admissible
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {Z : Ω → EuclideanSpace ℝ m} (hZ : MeasureTheory.MemLp Z 2 μ)
    (A : Matrix n m ℝ) (b : EuclideanSpace ℝ n) :
    affineEstimator A b Z ∈ minimumVarianceLinearAdmissibleSet μ Z :=
  (mem_minimumVarianceLinearAdmissibleSet_iff μ Z (affineEstimator A b Z)).mpr
    ⟨A, b, rfl, memLp_affineEstimator_of_memLp hZ A b⟩

namespace covarianceFormulaEstimator

/-- For square-integrable target and observation vectors under a probability measure, the
centered covariance predictor is admissible and minimizes mean squared error over the admissible
affine class when the observation covariance is nonsingular. -/
theorem isMinimumVarianceLinearEstimator
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n} {Z : Ω → EuclideanSpace ℝ m}
    (hX : MeasureTheory.MemLp X 2 μ) (hZ : MeasureTheory.MemLp Z 2 μ)
    (h_covZ : IsUnit (covarianceMatrix μ Z).det) :
    IsMinimumVarianceLinearEstimator μ X Z (covarianceFormulaEstimator μ X Z) := by
  let Xc : Ω → EuclideanSpace ℝ n := X - fun _ ↦ μ[X]
  let Zc : Ω → EuclideanSpace ℝ m := Z - fun _ ↦ μ[Z]
  let A : Matrix n m ℝ := crossCovarianceMatrix μ X Z * (covarianceMatrix μ Z)⁻¹
  have hXc : MeasureTheory.MemLp Xc 2 μ := by
    simpa [Xc] using hX.sub (MeasureTheory.memLp_const _)
  have hZc : MeasureTheory.MemLp Zc 2 μ := by
    simpa [Zc] using hZ.sub (MeasureTheory.memLp_const _)
  have hCross :
      crossCorrelationMatrix μ Xc Zc = crossCovarianceMatrix μ X Z := by
    simpa [Xc, Zc] using crossCorrelationMatrix_centered_eq_crossCovarianceMatrix hX hZ
  have hSecond : secondMomentMatrix μ Zc = covarianceMatrix μ Z := by
    simpa [Zc] using secondMomentMatrix_centered_eq_covarianceMatrix hZ
  have hSecondUnit : IsUnit (secondMomentMatrix μ Zc).det := by
    simpa [hSecond] using h_covZ
  -- Apply the linear coefficient optimum to the centered random vectors.
  have hA :
      ProbabilityTheory.MinimumVarianceLinear.IsOptimalCoefficient μ Xc Zc A := by
    simpa [A, hCross, hSecond] using
      (ProbabilityTheory.MinimumVarianceLinear.isOptimalCoefficient_crossCorrelationFormula
        (μ := μ) (X := Xc) (Z := Zc) hXc hZc hSecondUnit)
  -- Package admissibility separately so the `IsMinOn` transfer stays purely order-theoretic.
  have hMem := affineEstimator_mem_admissible hZ A (μ[X] - A.toEuclideanLin μ[Z])
  -- Transfer the centered coefficient minimizer to the affine admissible class via the bias split.
  have hOpt :
      IsMinOn (minimumVarianceLinearObjective μ X) (minimumVarianceLinearAdmissibleSet μ Z)
        (affineEstimator A (μ[X] - A.toEuclideanLin μ[Z]) Z) := by
    exact affineEstimator_isMinOn_of_isOptimalCoefficient_centered hX hZ hA
  -- Finish by rewriting the covariance formula into the canonical affine normal form.
  rw [covarianceFormulaEstimator_eq_affineEstimator]
  exact IsMinimumVarianceLinearEstimator.ofMemOptimal μ X Z _ hMem hOpt

/-- For square-integrable target and observation vectors under a probability measure with
nonsingular observation covariance, the centered covariance predictor lies in the admissible
class of square-integrable affine estimators. -/
theorem mem_admissible
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n} {Z : Ω → EuclideanSpace ℝ m}
    (hX : MeasureTheory.MemLp X 2 μ) (hZ : MeasureTheory.MemLp Z 2 μ)
    (h_covZ : IsUnit (covarianceMatrix μ Z).det) :
    covarianceFormulaEstimator μ X Z ∈ minimumVarianceLinearAdmissibleSet μ Z :=
  (isMinimumVarianceLinearEstimator hX hZ h_covZ).mem_admissible

/-- For square-integrable target and observation vectors under a probability measure with
nonsingular observation covariance, the centered covariance predictor minimizes mean squared
error over the admissible affine class. -/
theorem optimal
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n} {Z : Ω → EuclideanSpace ℝ m}
    (hX : MeasureTheory.MemLp X 2 μ) (hZ : MeasureTheory.MemLp Z 2 μ)
    (h_covZ : IsUnit (covarianceMatrix μ Z).det) :
    IsMinOn (minimumVarianceLinearObjective μ X) (minimumVarianceLinearAdmissibleSet μ Z)
      (covarianceFormulaEstimator μ X Z) :=
  (isMinimumVarianceLinearEstimator hX hZ h_covZ).optimal

end covarianceFormulaEstimator

end

end ProbabilityTheory
