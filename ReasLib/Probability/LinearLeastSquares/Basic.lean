/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Order.Filter.Extr
public import ReasLib.Probability.LinearEstimation
public import ReasLib.Probability.SquaredError

/-!
# Linear least-squares objectives and estimators

A coefficient matrix gives a linear prediction of a Euclidean random vector from another.
Optimality requires square-integrable inputs and minimizes the mean-squared prediction error
over all coefficient matrices.
-/

public section

noncomputable section

open scoped ProbabilityTheory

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

end

end MinimumVarianceLinear
end ProbabilityTheory
