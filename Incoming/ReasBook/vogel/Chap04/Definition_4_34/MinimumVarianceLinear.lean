/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.LinearLeastSquares.Basic

/-!
# Minimum variance linear estimation

Definition 4.34 characterizes a minimum variance linear estimator by finite second moments
of the target and observed vectors and a coefficient matrix that minimizes the mean-squared
prediction error among all real coefficient matrices.
-/

open scoped ProbabilityTheory

namespace ProbabilityTheory.MinimumVarianceLinear

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω]
variable {n : Type v} [Fintype n]
variable {m : Type w} [Fintype m]

#check (_root_.ProbabilityTheory.MinimumVarianceLinear.HasFiniteSecondMoments :
  (μ : MeasureTheory.Measure Ω) → (X : Ω → EuclideanSpace ℝ n) →
    (Z : Ω → EuclideanSpace ℝ m) → Prop)

#check (_root_.ProbabilityTheory.MinimumVarianceLinear.hasFiniteSecondMoments_iff :
  ∀ (μ : MeasureTheory.Measure Ω) (X : Ω → EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m),
    HasFiniteSecondMoments μ X Z ↔ MeasureTheory.MemLp X 2 μ ∧ MeasureTheory.MemLp Z 2 μ)

variable [DecidableEq m]

#check (_root_.ProbabilityTheory.MinimumVarianceLinear.coefficientObjective :
  (μ : MeasureTheory.Measure Ω) → (X : Ω → EuclideanSpace ℝ n) →
    (Z : Ω → EuclideanSpace ℝ m) → (B : Matrix n m ℝ) → ℝ)

#check (_root_.ProbabilityTheory.MinimumVarianceLinear.coefficientObjective_def :
  ∀ (μ : MeasureTheory.Measure Ω) (X : Ω → EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) (B : Matrix n m ℝ),
    coefficientObjective μ X Z B = μ[fun ω ↦ ‖linearEstimator B Z ω - X ω‖ ^ 2])

#check (_root_.ProbabilityTheory.MinimumVarianceLinear.IsOptimalCoefficient :
  (μ : MeasureTheory.Measure Ω) → (X : Ω → EuclideanSpace ℝ n) →
    (Z : Ω → EuclideanSpace ℝ m) → (B : Matrix n m ℝ) → Prop)

#check (_root_.ProbabilityTheory.MinimumVarianceLinear.isOptimalCoefficient_iff :
  ∀ (μ : MeasureTheory.Measure Ω) (X : Ω → EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) (B : Matrix n m ℝ),
    IsOptimalCoefficient μ X Z B ↔
      HasFiniteSecondMoments μ X Z ∧ IsMinOn (coefficientObjective μ X Z) Set.univ B)

#check (_root_.ProbabilityTheory.MinimumVarianceLinear.IsOptimalCoefficient.hasFiniteSecondMoments :
  ∀ {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n}
    {Z : Ω → EuclideanSpace ℝ m} {B : Matrix n m ℝ},
    IsOptimalCoefficient μ X Z B → HasFiniteSecondMoments μ X Z)

#check (_root_.ProbabilityTheory.MinimumVarianceLinear.IsOptimalCoefficient.isMinOn :
  ∀ {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n}
    {Z : Ω → EuclideanSpace ℝ m} {B : Matrix n m ℝ},
    IsOptimalCoefficient μ X Z B → IsMinOn (coefficientObjective μ X Z) Set.univ B)

/- vogel | Chap04.Definition_4_34 | ComputationalMethodsInverseProblems_Vogel_2002.Chap04.Definition_4_34.MinimumVarianceLinear

Definition 4.34. Under the finite-second-moment hypotheses on `X` and `Z`, an estimator
`Xhat` is a minimum variance linear estimator of `X` from `Z` when it is `linearEstimator B Z`
for some optimal coefficient matrix `B`.
-/
#check (_root_.ProbabilityTheory.MinimumVarianceLinear.IsEstimator :
  (μ : MeasureTheory.Measure Ω) → (X : Ω → EuclideanSpace ℝ n) →
    (Z : Ω → EuclideanSpace ℝ m) → (Xhat : Ω → EuclideanSpace ℝ n) → Prop)

#check (_root_.ProbabilityTheory.MinimumVarianceLinear.isEstimator_iff :
  ∀ (μ : MeasureTheory.Measure Ω) (X : Ω → EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) (Xhat : Ω → EuclideanSpace ℝ n),
    IsEstimator μ X Z Xhat ↔
      ∃ B : Matrix n m ℝ, Xhat = linearEstimator B Z ∧ IsOptimalCoefficient μ X Z B)

#check (_root_.ProbabilityTheory.MinimumVarianceLinear.IsEstimator.hasFiniteSecondMoments :
  ∀ {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n}
    {Z : Ω → EuclideanSpace ℝ m} {Xhat : Ω → EuclideanSpace ℝ n},
    IsEstimator μ X Z Xhat → HasFiniteSecondMoments μ X Z)

end ProbabilityTheory.MinimumVarianceLinear
