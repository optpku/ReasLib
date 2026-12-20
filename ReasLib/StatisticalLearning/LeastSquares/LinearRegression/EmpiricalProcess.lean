/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.StatisticalLearning.LeastSquares.LinearRegression.LocalizedBall
import ReasLib.StatisticalLearning.LeastSquares.DudleyApplication

/-!
# Empirical Process Properties for Linear Predictors

This file proves integrability and measurability properties of empirical processes
restricted to the linear predictor class.

## Main Results

* `linear_innerProductProcess_continuous`: Inner product process is continuous on localized ball image
* `linear_empiricalProcess_sup_integrable_pos`: Supremum of the process is integrable
* `linear_empiricalProcess_sup_integrable_neg`: Supremum of the pointwise negated process is integrable

-/

open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set GaussianMeasure
open scoped NNReal ENNReal

namespace LeastSquares

variable {n d : ℕ}

/-- Inner product process is continuous when restricted to the linear localized ball image. -/
lemma linear_innerProductProcess_continuous
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (w : Fin n → ℝ) :
    Continuous (fun (v : ↥(linearLocalizedBallImage n d δ x)) => innerProductProcess n v.1 w) := by
  -- innerProductProcess is continuous on all of EmpiricalSpace n
  have hcont := innerProductProcess_continuous_v n w
  -- Restriction to a subtype is continuous if the original function is continuous
  exact hcont.comp continuous_subtype_val

/-- For a nonempty sample and positive radius, the conditional suprema of transformed
empirical correlations over the localized linear predictor class are bounded above at
each weight vector when the transform is bounded above by absolute value. -/
lemma linear_empiricalProcess_bddAbove (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    (transform : ℝ → ℝ) (h_transform : ∀ y, transform y ≤ |y|) (w : Fin n → ℝ) :
    BddAbove (Set.range fun g => ⨆ (_ : g ∈ localizedBall (linearPredictorClass d) δ x),
      transform (empiricalProcess n x g w)) := by
  exact localizedEmpiricalProcess_bddAbove hn x (linearPredictorClass d) hδ
    transform h_transform w

/-- For a nonempty sample and positive radius, the supremum of transformed empirical
correlations over the localized linear predictor class is almost everywhere strongly
measurable under standard Gaussian product measure when the transform is continuous
and bounded above by absolute value. Lower semicontinuity in the weights gives measurability. -/
lemma linear_empiricalProcess_sup_aestronglyMeasurable (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    (transform : ℝ → ℝ) (h_transform : ∀ y, transform y ≤ |y|)
    (h_cont : Continuous transform) :
    AEStronglyMeasurable (fun w => ⨆ g ∈ localizedBall (linearPredictorClass d) δ x,
      transform (empiricalProcess n x g w)) (stdGaussianPi n) := by
  exact (localizedEmpiricalProcess_sup_lowerSemicontinuous hn x (linearPredictorClass d) hδ
    transform h_transform h_cont).measurable.aestronglyMeasurable

/-- For a nonempty sample and positive radius, the supremum of transformed empirical
correlations over the localized linear predictor class is integrable under standard Gaussian
product measure when the transform is continuous, fixes zero, and is bounded above by absolute
value. The zero predictor makes the supremum nonnegative. -/
lemma linear_empiricalProcess_sup_integrable_of_transform (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    (transform : ℝ → ℝ) (h_transform_zero : transform 0 = 0) (h_transform_le : ∀ y, transform y ≤ |y|)
    (h_cont : Continuous transform) :
    Integrable (fun w => ⨆ g ∈ localizedBall (linearPredictorClass d) δ x,
      transform (empiricalProcess n x g w)) (stdGaussianPi n) := by
  apply localizedEmpiricalProcess_sup_integrable_of_transform hn x (linearPredictorClass d) hδ
    _ transform h_transform_zero h_transform_le h_cont
  change (fun _ => (0 : ℝ)) ∈ linearLocalizedBall n d δ x
  exact zero_mem_linearLocalizedBall x hδ.le

/-- The supremum of empirical process (positive direction) is integrable for linear predictors. -/
lemma linear_empiricalProcess_sup_integrable_pos (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun w => ⨆ g ∈ localizedBall (linearPredictorClass d) δ x,
      empiricalProcess n x g w) (stdGaussianPi n) :=
  linear_empiricalProcess_sup_integrable_of_transform hn x hδ id (by simp) le_abs_self continuous_id

/-- The supremum of the pointwise negated empirical process over localized linear predictors
is integrable under standard Gaussian product measure for a nonempty sample and positive radius. -/
lemma linear_empiricalProcess_sup_integrable_neg (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun w => ⨆ g ∈ localizedBall (linearPredictorClass d) δ x,
      -empiricalProcess n x g w) (stdGaussianPi n) :=
  linear_empiricalProcess_sup_integrable_of_transform hn x hδ Neg.neg neg_zero neg_le_abs continuous_neg

end LeastSquares
