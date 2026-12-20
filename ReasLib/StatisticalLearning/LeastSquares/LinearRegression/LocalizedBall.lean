/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.StatisticalLearning.LeastSquares.LinearRegression.DesignMatrix
import ReasLib.StatisticalLearning.CoveringNumber

/-!
# Localized Ball for Linear Regression

This file relates empirical localization of linear predictors to the design matrix
and studies the covering number and diameter of the sample evaluation image.

## Main Definitions

* `linearLocalizedBall`: The localized ball B_n(δ) = {g ∈ F : ‖g‖_n ≤ δ}
* `linearLocalizedBallImage`: The empirical image of the localized ball
* `linearCoveringNumber`: The covering number for linear regression in empirical space

## Main Results

* `mem_linearLocalizedBall_iff`: Membership via the design matrix for a nonempty sample
* `zero_mem_linearLocalizedBall`: Zero is in the localized ball at a nonnegative radius
* `linearLocalizedBallImage_eq`: Characterization of the empirical image
* `diam_linearLocalizedBallImage_le`: Diameter bound of 2δ

-/

open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal InnerProductSpace

namespace LeastSquares

variable {n d : ℕ}

/-! ## Localized Ball for Linear Regression

Shifting the linear predictor class by one of its members leaves the class unchanged.
For g in this class, g(·) = ⟨u, ·⟩ for some u ∈ ℝ^d.
The empirical norm satisfies ‖g‖_n² = n⁻¹ · ‖Xu‖₂².
For n > 0, this gives ‖g‖_n ≤ δ ⟺ ‖Xu‖₂ ≤ δ√n.
-/

/-- The localized ball for linear regression: B_n(δ) = {g ∈ F : ‖g‖_n ≤ δ} -/
def linearLocalizedBall (n d : ℕ) (δ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Set ((EuclideanSpace ℝ (Fin d)) → ℝ) :=
  localizedBall (linearPredictorClass d) δ x

/-- For a nonempty sample `x`, the predictor with coefficient `θ` is in the localized
ball of radius `δ` exactly when its Euclidean design norm is at most δ√n. -/
theorem mem_linearLocalizedBall_iff (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    (fun z => ⟪θ, z⟫_ℝ) ∈ linearLocalizedBall n d δ x ↔
    ‖designMatrixMul x θ‖ ≤ δ * Real.sqrt n := by
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [linearLocalizedBall, mem_localizedBall, empiricalNorm_linear x θ, Real.sqrt_inv,
    inv_mul_eq_div, div_le_iff₀ hsqrt_pos]
  exact and_iff_right ⟨θ, rfl⟩

/-- The zero predictor belongs to the localized ball at every nonnegative radius `δ`. -/
lemma zero_mem_linearLocalizedBall (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 ≤ δ) :
    (fun _ => (0 : ℝ)) ∈ linearLocalizedBall n d δ x := by
  unfold linearLocalizedBall localizedBall
  simp only [Set.mem_sep_iff]
  constructor
  · exact zero_mem_linearPredictorClass
  · change empiricalNorm n (0 : Fin n → ℝ) ≤ δ
    calc empiricalNorm n (0 : Fin n → ℝ) = 0 := empiricalNorm_zero n
      _ ≤ δ := hδ

/-! ## Covering Number in Empirical Space

The covering number N_δ(s) is the minimum number of closed balls of radius s
with centers in the ambient empirical space that cover the evaluation image.
It is ⊤ if no finite cover exists.
-/

/-- The empirical image of the localized ball for linear regression -/
def linearLocalizedBallImage (n d : ℕ) (δ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Set (EmpiricalSpace n) :=
  empiricalMetricImage n x '' linearLocalizedBall n d δ x

/-- The linear localized ball image is the image of the localized linear predictor class
under empirical evaluation on the sample. -/
lemma linearLocalizedBallImage_eq_empiricalImage (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    linearLocalizedBallImage n d δ x =
    empiricalMetricImage n x '' localizedBall (linearPredictorClass d) δ x := by
  unfold linearLocalizedBallImage linearLocalizedBall
  rfl

/-- The external covering number of the localized evaluation image, using closed balls
of real radius `s` with centers in the ambient empirical space. -/
noncomputable def linearCoveringNumber (n d : ℕ) (s δ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    WithTop ℕ :=
  _root_.coveringNumber s (linearLocalizedBallImage n d δ x)

/-- For a nonempty sample `x`, the empirical image of the localized ball consists of
the evaluations of coefficients whose Euclidean design norms are at most δ√n. -/
theorem linearLocalizedBallImage_eq (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    linearLocalizedBallImage n d δ x =
    {v : EmpiricalSpace n | ∃ θ : EuclideanSpace ℝ (Fin d),
      ‖designMatrixMul x θ‖ ≤ δ * Real.sqrt n ∧
      v = fun i => ⟪θ, x i⟫_ℝ} := by
  unfold linearLocalizedBallImage
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, hg, rfl⟩
    change g ∈ localizedBall (linearPredictorClass d) δ x at hg
    obtain ⟨θ, rfl⟩ := (mem_localizedBall.mp hg).1
    exact ⟨θ, (mem_linearLocalizedBall_iff hn x δ θ).mp hg, rfl⟩
  · rintro ⟨θ, hnorm, rfl⟩
    exact ⟨fun z => ⟪θ, z⟫_ℝ, (mem_linearLocalizedBall_iff hn x δ θ).mpr hnorm, rfl⟩

/-- Zero is in the empirical image when δ ≥ 0 -/
lemma zero_mem_linearLocalizedBallImage (x : Fin n → EuclideanSpace ℝ (Fin d))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (0 : EmpiricalSpace n) ∈ linearLocalizedBallImage n d δ x := by
  unfold linearLocalizedBallImage
  use fun _ => (0 : ℝ)
  constructor
  · exact zero_mem_linearLocalizedBall x hδ
  · rfl

/-- The localized ball image is nonempty when δ ≥ 0 -/
lemma linearLocalizedBallImage_nonempty (x : Fin n → EuclideanSpace ℝ (Fin d))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (linearLocalizedBallImage n d δ x).Nonempty :=
  ⟨0, zero_mem_linearLocalizedBallImage x hδ⟩

/-- For a nonempty sample and nonnegative radius `δ`, the empirical diameter of the
localized ball image is at most 2δ. -/
theorem diam_linearLocalizedBallImage_le (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 ≤ δ) :
    Metric.diam (linearLocalizedBallImage n d δ x) ≤ 2 * δ := by
  have hsubset : linearLocalizedBallImage n d δ x ⊆ Metric.closedBall (0 : EmpiricalSpace n) δ := by
    rintro _ ⟨g, hg, rfl⟩
    change g ∈ localizedBall (linearPredictorClass d) δ x at hg
    rw [Metric.mem_closedBall]
    change dist (empiricalMetricImage n x g) (empiricalMetricImage n x (fun _ => 0)) ≤ δ
    rw [dist_empiricalMetricImage]
    simpa only [sub_zero] using (mem_localizedBall.mp hg).2
  exact Metric.diam_le_of_subset_closedBall hδ hsubset

end LeastSquares
