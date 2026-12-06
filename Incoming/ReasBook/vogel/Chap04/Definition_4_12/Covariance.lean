/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.Moments.CoordinateCovariance

/-!
# Coordinate covariance matrices

The covariance matrix collects centered covariances of the coordinates of one real random
vector. The cross-covariance matrix collects centered covariances between the coordinates of
two real random vectors.
-/

open scoped ProbabilityTheory

universe u v w

/- vogel | Chap04.Definition_4_12 | ComputationalMethodsInverseProblems_Vogel_2002.Chap04.Definition_4_12.Covariance
The centered covariance matrix has entries
`cov[fun ω ↦ X ω i, fun ω ↦ X ω j; μ]`.
-/
#check (@_root_.ProbabilityTheory.covarianceMatrix :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v},
    MeasureTheory.Measure Ω → (Ω → EuclideanSpace ℝ n) → Matrix n n ℝ)

#check (@_root_.ProbabilityTheory.covarianceMatrix_apply :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} {μ : MeasureTheory.Measure Ω}
    {X : Ω → EuclideanSpace ℝ n} (i j : n),
    _root_.ProbabilityTheory.covarianceMatrix μ X i j =
      cov[fun ω ↦ X ω i, fun ω ↦ X ω j; μ])

/- The centered cross-covariance matrix of `X` and `Z` has entries
`cov[fun ω ↦ X ω i, fun ω ↦ Z ω j; μ]`. -/
#check (@_root_.ProbabilityTheory.crossCovarianceMatrix :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} {m : Type w},
    MeasureTheory.Measure Ω → (Ω → EuclideanSpace ℝ n) →
      (Ω → EuclideanSpace ℝ m) → Matrix n m ℝ)

#check (@_root_.ProbabilityTheory.crossCovarianceMatrix_apply :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} {m : Type w} {μ : MeasureTheory.Measure Ω}
    {X : Ω → EuclideanSpace ℝ n} {Z : Ω → EuclideanSpace ℝ m} (i : n) (j : m),
    _root_.ProbabilityTheory.crossCovarianceMatrix μ X Z i j =
      cov[fun ω ↦ X ω i, fun ω ↦ Z ω j; μ])
