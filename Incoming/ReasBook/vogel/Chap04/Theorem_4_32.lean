/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.GaussMarkov

/-!
# Gauss–Markov estimation in a linear observation model

The Gauss–Markov estimator is best linear unbiased for an injective design and
centered, square-integrable noise with nonsingular covariance.
-/

open scoped ProbabilityTheory

universe u v w

/- vogel | Chap04.Theorem_4_32 | ComputationalMethodsInverseProblems_Vogel_2002.Chap04.Theorem_4_32
thm_4_32 (Theorem 4.32, Gauss–Markov). Under the linear observation model
`Z = fun ω ↦ K.toEuclideanLin x + N ω` with zero-mean, square-integrable noise of
covariance `C_N`, nonsingular `C_N`, and full-rank `K`, the estimator
`linearEstimator (LinearGaussian.gaussMarkovOperator K C_N) Z` is a best linear
unbiased estimator of `x` from `Z`.
-/
#check (_root_.ProbabilityTheory.LinearModel.isBestLinearUnbiasedEstimator_gaussMarkov :
  ∀ {Ω : Type u} [MeasurableSpace Ω]
    {n : Type v} [Fintype n] [DecidableEq n]
    {m : Type w} [Fintype m] [DecidableEq m]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {x : EuclideanSpace ℝ n} {K : Matrix m n ℝ} {C_N : Matrix m m ℝ}
    {N Z : Ω → EuclideanSpace ℝ m},
    Function.Injective K.toEuclideanLin →
    IsUnit C_N →
    MeasureTheory.MemLp N 2 μ →
    μ[N] = (0 : EuclideanSpace ℝ m) →
    ProbabilityTheory.covarianceMatrix μ N = C_N →
    (Z = fun ω ↦ K.toEuclideanLin x + N ω) →
    ProbabilityTheory.LinearModel.IsBestLinearUnbiasedEstimator K μ x Z
      (ProbabilityTheory.linearEstimator (LinearGaussian.gaussMarkovOperator K C_N) Z))
