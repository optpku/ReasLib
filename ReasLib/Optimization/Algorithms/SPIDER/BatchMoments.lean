/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.StochasticOracle
public import ReasLib.Probability.Moments.BatchMeanSquare
import Mathlib.Tactic.Ring

/-!
# Second-moment bounds for SPIDER batches

A refresh batch averages independent, centered sample-gradient errors at a fixed
point. Its squared norm is integrable, and its expectation is bounded by the
oracle noise variance divided by the batch size.

An update batch uses the same sample at each of two fixed points before taking
the gradient difference. After centering, the batch adds to the squared norm of
a deterministic error at most the squared mean-square Lipschitz constant times
the squared distance between the two points, divided by the batch size.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SPIDER

universe u v

variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {region : Set (EuclideanSpace ℝ (Fin n))}
variable {oracle : EqualityConstrained.StochasticOracle f region ν}

omit [IsProbabilityMeasure P] in
/-- At a fixed point in the oracle region, an
independent refresh batch has integrable squared centered error bounded by the
oracle noise variance divided by the batch size. -/
theorem refreshBatchMeanSquare_le
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ region)
    (sample : ℕ → Ω → Ξ) (batch : ℕ+)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (sample i) ν P)
    (hindependent : ProbabilityTheory.iIndepFun sample P) :
    Integrable (fun ω ↦
      ‖(batch : ℝ)⁻¹ • ∑ i ∈ Finset.range batch,
        (oracle.sampleGradient x (sample i ω) - gradient f x)‖ ^ 2) P ∧
      (∫ ω, ‖(batch : ℝ)⁻¹ • ∑ i ∈ Finset.range batch,
        (oracle.sampleGradient x (sample i ω) - gradient f x)‖ ^ 2 ∂P) ≤
          (oracle.noiseLevel : ℝ) ^ 2 / (batch : ℝ) := by
  have hunbiased := oracle.unbiased_spec x hx
  have hvariance := oracle.variance_spec x hx
  have hcentered : Integrable
      (fun ξ ↦ oracle.sampleGradient x ξ - gradient f x) ν :=
    hunbiased.1.sub (integrable_const _)
  have hcenteredMean :
      (∫ ξ, oracle.sampleGradient x ξ - gradient f x ∂ν) = 0 := by
    -- Unbiasedness centers each sample-gradient error.
    rw [integral_sub hunbiased.1 (integrable_const _), hunbiased.2, integral_const]
    simp
  -- The abstract batch calculation supplies both integrability and the sharp
  -- inverse-batch second-moment bound.
  exact independentBatchMeanSquare_le
    (fun ξ ↦ oracle.sampleGradient x ξ - gradient f x) sample batch
      hlaw hindependent hcentered hcenteredMean hvariance.1
        ((oracle.noiseLevel : ℝ) ^ 2) hvariance.2

/-- At two fixed points in the oracle region, a
fresh update batch adds a centered innovation whose mean square is controlled
by the oracle mean-square Lipschitz constant. -/
theorem updateBatchMeanSquare_le
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ region)
    (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ region)
    (a : EuclideanSpace ℝ (Fin n))
    (sample : ℕ → Ω → Ξ) (batch : ℕ+)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (sample i) ν P)
    (hindependent : ProbabilityTheory.iIndepFun sample P) :
    Integrable (fun ω ↦
      ‖a + (batch : ℝ)⁻¹ • ∑ i ∈ Finset.range batch,
        ((oracle.sampleGradient x (sample i ω) -
            oracle.sampleGradient y (sample i ω)) -
          (gradient f x - gradient f y))‖ ^ 2) P ∧
      (∫ ω, ‖a + (batch : ℝ)⁻¹ • ∑ i ∈ Finset.range batch,
        ((oracle.sampleGradient x (sample i ω) -
            oracle.sampleGradient y (sample i ω)) -
          (gradient f x - gradient f y))‖ ^ 2 ∂P) ≤
        ‖a‖ ^ 2 + (oracle.meanSquareLipschitz : ℝ) ^ 2 / (batch : ℝ) *
          ‖x - y‖ ^ 2 := by
  let difference : Ξ → EuclideanSpace ℝ (Fin n) := fun ξ ↦
    oracle.sampleGradient x ξ - oracle.sampleGradient y ξ
  let meanDifference : EuclideanSpace ℝ (Fin n) := gradient f x - gradient f y
  let centered : Ξ → EuclideanSpace ℝ (Fin n) := fun ξ ↦
    difference ξ - meanDifference
  have hxUnbiased := oracle.unbiased_spec x hx
  have hyUnbiased := oracle.unbiased_spec y hy
  have hdifference : Integrable difference ν := by
    exact hxUnbiased.1.sub hyUnbiased.1
  have hdifferenceMean : (∫ ξ, difference ξ ∂ν) = meanDifference := by
    simp only [difference, meanDifference]
    rw [integral_sub hxUnbiased.1 hyUnbiased.1, hxUnbiased.2, hyUnbiased.2]
  have hlipschitz := oracle.meanSquareLipschitz_spec x hx y hy
  have hcenteredSquare := centeredMeanSquare_le difference meanDifference
    hdifference hdifferenceMean hlipschitz.1
      ((oracle.meanSquareLipschitz : ℝ) ^ 2 * ‖x - y‖ ^ 2) hlipschitz.2
  have hcentered : Integrable centered ν := by
    exact hdifference.sub (integrable_const _)
  have hcenteredMean : (∫ ξ, centered ξ ∂ν) = 0 := by
    simp only [centered]
    rw [integral_sub hdifference (integrable_const _), hdifferenceMean, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, sub_self]
  have hshifted := independentBatchShiftedMeanSquare_le centered sample batch hlaw
    hindependent hcentered hcenteredMean hcenteredSquare.1
      ((oracle.meanSquareLipschitz : ℝ) ^ 2 * ‖x - y‖ ^ 2)
      hcenteredSquare.2 a
  refine ⟨by simpa only [centered, difference, meanDifference] using hshifted.1, ?_⟩
  calc
    (∫ ω, ‖a + (batch : ℝ)⁻¹ • ∑ i ∈ Finset.range batch,
        ((oracle.sampleGradient x (sample i ω) -
            oracle.sampleGradient y (sample i ω)) -
          (gradient f x - gradient f y))‖ ^ 2 ∂P) ≤
        ‖a‖ ^ 2 + ((oracle.meanSquareLipschitz : ℝ) ^ 2 * ‖x - y‖ ^ 2) /
          (batch : ℝ) := by
      simpa only [centered, difference, meanDifference] using hshifted.2
    _ = ‖a‖ ^ 2 + (oracle.meanSquareLipschitz : ℝ) ^ 2 / (batch : ℝ) *
          ‖x - y‖ ^ 2 := by ring

end SPIDER

end
