/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import ReasLib.Probability.Likelihood
public import ReasLib.Probability.Moments.Empirical
import ReasLib.Analysis.SpecialFunctions.Logarithm
import ReasLib.Probability.Distributions.Gaussian
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian sample likelihood

For a finite sample with a common Gaussian mean and variance, the likelihood is a product
of densities. At positive variance its logarithm is expressed in terms of the sample size,
the variance, and the sum of squared deviations from the mean.

With fixed variance the sample mean maximizes the likelihood. With fixed mean, the average
squared deviation from that mean maximizes the likelihood over positive variances whenever
the average is positive.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 4.
-/

public section

noncomputable section

open scoped BigOperators

namespace ProbabilityTheory

universe u

variable {ι : Type u} [Fintype ι]

/-- The product of real Gaussian densities evaluated at the observations of a finite sample under
a common mean and positive variance. For nonpositive variance the likelihood is zero. -/
@[expose]
def gaussianSampleLikelihood (d : ι → ℝ) (mean variance : ℝ) : ℝ :=
  if hvariance : 0 < variance then
    ∏ i, ProbabilityTheory.gaussianPDFReal mean ⟨variance, le_of_lt hvariance⟩ (d i)
  else
    0

/-- The defining finite-product formula for `gaussianSampleLikelihood`. -/
theorem gaussianSampleLikelihood_def (d : ι → ℝ) (mean variance : ℝ) :
    gaussianSampleLikelihood d mean variance =
      if hvariance : 0 < variance then
        ∏ i, ProbabilityTheory.gaussianPDFReal mean ⟨variance, le_of_lt hvariance⟩ (d i)
      else
        0 := by
  rfl

/-- The Gaussian likelihood of a finite real sample is strictly positive at every mean when
the variance is positive. -/
lemma gaussianSampleLikelihood_pos (d : ι → ℝ) (mean variance : ℝ) (hvariance : 0 < variance) :
    0 < gaussianSampleLikelihood d mean variance := by
  let v : NNReal := ⟨variance, le_of_lt hvariance⟩
  have hvnn : v ≠ 0 := by
    intro h
    exact hvariance.ne' (congrArg NNReal.toReal h)
  -- In the positive-variance branch every Gaussian pdf factor is positive.
  rw [gaussianSampleLikelihood_def, dite_eq_left hvariance]
  refine Finset.prod_pos ?_
  intro i hi
  simpa [v] using ProbabilityTheory.gaussianPDFReal_pos mean v (d i) hvnn

/-- At positive variance, the Gaussian sample log-likelihood is a normalization term depending
on the sample size and variance minus the residual sum of squares divided by twice the variance. -/
lemma log_gaussianSampleLikelihood_eq (d : ι → ℝ) (mean variance : ℝ) (hvariance : 0 < variance) :
    Real.log (gaussianSampleLikelihood d mean variance)
      = -(Fintype.card ι : ℝ) * Real.log (2 * Real.pi * variance) / 2
          - (∑ i, (d i - mean) ^ 2) / (2 * variance) := by
  have hvnn : (⟨variance, le_of_lt hvariance⟩ : NNReal) ≠ 0 := by
    intro h
    exact hvariance.ne' (congrArg NNReal.toReal h)
  -- Convert the product likelihood into a sum of pointwise log-densities.
  rw [gaussianSampleLikelihood_def, dite_eq_left hvariance, Real.log_prod]
  · calc
      ∑ i,
          Real.log (ProbabilityTheory.gaussianPDFReal mean ⟨variance, le_of_lt hvariance⟩ (d i))
          = ∑ i,
              (-(Real.log (2 * Real.pi * variance)) / 2
                + (-(d i - mean) ^ 2 / (2 * variance))) := by
              apply Finset.sum_congr rfl
              intro i hi
              simpa using log_gaussianPDFReal (d i) mean variance hvariance
      _ = ∑ i, (-(Real.log (2 * Real.pi * variance)) / 2)
            + ∑ i, (-(d i - mean) ^ 2 / (2 * variance)) := by
            rw [Finset.sum_add_distrib]
      _ = (Fintype.card ι : ℝ) * (-(Real.log (2 * Real.pi * variance)) / 2)
            + ∑ i, (-(d i - mean) ^ 2 / (2 * variance)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = -(Fintype.card ι : ℝ) * Real.log (2 * Real.pi * variance) / 2
            - (∑ i, (d i - mean) ^ 2) / (2 * variance) := by
            have hsumNeg :
                ∑ i, (-(d i - mean) ^ 2 / (2 * variance))
                  = -(∑ i, (d i - mean) ^ 2) / (2 * variance) := by
              rw [← Finset.sum_div, Finset.sum_neg_distrib]
            rw [hsumNeg]
            ring
  · intro i hi
    exact (ProbabilityTheory.gaussianPDFReal_pos _ _ _ hvnn).ne'

variable [Nonempty ι]

/-- For a finite nonempty real sample and a fixed mean, the Gaussian log-likelihood at positive
variance `v` is a constant minus half the sample size times `log v + a / v`, where `a` is the
mean squared deviation from the fixed mean. -/
lemma log_gaussianSampleLikelihood_variance_eq
    (mean : ℝ) (d : ι → ℝ) (variance : ℝ) (hvariance : 0 < variance) :
    ProbabilityTheory.logLikelihood
        (fun variance' ↦ gaussianSampleLikelihood d mean variance') variance
      = -(Fintype.card ι : ℝ) * Real.log (2 * Real.pi) / 2
          - ((Fintype.card ι : ℝ) / 2)
              * (Real.log variance + meanSquaredDeviation mean d / variance) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ‹Nonempty ι›))
  have htwopi : (2 * Real.pi : ℝ) ≠ 0 := by
    positivity
  have hlogmul :
      Real.log (2 * Real.pi * variance) = Real.log (2 * Real.pi) + Real.log variance :=
    Real.log_mul htwopi hvariance.ne'
  -- Rewrite the generic log-likelihood form so that the optimized scalar becomes explicit.
  rw [ProbabilityTheory.logLikelihood_apply,
    log_gaussianSampleLikelihood_eq d mean variance hvariance]
  rw [hlogmul, meanSquaredDeviation_eq_sum_div_card]
  field_simp [hcard, hvariance.ne']
  ring

/-- For a finite nonempty Gaussian sample with fixed positive variance, the sample mean
maximizes the likelihood over the common mean. At nonpositive variance the likelihood is
identically zero, so the sample mean still maximizes it. -/
theorem isMLE_gaussianSampleLikelihood_sampleMean (d : ι → ℝ) (variance : ℝ) :
    ProbabilityTheory.IsMLE (fun mean ↦ gaussianSampleLikelihood d mean variance) (sampleMean d) := by
  by_cases hvariance : 0 < variance
  · -- At positive variance, compare the log-likelihoods.
    rw [ProbabilityTheory.isMLE_iff_isMaxOn_logLikelihood]
    · rw [isMaxOn_univ_iff]
      intro mean
      simp only [ProbabilityTheory.logLikelihood_apply]
      -- Compare the quadratic losses using the completed-square identity.
      rw [log_gaussianSampleLikelihood_eq d mean variance hvariance]
      rw [log_gaussianSampleLikelihood_eq d (sampleMean d) variance hvariance]
      have hquad :
          ∑ i, (d i - sampleMean d) ^ 2 ≤ ∑ i, (d i - mean) ^ 2 := by
        rw [sum_sub_sq_eq_sum_sub_sampleMean_sq_add d mean]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))
      have hdiv :
          (∑ i, (d i - sampleMean d) ^ 2) / (2 * variance)
            ≤ (∑ i, (d i - mean) ^ 2) / (2 * variance) := by
        exact div_le_div_of_nonneg_right hquad (by positivity)
      exact sub_le_sub_left hdiv _
    · intro mean
      exact gaussianSampleLikelihood_pos d mean variance hvariance
  · -- Outside the positive-variance regime the likelihood is identically zero.
    rw [ProbabilityTheory.isMLE_iff, isMaxOn_univ_iff]
    intro mean
    simp only [gaussianSampleLikelihood_def, dite_eq_right hvariance, le_refl]

/-- For a finite nonempty Gaussian sample with fixed mean, the mean squared deviation from
that mean maximizes the likelihood over positive variances, provided the deviation average
is strictly positive. -/
theorem isMLEOn_gaussianSampleLikelihood_meanSquaredDeviation (mean : ℝ) (d : ι → ℝ)
    (hvariance : 0 < meanSquaredDeviation mean d) :
    ProbabilityTheory.IsMLEOn (fun variance ↦ gaussianSampleLikelihood d mean variance)
      (Set.Ioi (0 : ℝ))
      (meanSquaredDeviation mean d) := by
  rw [ProbabilityTheory.isMLEOn_iff_isMaxOn_logLikelihood]
  · refine ⟨hvariance, ?_⟩
    rw [isMaxOn_iff]
    intro variance hvariance_mem
    have hvariance' : 0 < variance := hvariance_mem
    -- Reduce the comparison to the scalar inequality for `log v + a / v`.
    change
      ProbabilityTheory.logLikelihood
          (fun variance' ↦ gaussianSampleLikelihood d mean variance') variance
        ≤ ProbabilityTheory.logLikelihood
            (fun variance' ↦ gaussianSampleLikelihood d mean variance')
            (meanSquaredDeviation mean d)
    rw [log_gaussianSampleLikelihood_variance_eq mean d variance hvariance']
    rw [log_gaussianSampleLikelihood_variance_eq mean d (meanSquaredDeviation mean d) hvariance]
    have hscalar :
        Real.log (meanSquaredDeviation mean d) + 1
          ≤ Real.log variance + meanSquaredDeviation mean d / variance := by
      exact
        Real.log_add_one_le_log_add_div (meanSquaredDeviation mean d) variance hvariance hvariance'
    have hself : meanSquaredDeviation mean d / meanSquaredDeviation mean d = 1 := by
      exact div_self hvariance.ne'
    rw [hself]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hscalar (by positivity)) _
  · intro variance hvariance_mem
    exact gaussianSampleLikelihood_pos d mean variance hvariance_mem

end ProbabilityTheory
