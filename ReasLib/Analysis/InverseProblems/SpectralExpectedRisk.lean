/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.ExpectedRisk
public import ReasLib.Analysis.InverseProblems.SpectralRepresentation

/-!
# Spectral formulas for expected predictive and residual risk

With compatible forward and reconstruction factorizations under semidiscrete
white noise, both expected risks have the same bias sum in the right singular
coordinates of the true solution. The variance term for predictive risk sums
squared filter weights, while the residual risk sums their squared deviations
from one. Both variance terms are scaled by the noise variance divided by
the data dimension.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

public section

open scoped BigOperators Matrix

namespace FilterRegularization

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {n : Type v} [Fintype n] [DecidableEq n]
variable {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
variable {K R U V : Matrix n n ℝ} {w : ℝ → ℝ} {s : n → ℝ}
variable {fTrue : EuclideanSpace ℝ n} {η : Ω → EuclideanSpace ℝ n} {σ : ℝ}

/-- Under semidiscrete white noise and matching forward and reconstruction
factorizations, the expected predictive risk is the spectral bias sum in the
right singular coordinates plus the normalized sum of squared filter weights
times the noise variance. -/
theorem expectedPredictiveRisk_eq_spectralSum
    (hη : HasSemidiscreteWhiteNoiseModel μ η σ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hR : HasReconstructionSpectralRep R U V w s) :
    expectedPredictiveRisk μ (influenceMatrix K R) (K.toEuclideanLin fTrue) η =
      (1 / (Fintype.card n : ℝ)) *
          ∑ i : n, (w (s i ^ 2) - 1) ^ 2 * s i ^ 2 * (((Vᵀ).toEuclideanLin fTrue) i) ^ 2 +
        (σ ^ 2 / (Fintype.card n : ℝ)) * ∑ i : n, (w (s i ^ 2)) ^ 2 := by
  have hA := hR.influenceMatrix hK
  rw [expectedPredictiveRisk_eq_bias_add_trace_sq_of_isSymm hη _ _ hA.isSymm,
    hA.predictiveRisk_residual_forward_eq_sum hR.orthogonalV hK, hA.trace_sq_eq_sum]

/-- Under semidiscrete white noise and matching forward and reconstruction
factorizations, the expected residual risk is the spectral bias sum in the
right singular coordinates plus the normalized sum of squared filter deviations
from one times the noise variance. -/
theorem expectedResidualRisk_eq_spectralSum
    (hη : HasSemidiscreteWhiteNoiseModel μ η σ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hR : HasReconstructionSpectralRep R U V w s) :
    expectedResidualRisk μ (influenceMatrix K R) (K.toEuclideanLin fTrue) η =
      (1 / (Fintype.card n : ℝ)) *
          ∑ i : n, (w (s i ^ 2) - 1) ^ 2 * s i ^ 2 * (((Vᵀ).toEuclideanLin fTrue) i) ^ 2 +
        (σ ^ 2 / (Fintype.card n : ℝ)) * ∑ i : n, (w (s i ^ 2) - 1) ^ 2 := by
  have hA := hR.influenceMatrix hK
  rw [expectedResidualRisk_eq_bias_add_trace_sub_one_sq_of_isSymm hη _ _ hA.isSymm,
    hA.predictiveRisk_residual_forward_eq_sum hR.orthogonalV hK, hA.trace_sub_one_sq_eq_sum]

end FilterRegularization
