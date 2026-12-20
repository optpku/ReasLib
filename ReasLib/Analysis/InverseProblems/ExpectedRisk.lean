/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.FixedMatrixRisk
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Expected risk for symmetric influence matrices

Under semidiscrete white noise, a symmetric influence matrix `A` gives
normalized trace variances involving `A ^ 2` for predictive risk and
`(A - 1) ^ 2` for residual risk. Both risks have the same deterministic
squared residual term.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
-/

public section

noncomputable section

namespace FilterRegularization

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {n : Type v} [Fintype n] [DecidableEq n]

variable {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
variable {η : Ω → EuclideanSpace ℝ n} {σ : ℝ}

/-- For symmetric influence matrix `A`, the expected predictive risk under
semidiscrete white noise is the deterministic residual risk plus the normalized
variance given by the trace of `A ^ 2`. -/
theorem expectedPredictiveRisk_eq_bias_add_trace_sq_of_isSymm
    (hη : HasSemidiscreteWhiteNoiseModel μ η σ)
    (A : Matrix n n ℝ) (gTrue : EuclideanSpace ℝ n) (hA : Matrix.IsSymm A) :
    expectedPredictiveRisk μ A gTrue η =
      predictiveRisk (regularizedResidual A gTrue) +
        (σ ^ 2 / (Fintype.card n : ℝ)) * Matrix.trace (A ^ 2) := by
  simpa only [hA.eq, pow_two] using
    expectedPredictiveRisk_eq_bias_add_trace_transpose_mul hη A gTrue

/-- For symmetric influence matrix `A`, the expected residual risk under
semidiscrete white noise is the deterministic residual risk plus the normalized
variance given by the trace of `(A - 1) ^ 2`. -/
theorem expectedResidualRisk_eq_bias_add_trace_sub_one_sq_of_isSymm
    (hη : HasSemidiscreteWhiteNoiseModel μ η σ)
    (A : Matrix n n ℝ) (gTrue : EuclideanSpace ℝ n) (hA : Matrix.IsSymm A) :
    expectedResidualRisk μ A gTrue η =
      predictiveRisk (regularizedResidual A gTrue) +
        (σ ^ 2 / (Fintype.card n : ℝ)) * Matrix.trace ((A - 1) ^ 2) := by
  have hSubSymm : Matrix.IsSymm (A - 1) := hA.sub Matrix.isSymm_one
  simpa only [hSubSymm.eq, pow_two] using
    expectedResidualRisk_eq_bias_add_trace_transpose_mul hη A gTrue

end FilterRegularization

end
