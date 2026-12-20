/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.StatisticalLearning.MatrixInfra.MatCalc
import ReasLib.Analysis.Matrix.PositiveIntegral
import ReasLib.MeasureTheory.Integral.Jensen

/-!
# Lieb inequality for random matrices

Deterministic Lieb concavity gives a Jensen inequality for integrable positive-definite random
matrices. Exponentiating a Hermitian random matrix specializes it to the expectation of a trace
exponential.
-/

open MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]
variable {n : Type*} [Fintype n] [DecidableEq n]

namespace Matrix

/-- For Hermitian `H`, the expectation of the Lieb trace function of an almost-everywhere
positive-definite random matrix `M` is at most the Lieb trace function of the expectation of
`M`, provided both `M` and its Lieb trace composition are integrable. -/
theorem integral_liebTraceFunction_le
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Matrix n n ℝ) (M : Ω → Matrix n n ℝ)
    (hH : H.IsHermitian)
    (hM_pd : ∀ᵐ ω ∂μ, (M ω).PosDef)
    (hM_int : Integrable M μ)
    (h_lieb_int : Integrable (liebTraceFunction H ∘ M) μ) :
    ∫ ω, liebTraceFunction H (M ω) ∂μ ≤ liebTraceFunction H (∫ ω, M ω ∂μ) := by
  have hmean_mem : (∫ ω, M ω ∂μ) ∈ positiveDefiniteSymmetricMatrices n :=
    integral_posDef_of_ae hM_int hM_pd
  exact (lieb_inequality_hdp_5_4_8 H hH).le_map_integral_of_continuousWithinAt
    (continuousWithinAt_liebTraceFunction H hmean_mem) hM_pd hM_int h_lieb_int

end Matrix

namespace RMT

/-- If `Z` is Hermitian a.e., then `exp Z` lies in the positive-definite domain a.e. -/
private theorem ae_exp_mem_positiveDefiniteSymmetricMatrices
    {μ : Measure Ω} {Z : Ω → Matrix n n ℝ}
    (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsHermitian) :
    ∀ᵐ ω ∂μ, exp (Z ω) ∈ Matrix.positiveDefiniteSymmetricMatrices n := by
  filter_upwards [hZ_symm] with ω hZω
  exact Matrix.exp_posDef_of_isHermitian hZω

/-- For a probability measure, the expectation of `exp Z` is positive definite when
`Z` is Hermitian almost everywhere and `exp Z` is integrable. This gives a positive-definite
argument for the matrix logarithm. -/
theorem integral_exp_posDef_of_ae_isHermitian
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → Matrix n n ℝ}
    (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsHermitian)
    (hZ_exp_int : Integrable (fun ω => exp (Z ω)) μ) :
    (∫ ω, exp (Z ω) ∂μ).PosDef :=
  Matrix.integral_posDef_of_ae hZ_exp_int (ae_exp_mem_positiveDefiniteSymmetricMatrices hZ_symm)

/-- For almost-everywhere Hermitian `Z`, the Lieb trace function at `exp Z` equals
`tr exp(H + Z)` almost everywhere. -/
private theorem ae_liebTraceFunction_exp_eq
    {μ : Measure Ω} (H : Matrix n n ℝ) {Z : Ω → Matrix n n ℝ}
    (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsHermitian) :
    ∀ᵐ ω ∂μ,
      Matrix.liebTraceFunction H (exp (Z ω)) = Matrix.trace (exp (H + Z ω)) := by
  filter_upwards [hZ_symm] with ω hZω
  exact Matrix.liebTraceFunction_exp_eq H hZω

/-- The integral Jensen bound for the Lieb trace function at `exp Z` gives the trace
exponential bound by almost-everywhere equality when `Z` is Hermitian almost everywhere. -/
private theorem trace_exp_integral_le_of_liebTraceFunction_integral_le
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Matrix n n ℝ) (Z : Ω → Matrix n n ℝ)
    (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsHermitian)
    (h_lieb_jensen :
      ∫ ω, Matrix.liebTraceFunction H (exp (Z ω)) ∂μ ≤
        Matrix.liebTraceFunction H (∫ ω, exp (Z ω) ∂μ)) :
    ∫ ω, Matrix.trace (exp (H + Z ω)) ∂μ ≤
      Matrix.trace (exp (H + CFC.log (∫ ω, exp (Z ω) ∂μ))) := by
  calc
    ∫ ω, Matrix.trace (exp (H + Z ω)) ∂μ =
        ∫ ω, Matrix.liebTraceFunction H (exp (Z ω)) ∂μ := by
          exact integral_congr_ae ((ae_liebTraceFunction_exp_eq H hZ_symm).mono
            fun _ hω => hω.symm)
    _ ≤ Matrix.liebTraceFunction H (∫ ω, exp (Z ω) ∂μ) := h_lieb_jensen
    _ = Matrix.trace (exp (H + CFC.log (∫ ω, exp (Z ω) ∂μ))) := rfl

/-- The integral Jensen bound for the Lieb trace function at `exp Z` holds for Hermitian
`H` and almost-everywhere Hermitian `Z` when `exp Z` and `tr exp(H + Z)` are integrable. -/
private theorem liebTraceFunction_exp_integral_le
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Matrix n n ℝ) (Z : Ω → Matrix n n ℝ)
    (hH : H.IsHermitian)
    (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsHermitian)
    (h_trace_integrable : Integrable (fun ω => Matrix.trace (exp (H + Z ω))) μ)
    (h_exp_integrable : Integrable (fun ω => exp (Z ω)) μ) :
    ∫ ω, Matrix.liebTraceFunction H (exp (Z ω)) ∂μ ≤
      Matrix.liebTraceFunction H (∫ ω, exp (Z ω) ∂μ) := by
  have h_lieb_int : Integrable (Matrix.liebTraceFunction H ∘ fun ω => exp (Z ω)) μ :=
    Integrable.congr h_trace_integrable
      ((ae_liebTraceFunction_exp_eq H hZ_symm).mono fun _ hω => hω.symm)
  exact Matrix.integral_liebTraceFunction_le μ H (fun ω => exp (Z ω)) hH
    (ae_exp_mem_positiveDefiniteSymmetricMatrices hZ_symm) h_exp_integrable h_lieb_int

/-- The random-matrix Lieb inequality `E tr exp(H + Z) ≤ tr exp(H + log(E exp Z))`
as a proposition. Its premises require Hermitian `H`, almost-everywhere Hermitian `Z`,
and integrability of the trace exponential and the matrix exponential. -/
def lieb_inequality_random_matrices_hdp
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Matrix n n ℝ) (Z : Ω → Matrix n n ℝ) : Prop :=
  H.IsHermitian →
    (∀ᵐ ω ∂μ, (Z ω).IsHermitian) →
      Integrable (fun ω => Matrix.trace (exp (H + Z ω))) μ →
        Integrable (fun ω => exp (Z ω)) μ →
          ∫ ω, Matrix.trace (exp (H + Z ω)) ∂μ ≤
            Matrix.trace (exp (H + CFC.log (∫ ω, exp (Z ω) ∂μ)))

/-- For Hermitian `H` and almost-everywhere Hermitian `Z` under a probability measure,
the expectation of `tr exp(H + Z)` is at most `tr exp(H + log(E exp Z))`, provided
the trace exponential and the matrix exponential `exp Z` are integrable. -/
theorem lieb_inequality_random_matrices_hdp_5_4_9
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Matrix n n ℝ) (Z : Ω → Matrix n n ℝ)
    (hH : H.IsHermitian)
    (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsHermitian)
    (h_trace_integrable : Integrable (fun ω => Matrix.trace (exp (H + Z ω))) μ)
    (h_exp_integrable : Integrable (fun ω => exp (Z ω)) μ) :
    ∫ ω, Matrix.trace (exp (H + Z ω)) ∂μ ≤
      Matrix.trace (exp (H + CFC.log (∫ ω, exp (Z ω) ∂μ))) :=
  trace_exp_integral_le_of_liebTraceFunction_integral_le μ H Z hZ_symm
    (liebTraceFunction_exp_integral_le μ H Z hH hZ_symm
      h_trace_integrable h_exp_integrable)

end RMT
