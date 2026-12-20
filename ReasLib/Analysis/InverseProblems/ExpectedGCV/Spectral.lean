/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.ExpectedGCV
public import ReasLib.Analysis.InverseProblems.SpectralExpectedRisk
public import ReasLib.Analysis.InverseProblems.SpectralFilter
import Mathlib.Tactic.Ring

/-!
# Spectral formula for expected generalized cross-validation

Under semidiscrete white noise, expected GCV is the spectral residual risk
divided by the squared normalized trace deficit.
-/

public section

open scoped BigOperators Matrix Topology
open Filter MeasureTheory

universe u

noncomputable section

namespace TikhonovGcv

variable {Ω : Type u} [MeasurableSpace Ω]
variable (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
variable (K : ∀ n : ℕ, Matrix (Fin n.succ) (Fin n.succ) ℝ)
variable (U V : ∀ n : ℕ, Matrix (Fin n.succ) (Fin n.succ) ℝ)
variable (s : ∀ n : ℕ, Fin n.succ → ℝ)
variable (R : ∀ n : ℕ, ℝ → Matrix (Fin n.succ) (Fin n.succ) ℝ)
variable (fTrue : ∀ n : ℕ, EuclideanSpace ℝ (Fin n.succ))
variable (η : ∀ n : ℕ, Ω → EuclideanSpace ℝ (Fin n.succ))
variable (b c p q σ : ℝ)

/-- Under semidiscrete white noise and matching spectral factorizations, expected GCV is
the spectral residual risk divided by the squared normalized trace gap. -/
lemma expectedObjective_eq_spectralQuotient
    (h_white :
      ∀ n, FilterRegularization.HasSemidiscreteWhiteNoiseModel μ (η n) σ)
    (h_svd :
      ∀ n, K n = U n * Matrix.diagonal (s n) * (V n)ᵀ)
    (h_tikhonov :
      ∀ n α,
        HasReconstructionSpectralRep
          (R n α)
          (U n)
          (V n)
          (SpectralFilter.discreteTikhonov n.succ α)
          (s n))
    (n : ℕ) (α : ℝ) :
    expectedObjective μ K R fTrue η n α =
      ((1 / (n.succ : ℝ)) *
          ∑ i : Fin n.succ,
            (SpectralFilter.discreteTikhonov n.succ α (s n i ^ 2) - 1) ^ 2 *
              s n i ^ 2 * (((V n)ᵀ).toEuclideanLin (fTrue n) i) ^ 2 +
        (σ ^ 2 / (n.succ : ℝ)) *
          ∑ i : Fin n.succ,
            (SpectralFilter.discreteTikhonov n.succ α (s n i ^ 2) - 1) ^ 2) /
        ((((n.succ : ℝ) - ∑ i : Fin n.succ,
            SpectralFilter.discreteTikhonov n.succ α (s n i ^ 2)) /
          (n.succ : ℝ)) ^ 2) := by
  let w := SpectralFilter.discreteTikhonov n.succ α
  let gap : ℝ := (((n.succ : ℝ) - ∑ i : Fin n.succ, w (s n i ^ 2)) / (n.succ : ℝ)) ^ 2
  rw [expectedObjective_apply]
  calc
    _ = ∫ ω, predictiveRisk
          (regularizedResidual (influenceMatrix (K n) (R n α))
            ((K n).toEuclideanLin (fTrue n) + η n ω)) / gap ∂μ := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
          dsimp only
          rw [gcv_eq_gcvValue]
          simpa only [Fintype.card_fin, w, gap] using
            gcvValue_influenceMatrix_eq_of_filterRep
              (K n) (U n) (V n) (R n α) w (s n)
              ((K n).toEuclideanLin (fTrue n) + η n ω) (h_svd n) (h_tikhonov n α)
    _ = FilterRegularization.expectedResidualRisk μ (influenceMatrix (K n) (R n α))
          ((K n).toEuclideanLin (fTrue n)) (η n) / gap := by
          rw [MeasureTheory.integral_div, FilterRegularization.expectedResidualRisk_def]
    _ = _ := by
          simpa only [Fintype.card_fin, w, gap] using
            congrArg (fun risk : ℝ ↦ risk / gap)
              (FilterRegularization.expectedResidualRisk_eq_spectralSum
                (fTrue := fTrue n) (h_white n) (h_svd n) (h_tikhonov n α))

/-- The normalized GCV trace gap is the square of the
average pointwise complement trace. -/
lemma normalizedTraceGap_sq_eq_averageComplement_sq
    (n : ℕ) (w : Fin n.succ → ℝ) :
    ((((n.succ : ℝ) - ∑ i : Fin n.succ, w i) / (n.succ : ℝ)) ^ 2) =
      ((((1 / (n.succ : ℝ)) * ∑ i : Fin n.succ, (1 - w i))) ^ 2) := by
  have hsum_one : (∑ i : Fin n.succ, (1 : ℝ)) = (n.succ : ℝ) := by
    simp
  have hsum_complement :
      (∑ i : Fin n.succ, (1 : ℝ)) - ∑ i : Fin n.succ, w i =
        ∑ i : Fin n.succ, (1 - w i) := by
    simp [Finset.sum_sub_distrib]
  -- Replace the scalar trace gap by the average of the modewise complements.
  calc
    ((((n.succ : ℝ) - ∑ i : Fin n.succ, w i) / (n.succ : ℝ)) ^ 2)
        =
          ((((∑ i : Fin n.succ, (1 : ℝ)) - ∑ i : Fin n.succ, w i) /
              (n.succ : ℝ)) ^ 2) := by
            rw [hsum_one]
    _ = ((((∑ i : Fin n.succ, (1 - w i)) / (n.succ : ℝ)) ^ 2)) := by
          rw [hsum_complement]
    _ = ((((1 / (n.succ : ℝ)) * ∑ i : Fin n.succ, (1 - w i))) ^ 2) := by
          congr 1
          rw [div_eq_mul_inv]
          ring

end TikhonovGcv
