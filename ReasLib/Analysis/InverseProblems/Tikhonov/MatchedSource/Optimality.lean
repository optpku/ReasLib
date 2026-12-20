/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.ExpectedGCV.Spectral
public import ReasLib.Analysis.InverseProblems.Tikhonov.MatchedSource
public import ReasLib.Analysis.InverseProblems.ParameterChoice
public import ReasLib.Optimization.Optimality.OptimalFamily
import Mathlib.Tactic.Positivity

/-!
# Matched-source Tikhonov minimizers

A finite matched-source condition reduces expected GCV and expected prediction
risk to spectral scores with a common positive minimizer. Uniqueness gives
eventual equality of optimal parameter families for nonconstant spectra.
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

/-- The expected squared prediction error for the influence matrix and noiseless
forward datum at index `n` and regularization parameter `α`. -/
@[expose] def predictiveObjective (n : ℕ) (α : ℝ) : ℝ :=
  FilterRegularization.expectedPredictiveRisk μ (influenceMatrix (K n) (R n α))
    ((K n).toEuclideanLin (fTrue n)) (η n)

omit [MeasureTheory.IsProbabilityMeasure μ] in
/-- At `n` and `α`, the prediction objective specializes the expected risk to the
induced influence matrix and noiseless forward datum. -/
theorem predictiveObjective_apply (n : ℕ) (α : ℝ) :
    predictiveObjective μ K R fTrue η n α =
      FilterRegularization.expectedPredictiveRisk μ (influenceMatrix (K n) (R n α))
        ((K n).toEuclideanLin (fTrue n)) (η n) := rfl

/-- Exact expected GCV normalization for the matched-source model. -/
lemma expectedObjective_eq_matchedSource
    {κ : ℝ} (hκ : 0 < κ)
    (h_white : ∀ n, FilterRegularization.HasSemidiscreteWhiteNoiseModel μ (η n) σ)
    (h_svd : ∀ n, K n = U n * Matrix.diagonal (s n) * (V n)ᵀ)
    (h_tikhonov : ∀ n α, HasReconstructionSpectralRep (R n α) (U n) (V n)
      (SpectralFilter.discreteTikhonov n.succ α) (s n))
    (h_match : ∀ n (i : Fin n.succ),
      (((V n)ᵀ).toEuclideanLin (fTrue n) i) ^ 2 = σ ^ 2 / κ)
    (n : ℕ) {α : ℝ} (hα : 0 < α) :
    expectedObjective μ K R fTrue η n α =
      ((n.succ : ℝ) * σ ^ 2 / κ) *
        MatchedSource.gcvScore κ (fun i ↦ s n i ^ 2) ((n.succ : ℝ) * α) := by
  rw [expectedObjective_eq_spectralQuotient μ K U V s R fTrue η σ
    h_white h_svd h_tikhonov]
  simp_rw [h_match, SpectralFilter.discreteTikhonov_eq]
  simpa only [Fintype.card_fin] using
    MatchedSource.spectralGcv_eq κ σ (fun i ↦ s n i ^ 2)
      hκ (fun i ↦ sq_nonneg _) (τ := (n.succ : ℝ) * α)
      (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hα)

/-- Exact prediction-error normalization under the same matched-source model. -/
lemma predictiveObjective_eq_matchedSource
    {κ : ℝ} (hκ : 0 < κ)
    (h_white : ∀ n, FilterRegularization.HasSemidiscreteWhiteNoiseModel μ (η n) σ)
    (h_svd : ∀ n, K n = U n * Matrix.diagonal (s n) * (V n)ᵀ)
    (h_tikhonov : ∀ n α, HasReconstructionSpectralRep (R n α) (U n) (V n)
      (SpectralFilter.discreteTikhonov n.succ α) (s n))
    (h_match : ∀ n (i : Fin n.succ),
      (((V n)ᵀ).toEuclideanLin (fTrue n) i) ^ 2 = σ ^ 2 / κ)
    (n : ℕ) {α : ℝ} (hα : 0 < α) :
    predictiveObjective μ K R fTrue η n α =
      (σ ^ 2 / (n.succ : ℝ)) *
        MatchedSource.predictiveScore κ (fun i ↦ s n i ^ 2) ((n.succ : ℝ) * α) := by
  rw [predictiveObjective_apply,
    FilterRegularization.expectedPredictiveRisk_eq_spectralSum
      (h_white n) (h_svd n) (h_tikhonov n α), Fintype.card_fin]
  simp_rw [h_match, SpectralFilter.discreteTikhonov_eq]
  simpa only [Fintype.card_fin] using
    MatchedSource.spectralPredictive_eq κ σ (fun i ↦ s n i ^ 2)
      hκ (fun i ↦ sq_nonneg _) (τ := (n.succ : ℝ) * α)
      (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hα)

/-- The common benchmark really minimizes both finite objectives.  This
existence statement does not require a nonconstant spectrum or nonzero noise;
those conditions enter only the subsequent uniqueness results. -/
lemma matchedSource_isMinOn
    {κ : ℝ} (hκ : 0 < κ)
    (h_white : ∀ n, FilterRegularization.HasSemidiscreteWhiteNoiseModel μ (η n) σ)
    (h_svd : ∀ n, K n = U n * Matrix.diagonal (s n) * (V n)ᵀ)
    (h_tikhonov : ∀ n α, HasReconstructionSpectralRep (R n α) (U n) (V n)
      (SpectralFilter.discreteTikhonov n.succ α) (s n))
    (h_match : ∀ n (i : Fin n.succ),
      (((V n)ᵀ).toEuclideanLin (fTrue n) i) ^ 2 = σ ^ 2 / κ)
    (n : ℕ) :
    IsMinOn (expectedObjective μ K R fTrue η n) (Set.Ioi 0) (κ / (n.succ : ℝ)) ∧
      IsMinOn (predictiveObjective μ K R fTrue η n) (Set.Ioi 0) (κ / (n.succ : ℝ)) := by
  have hN : 0 < (n.succ : ℝ) := by positivity
  have hbase : 0 < κ / (n.succ : ℝ) := div_pos hκ hN
  have hscale : (n.succ : ℝ) * (κ / (n.succ : ℝ)) = κ :=
    mul_div_cancel₀ κ (ne_of_gt hN)
  constructor
  · rw [isMinOn_iff]
    intro α hα
    rw [expectedObjective_eq_matchedSource μ K U V s R fTrue η σ hκ
      h_white h_svd h_tikhonov h_match n hbase,
      expectedObjective_eq_matchedSource μ K U V s R fTrue η σ hκ
        h_white h_svd h_tikhonov h_match n hα, hscale]
    exact mul_le_mul_of_nonneg_left
      (MatchedSource.gcvScore_min κ (fun i ↦ s n i ^ 2) hκ
        (fun i ↦ sq_nonneg _) (mul_pos hN hα)) (by positivity)
  · rw [isMinOn_iff]
    intro α hα
    rw [predictiveObjective_eq_matchedSource μ K U V s R fTrue η σ hκ
      h_white h_svd h_tikhonov h_match n hbase,
      predictiveObjective_eq_matchedSource μ K U V s R fTrue η σ hκ
        h_white h_svd h_tikhonov h_match n hα, hscale]
    exact mul_le_mul_of_nonneg_left
      (MatchedSource.predictiveScore_min κ (fun i ↦ s n i ^ 2) hκ
        (fun i ↦ sq_nonneg _) (mul_pos hN hα)) (by positivity)

/-- Exact GCV minimization and uniqueness, on a finite nonconstant spectrum. -/
lemma matchedSource_gcv_minimizer
    {κ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ)
    (h_white : ∀ n, FilterRegularization.HasSemidiscreteWhiteNoiseModel μ (η n) σ)
    (h_svd : ∀ n, K n = U n * Matrix.diagonal (s n) * (V n)ᵀ)
    (h_tikhonov : ∀ n α, HasReconstructionSpectralRep (R n α) (U n) (V n)
      (SpectralFilter.discreteTikhonov n.succ α) (s n))
    (h_match : ∀ n (i : Fin n.succ),
      (((V n)ᵀ).toEuclideanLin (fTrue n) i) ^ 2 = σ ^ 2 / κ)
    (n : ℕ) (h_distinct : ∃ i j, s n i ^ 2 ≠ s n j ^ 2)
    {α : ℝ} (hα : 0 < α)
    (hmin : IsMinOn (expectedObjective μ K R fTrue η n) (Set.Ioi 0) α) :
    α = κ / (n.succ : ℝ) := by
  have hN : 0 < (n.succ : ℝ) := by positivity
  have hbase : 0 < κ / (n.succ : ℝ) := div_pos hκ hN
  have hscale : (n.succ : ℝ) * (κ / (n.succ : ℝ)) = κ :=
    mul_div_cancel₀ κ (ne_of_gt hN)
  have hle := (isMinOn_iff.mp hmin) _
    (show κ / (n.succ : ℝ) ∈ Set.Ioi 0 from hbase)
  rw [expectedObjective_eq_matchedSource μ K U V s R fTrue η σ hκ
    h_white h_svd h_tikhonov h_match n hα,
    expectedObjective_eq_matchedSource μ K U V s R fTrue η σ hκ
      h_white h_svd h_tikhonov h_match n hbase, hscale] at hle
  have hfactor : 0 < (n.succ : ℝ) * σ ^ 2 / κ := by positivity
  have hle' := le_of_mul_le_mul_left hle hfactor
  have hge := MatchedSource.gcvScore_min κ (fun i ↦ s n i ^ 2) hκ
    (fun i ↦ sq_nonneg _) (mul_pos hN hα)
  have hτ := (MatchedSource.gcvScore_eq_min_iff κ (fun i ↦ s n i ^ 2) hκ
    (fun i ↦ sq_nonneg _) h_distinct (mul_pos hN hα)).mp (le_antisymm hle' hge)
  apply (eq_div_iff (ne_of_gt hN)).mpr
  simpa [mul_comm] using hτ

/-- The actual prediction-risk minimizer has the same exact parameter. -/
lemma matchedSource_predictive_minimizer
    {κ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ)
    (h_white : ∀ n, FilterRegularization.HasSemidiscreteWhiteNoiseModel μ (η n) σ)
    (h_svd : ∀ n, K n = U n * Matrix.diagonal (s n) * (V n)ᵀ)
    (h_tikhonov : ∀ n α, HasReconstructionSpectralRep (R n α) (U n) (V n)
      (SpectralFilter.discreteTikhonov n.succ α) (s n))
    (h_match : ∀ n (i : Fin n.succ),
      (((V n)ᵀ).toEuclideanLin (fTrue n) i) ^ 2 = σ ^ 2 / κ)
    (n : ℕ) (h_positive : ∃ i, 0 < s n i ^ 2)
    {α : ℝ} (hα : 0 < α)
    (hmin : IsMinOn (predictiveObjective μ K R fTrue η n) (Set.Ioi 0) α) :
    α = κ / (n.succ : ℝ) := by
  have hN : 0 < (n.succ : ℝ) := by positivity
  have hbase : 0 < κ / (n.succ : ℝ) := div_pos hκ hN
  have hscale : (n.succ : ℝ) * (κ / (n.succ : ℝ)) = κ :=
    mul_div_cancel₀ κ (ne_of_gt hN)
  have hle := (isMinOn_iff.mp hmin) _
    (show κ / (n.succ : ℝ) ∈ Set.Ioi 0 from hbase)
  rw [predictiveObjective_eq_matchedSource μ K U V s R fTrue η σ hκ
    h_white h_svd h_tikhonov h_match n hα,
    predictiveObjective_eq_matchedSource μ K U V s R fTrue η σ hκ
      h_white h_svd h_tikhonov h_match n hbase, hscale] at hle
  have hfactor : 0 < σ ^ 2 / (n.succ : ℝ) := by positivity
  have hle' := le_of_mul_le_mul_left hle hfactor
  have hge := MatchedSource.predictiveScore_min κ (fun i ↦ s n i ^ 2) hκ
    (fun i ↦ sq_nonneg _) (mul_pos hN hα)
  have hτ := (MatchedSource.predictiveScore_eq_min_iff κ (fun i ↦ s n i ^ 2) hκ
    (fun i ↦ sq_nonneg _) h_positive (mul_pos hN hα)).mp (le_antisymm hle' hge)
  apply (eq_div_iff (ne_of_gt hN)).mpr
  simpa [mul_comm] using hτ

/-- When all squared right-singular solution coefficients equal `σ²/κ` and the
squared singular spectrum is nonconstant at each `n ≥ 1`, the positive expected
GCV and prediction-risk minimizers both equal `κ/(n+1)` at those indices. Their
eventual equality gives asymptotic optimality of the GCV family relative to the
prediction-risk family. -/
theorem matchedSource_isAsymptoticallyOptimal
    {κ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ)
    (h_white : ∀ n, FilterRegularization.HasSemidiscreteWhiteNoiseModel μ (η n) σ)
    (h_svd : ∀ n, K n = U n * Matrix.diagonal (s n) * (V n)ᵀ)
    (h_tikhonov : ∀ n α, HasReconstructionSpectralRep (R n α) (U n) (V n)
      (SpectralFilter.discreteTikhonov n.succ α) (s n))
    (h_match : ∀ n (i : Fin n.succ),
      (((V n)ᵀ).toEuclideanLin (fTrue n) i) ^ 2 = σ ^ 2 / κ)
    (h_distinct : ∀ n, 1 ≤ n → ∃ i j, s n i ^ 2 ≠ s n j ^ 2)
    {alphaV alphaPred : ℕ → ℝ}
    (h_alphaV_pos : ∀ n, 0 < alphaV n)
    (h_alphaV : ParameterChoice.IsOptimalParameterFamily
      (expectedObjective μ K R fTrue η) (fun _ ↦ Set.Ioi 0) alphaV)
    (h_alphaPred_pos : ∀ n, 0 < alphaPred n)
    (h_alphaPred : ParameterChoice.IsOptimalParameterFamily
      (predictiveObjective μ K R fTrue η) (fun _ ↦ Set.Ioi 0) alphaPred) :
    ParameterChoice.IsAsymptoticallyOptimal alphaV alphaPred := by
  have heq : alphaV =ᶠ[Filter.atTop] alphaPred := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hd := h_distinct n hn
    have hp : ∃ i, 0 < s n i ^ 2 := by
      obtain ⟨i, j, hij⟩ := hd
      by_cases hi : s n i ^ 2 = 0
      · refine ⟨j, lt_of_le_of_ne (sq_nonneg _) ?_⟩
        simpa [hi] using hij
      · exact ⟨i, lt_of_le_of_ne (sq_nonneg _) (Ne.symm hi)⟩
    rw [matchedSource_gcv_minimizer μ K U V s R fTrue η σ hκ hσ
      h_white h_svd h_tikhonov h_match n hd (h_alphaV_pos n) (h_alphaV n),
      matchedSource_predictive_minimizer μ K U V s R fTrue η σ hκ hσ
        h_white h_svd h_tikhonov h_match n hp (h_alphaPred_pos n) (h_alphaPred n)]
  exact ParameterChoice.IsAsymptoticallyOptimal.of_isEquivalent
    heq.isEquivalent

end TikhonovGcv
