/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Integral.Sublevel
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Measure

theorem lintegral_exp_neg_mul_dist_lt_top_of_exponential_ball_growth
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (q : X) {C : ℝ≥0∞} (hC : C ≠ ∞) {growth decay : ℝ}
    (hdecay : growth < decay)
    (hball : ∀ r : ℝ, 1 ≤ r →
      μ (Metric.ball q r) ≤ C * ENNReal.ofReal (Real.exp (growth * r))) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-decay * dist q x)) ∂μ) < ∞ := by
  exact (lintegral_exp_neg_mul_dist_le_of_exponential_ball_growth
    μ q zero_lt_one hC hdecay hball).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC.lt_top ENNReal.ofReal_lt_top)
        ENNReal.ofReal_lt_top)

theorem integrable_exp_neg_mul_dist_of_exponential_ball_growth
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (q : X) {C : ℝ≥0∞} (hC : C ≠ ∞) {growth decay : ℝ}
    (hdecay : growth < decay)
    (hball : ∀ r : ℝ, 1 ≤ r →
      μ (Metric.ball q r) ≤ C * ENNReal.ofReal (Real.exp (growth * r))) :
    Integrable (fun x => Real.exp (-decay * dist q x)) μ := by
  have hmeas : AEStronglyMeasurable (fun x => Real.exp (-decay * dist q x)) μ :=
    (by fun_prop : Continuous (fun x => Real.exp (-decay * dist q x))).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))]
  exact lintegral_exp_neg_mul_dist_lt_top_of_exponential_ball_growth μ q hC hdecay hball

theorem integrable_mul_exp_neg_mul_dist_of_exponential_ball_growth
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (q : X) {C : ℝ≥0∞} (hC : C ≠ ∞) {growth decay : ℝ}
    (hdecay : growth < decay)
    (hball : ∀ r : ℝ, 1 ≤ r →
      μ (Metric.ball q r) ≤ C * ENNReal.ofReal (Real.exp (growth * r)))
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {K : ℝ}
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ K) :
    Integrable (fun x => f x * Real.exp (-decay * dist q x)) μ := by
  have hg := integrable_exp_neg_mul_dist_of_exponential_ball_growth μ q hC hdecay hball
  apply (hg.const_mul K).mono (hf.mul hg.aestronglyMeasurable)
  filter_upwards [hbound] with x hx
  change ‖f x * Real.exp (-decay * dist q x)‖ ≤ ‖K * Real.exp (-decay * dist q x)‖
  rw [norm_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact hx.trans (by simpa only [Real.norm_eq_abs] using le_abs_self K)

end DifferentialGeometry.Analysis.Measure

end

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Measure

theorem integrable_exp_neg_mul_of_dist_sub_le_of_exponential_ball_growth
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (q : X) {C : ℝ≥0∞} (hC : C ≠ ∞) {growth decay : ℝ}
    (hdecay : 0 ≤ decay) (hgap : growth < decay)
    (hball : ∀ r : ℝ, 1 ≤ r →
      μ (Metric.ball q r) ≤ C * ENNReal.ofReal (Real.exp (growth * r)))
    {ρ : X → ℝ} (hρ : AEMeasurable ρ μ) {offset : ℝ}
    (hlower : ∀ᵐ x ∂μ, dist q x - offset ≤ ρ x) :
    Integrable (fun x => Real.exp (-decay * ρ x)) μ := by
  have hdist := lintegral_exp_neg_mul_dist_lt_top_of_exponential_ball_growth μ q hC hgap hball
  have hmeas : AEStronglyMeasurable (fun x => Real.exp (-decay * ρ x)) μ :=
    (aemeasurable_const.mul hρ).exp.aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))]
  have hbound : (∫⁻ x, ENNReal.ofReal (Real.exp (-decay * ρ x)) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (decay * offset)) *
        ENNReal.ofReal (Real.exp (-decay * dist q x)) ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [hlower] with x hx
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr hdecay)
    linarith
  refine hbound.trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdist

theorem integrable_mul_exp_neg_mul_of_dist_sub_le_of_exponential_ball_growth
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (q : X) {C : ℝ≥0∞} (hC : C ≠ ∞) {growth decay : ℝ}
    (hdecay : 0 ≤ decay) (hgap : growth < decay)
    (hball : ∀ r : ℝ, 1 ≤ r →
      μ (Metric.ball q r) ≤ C * ENNReal.ofReal (Real.exp (growth * r)))
    {ρ : X → ℝ} (hρ : AEMeasurable ρ μ) {offset : ℝ}
    (hlower : ∀ᵐ x ∂μ, dist q x - offset ≤ ρ x)
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {K : ℝ}
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ K) :
    Integrable (fun x => f x * Real.exp (-decay * ρ x)) μ := by
  have hg := integrable_exp_neg_mul_of_dist_sub_le_of_exponential_ball_growth
    μ q hC hdecay hgap hball hρ hlower
  exact hg.bdd_mul hf hbound

end DifferentialGeometry.Analysis.Measure

end
