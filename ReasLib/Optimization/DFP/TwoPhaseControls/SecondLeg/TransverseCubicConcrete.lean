/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.Analyticity
import all ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.Analyticity

/-!
# The second-leg low-gradient quotient

The numerator is the dot product of the canceled second-leg gradient with the
unnormalized low eigenvector of the output metric. The denominator is the
normalization of that eigenvector. Both are analytic at `(0, 2, 1)`, and the
denominator is one there, so it stays nonzero nearby.

The frame-entry and coordinate identities identify the low gradient factor
with this quotient, allowing its transverse derivative to be computed from
the numerator and denominator.
-/

public section

noncomputable section

open Filter
open scoped Matrix Topology

namespace DFP.SecondLeg

/-- The unnormalized low-frame coordinate expression formed from the output metric and
output gradient at a second-leg state. -/
@[expose] def lowGradientTransverseNumerator (x : ℝ × ℝ × ℝ) : ℝ :=
  let metric := outputMetric x.1 x.2.1 x.2.2
  let gradient := outputGradient x.1 x.2.1 x.2.2
  (metric 1 1 - RealSymmetric2.low (metric 0 0) (metric 0 1) (metric 1 1)) *
      gradient 0 - metric 0 1 * gradient 1

/-- The `RealSymmetric2` low-eigenvector normalization of the output metric at a
second-leg state. -/
@[expose] def lowGradientTransverseDenominator (x : ℝ × ℝ × ℝ) : ℝ :=
  let metric := outputMetric x.1 x.2.1 x.2.2
  RealSymmetric2.lowDenom (metric 0 0) (metric 0 1) (metric 1 1)

/-- The low-gradient transverse quotient denominator is real analytic at the canceled
second-leg state `(0, 2, 1)`. -/
theorem lowGradientTransverseDenominator_analyticAt :
    AnalyticAt ℝ lowGradientTransverseDenominator (0, 2, 1) := by
  have houter := RealSymmetric2.analyticOnNhd_lowDenom
    ((0, 0, 1) : ℝ × ℝ × ℝ) RealSymmetric2.diag_mem_lowChart
  have hmetric : AnalyticAt ℝ metricEntriesForAnalyticity (0, 2, 1) :=
    DFP.SecondLeg.outputMetricTriple_analyticAt
  have hcomp := houter.comp_of_eq hmetric metricEntriesForAnalyticity_base
  apply hcomp.congr
  filter_upwards [] with x
  rfl

/-- The low-gradient transverse quotient numerator is real analytic at the canceled
second-leg state `(0, 2, 1)`. -/
theorem lowGradientTransverseNumerator_analyticAt :
    AnalyticAt ℝ lowGradientTransverseNumerator (0, 2, 1) := by
  have houter := RealSymmetric2.analyticOnNhd_low
    ((0, 0, 1) : ℝ × ℝ × ℝ) RealSymmetric2.diag_mem_lowChart
  have hmetric : AnalyticAt ℝ metricEntriesForAnalyticity (0, 2, 1) :=
    DFP.SecondLeg.outputMetricTriple_analyticAt
  have hlow := houter.comp_of_eq hmetric metricEntriesForAnalyticity_base
  have h11 := outputMetricEntry_analyticAt 1 1
  have h01 := outputMetricEntry_analyticAt 0 1
  have hg0 := outputGradientEntry_analyticAt 0
  have hg1 := outputGradientEntry_analyticAt 1
  have hnumerator := ((h11.sub hlow).mul hg0).sub (h01.mul hg1)
  apply hnumerator.congr
  filter_upwards [] with x
  rfl

/-- The low-gradient transverse quotient denominator equals one at the second-leg
state `(0, 2, 1)`. -/
theorem lowGradientTransverseDenominator_base :
    lowGradientTransverseDenominator (0, 2, 1) = 1 := by
  change RealSymmetric2.lowDenom
    (metricEntriesForAnalyticity (0, 2, 1)).1
    (metricEntriesForAnalyticity (0, 2, 1)).2.1
    (metricEntriesForAnalyticity (0, 2, 1)).2.2 = 1
  rw [metricEntriesForAnalyticity_base]
  norm_num [RealSymmetric2.lowDenom, RealSymmetric2.low, RealSymmetric2.gap]

/-- The low-gradient transverse quotient denominator is nonzero throughout a
neighborhood of the canceled second-leg state `(0, 2, 1)`. -/
theorem eventually_lowGradientTransverseDenominator_ne_zero :
    ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      lowGradientTransverseDenominator x ≠ 0 := by
  apply lowGradientTransverseDenominator_analyticAt.continuousAt.eventually_ne
  rw [lowGradientTransverseDenominator_base]
  exact one_ne_zero

/-- The frame-coordinate identity together with the two displayed frame-entry formulas
implies the low gradient factor equals the explicit transverse quotient. -/
theorem gradientFactors_low_eq_transverseQuotient_of_frame
    (x : ℝ × ℝ × ℝ)
    (hcoordinate :
      (frame x.1 x.2.1 x.2.2).transpose *ᵥ
          outputGradient x.1 x.2.1 x.2.2 =
        ![(gradientFactors x.1 x.2.1 x.2.2).1,
          x.1 ^ 2 * (gradientFactors x.1 x.2.1 x.2.2).2])
    (hframe0 :
      frame x.1 x.2.1 x.2.2 0 0 =
        (outputMetric x.1 x.2.1 x.2.2 1 1 -
          RealSymmetric2.low (outputMetric x.1 x.2.1 x.2.2 0 0)
            (outputMetric x.1 x.2.1 x.2.2 0 1)
            (outputMetric x.1 x.2.1 x.2.2 1 1)) /
          lowGradientTransverseDenominator x)
    (hframe1 :
      frame x.1 x.2.1 x.2.2 1 0 =
        -outputMetric x.1 x.2.1 x.2.2 0 1 /
          lowGradientTransverseDenominator x) :
    (gradientFactors x.1 x.2.1 x.2.2).1 =
      lowGradientTransverseNumerator x / lowGradientTransverseDenominator x := by
  have hlow := congrArg (fun v : Fin 2 → ℝ ↦ v 0) hcoordinate
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.transpose_apply] at hlow
  have hlow' :
      frame x.1 x.2.1 x.2.2 0 0 * outputGradient x.1 x.2.1 x.2.2 0 +
          frame x.1 x.2.1 x.2.2 1 0 * outputGradient x.1 x.2.1 x.2.2 1 =
        (gradientFactors x.1 x.2.1 x.2.2).1 := by
    simpa using hlow
  rw [← hlow', lowGradientTransverseNumerator]
  dsimp [lowGradientTransverseNumerator, lowGradientTransverseDenominator]
  dsimp [lowGradientTransverseDenominator] at hframe0 hframe1 ⊢
  rw [hframe0, hframe1]
  field_simp
  ring_nf

end DFP.SecondLeg
