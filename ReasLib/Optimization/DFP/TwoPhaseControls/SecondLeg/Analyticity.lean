/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg
import all ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg
/-!
# Analyticity of the second-leg output coordinates

This file exposes the local real-analyticity interfaces needed to compose the canceled second-leg
formulas with parameter paths.  The distinguished point is `(ε, p, h) = (0, 2, 1)`.
-/

public section

noncomputable section

open Filter
open scoped Matrix Topology Nat ContDiff

namespace DFP.SecondLeg

/-- The first-leg spectral factors at `(0, 2, 1)` are `(2, 1)`. -/
private lemma firstSpectralFactors_base_analyticity :
    DFP.FirstLeg.spectralFactors 0 2 1 = (2, 1) := by
  simpa only [DFP.FirstLeg.factors] using
    congrArg Prod.fst DFP.FirstLeg.factorsBase

/-- The first-leg gradient factors at `(0, 2, 1)` are `(1, 1)`. -/
private lemma firstGradientFactors_base_analyticity :
    DFP.FirstLeg.gradientFactors 0 2 1 = (1, 1) := by
  simpa only [DFP.FirstLeg.factors] using
    congrArg (fun y ↦ y.2.1) DFP.FirstLeg.factorsBase

/-- The first-leg spectral factor map is real analytic at `(0, 2, 1)`. -/
private lemma firstSpectralFactors_analyticAt : AnalyticAt ℝ
    (fun x : ℝ × ℝ × ℝ ↦ DFP.FirstLeg.spectralFactors x.1 x.2.1 x.2.2)
    (0, 2, 1) :=
  analyticAt_fst.comp DFP.FirstLeg.factorsAnalytic

/-- The first-leg gradient factor map is real analytic at `(0, 2, 1)`. -/
private lemma firstGradientFactors_analyticAt : AnalyticAt ℝ
    (fun x : ℝ × ℝ × ℝ ↦ DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2)
    (0, 2, 1) :=
  (analyticAt_fst.comp analyticAt_snd).comp DFP.FirstLeg.factorsAnalytic

/-- The first-leg low spectral coordinate is real analytic at `(0, 2, 1)`. -/
private lemma firstLowSpectralFactor_analyticAt : AnalyticAt ℝ
    (fun x : ℝ × ℝ × ℝ ↦ (DFP.FirstLeg.spectralFactors x.1 x.2.1 x.2.2).1)
    (0, 2, 1) :=
  analyticAt_fst.comp firstSpectralFactors_analyticAt

/-- The first-leg high spectral coordinate is real analytic at `(0, 2, 1)`. -/
private lemma firstHighSpectralFactor_analyticAt : AnalyticAt ℝ
    (fun x : ℝ × ℝ × ℝ ↦ (DFP.FirstLeg.spectralFactors x.1 x.2.1 x.2.2).2)
    (0, 2, 1) :=
  analyticAt_snd.comp firstSpectralFactors_analyticAt

/-- The first-leg low gradient coordinate is real analytic at `(0, 2, 1)`. -/
private lemma firstLowGradientFactor_analyticAt : AnalyticAt ℝ
    (fun x : ℝ × ℝ × ℝ ↦ (DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).1)
    (0, 2, 1) :=
  analyticAt_fst.comp firstGradientFactors_analyticAt

/-- The first-leg high gradient coordinate is real analytic at `(0, 2, 1)`. -/
private lemma firstHighGradientFactor_analyticAt : AnalyticAt ℝ
    (fun x : ℝ × ℝ × ℝ ↦ (DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).2)
    (0, 2, 1) :=
  analyticAt_snd.comp firstGradientFactors_analyticAt

/-- Every entry of the canceled second-leg output metric is real analytic at the common base
point. -/
theorem outputMetricEntry_analyticAt (i j : Fin 2) : AnalyticAt ℝ
    (fun x : ℝ × ℝ × ℝ ↦ outputMetric x.1 x.2.1 x.2.2 i j) (0, 2, 1) := by
  have hε : AnalyticAt ℝ (fun x : ℝ × ℝ × ℝ ↦ x.1) (0, 2, 1) := analyticAt_fst
  have hL := firstLowSpectralFactor_analyticAt
  have hH := firstHighSpectralFactor_analyticAt
  have hQ := firstLowGradientFactor_analyticAt
  have hU := firstHighGradientFactor_analyticAt
  fin_cases i
  · fin_cases j
    · unfold outputMetric
      dsimp
      fun_prop (disch := norm_num [firstSpectralFactors_base_analyticity,
        firstGradientFactors_base_analyticity]) [Prod.fst, Prod.snd]
    · unfold outputMetric
      dsimp
      fun_prop (disch := norm_num [firstSpectralFactors_base_analyticity,
        firstGradientFactors_base_analyticity]) [Prod.fst, Prod.snd]
  · fin_cases j
    · unfold outputMetric
      dsimp
      fun_prop (disch := norm_num [firstSpectralFactors_base_analyticity,
        firstGradientFactors_base_analyticity]) [Prod.fst, Prod.snd]
    · unfold outputMetric
      dsimp
      fun_prop (disch := norm_num [firstSpectralFactors_base_analyticity,
        firstGradientFactors_base_analyticity]) [Prod.fst, Prod.snd]

/-- Every coordinate of the canceled second-leg output gradient is real analytic at the common
base point. -/
theorem outputGradientEntry_analyticAt (i : Fin 2) : AnalyticAt ℝ
    (fun x : ℝ × ℝ × ℝ ↦ outputGradient x.1 x.2.1 x.2.2 i) (0, 2, 1) := by
  have hε : AnalyticAt ℝ (fun x : ℝ × ℝ × ℝ ↦ x.1) (0, 2, 1) := analyticAt_fst
  have hL := firstLowSpectralFactor_analyticAt
  have hH := firstHighSpectralFactor_analyticAt
  have hQ := firstLowGradientFactor_analyticAt
  have hU := firstHighGradientFactor_analyticAt
  fin_cases i
  · unfold outputGradient
    dsimp
    fun_prop (disch := norm_num [firstSpectralFactors_base_analyticity,
      firstGradientFactors_base_analyticity]) [Prod.fst, Prod.snd]
  · unfold outputGradient
    dsimp
    fun_prop (disch := norm_num [firstSpectralFactors_base_analyticity,
      firstGradientFactors_base_analyticity]) [Prod.fst, Prod.snd]

/-- The upper-triangular entries of the second-leg output metric. -/
private def metricEntriesForAnalyticity (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (outputMetric x.1 x.2.1 x.2.2 0 0,
    outputMetric x.1 x.2.1 x.2.2 0 1,
    outputMetric x.1 x.2.1 x.2.2 1 1)

/-- The entries `(0, 0)`, `(0, 1)`, and `(1, 1)` of the canceled second-leg output
metric are jointly real analytic at `(0, 2, 1)`. -/
theorem outputMetricTriple_analyticAt :
    AnalyticAt ℝ
      (fun x : ℝ × ℝ × ℝ ↦
        (outputMetric x.1 x.2.1 x.2.2 0 0,
          outputMetric x.1 x.2.1 x.2.2 0 1,
          outputMetric x.1 x.2.1 x.2.2 1 1))
      (0, 2, 1) := by
  exact (outputMetricEntry_analyticAt 0 0).prod
    ((outputMetricEntry_analyticAt 0 1).prod
      (outputMetricEntry_analyticAt 1 1))

/-- The second-leg output metric has entry triple `(0, 0, 1)` at `(0, 2, 1)`. -/
private lemma metricEntriesForAnalyticity_base :
    metricEntriesForAnalyticity (0, 2, 1) = ((0, 0, 1) : ℝ × ℝ × ℝ) := by
  norm_num [metricEntriesForAnalyticity, outputMetric,
    firstSpectralFactors_base_analyticity, firstGradientFactors_base_analyticity]

/-- Every entry of the canonical second-leg eigenframe is real analytic at the common base
point. -/
theorem frameEntry_analyticAt (i j : Fin 2) : AnalyticAt ℝ
    (fun x : ℝ × ℝ × ℝ ↦ frame x.1 x.2.1 x.2.2 i j) (0, 2, 1) := by
  have houter := RealSymmetric2.analyticOnNhd_frame i j
    ((0, 0, 1) : ℝ × ℝ × ℝ) RealSymmetric2.diag_mem_lowChart
  rw [← metricEntriesForAnalyticity_base] at houter
  have hmetric : AnalyticAt ℝ metricEntriesForAnalyticity (0, 2, 1) :=
    outputMetricTriple_analyticAt
  have hcomp := houter.comp hmetric
  apply hcomp.congr
  filter_upwards [] with x
  rfl

/-- The complete pair of second-leg gradient coordinates in the canonical frame is real analytic
at the common base point. -/
@[fun_prop]
theorem coordinates_analyticAt : AnalyticAt ℝ
    (fun x : ℝ × ℝ × ℝ ↦ coordinates x.1 x.2.1 x.2.2) (0, 2, 1) := by
  have hzero := ((frameEntry_analyticAt 0 0).mul
      (outputGradientEntry_analyticAt 0)).add
      ((frameEntry_analyticAt 1 0).mul (outputGradientEntry_analyticAt 1))
  have hone := ((frameEntry_analyticAt 0 1).mul
      (outputGradientEntry_analyticAt 0)).add
      ((frameEntry_analyticAt 1 1).mul (outputGradientEntry_analyticAt 1))
  have hp : AnalyticAt ℝ (fun x : ℝ × ℝ × ℝ ↦
      (frame x.1 x.2.1 x.2.2 0 0 * outputGradient x.1 x.2.1 x.2.2 0 +
          frame x.1 x.2.1 x.2.2 1 0 * outputGradient x.1 x.2.1 x.2.2 1,
        frame x.1 x.2.1 x.2.2 0 1 * outputGradient x.1 x.2.1 x.2.2 0 +
          frame x.1 x.2.1 x.2.2 1 1 * outputGradient x.1 x.2.1 x.2.2 1))
      (0, 2, 1) := hzero.prod hone
  apply hp.congr
  filter_upwards [] with x
  simp only [coordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.transpose_apply]

/-- The second-leg coordinate pair is `C^k` at the common base point for every order `k`. -/
@[fun_prop]
theorem coordinates_contDiffAt (k : ℕ∞ω) : ContDiffAt ℝ k
    (fun x : ℝ × ℝ × ℝ ↦ coordinates x.1 x.2.1 x.2.2) (0, 2, 1) :=
  coordinates_analyticAt.contDiffAt

end DFP.SecondLeg
